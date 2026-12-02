/-
# Lecture 14 — Types as approximate specifications
-/
import Mathlib

namespace Lecture14

-- ## The language and its semantics from Lecture 13

inductive Expr where
  | int (value : Nat)
  | bool (value : Bool)
  | name (value : String)
  | add (left right : Expr)
  | sub (left right : Expr)
  | mul (left right : Expr)
  | lt (left right : Expr)
  | eq (left right : Expr)
  | not (arg : Expr)
  | and (left right : Expr)
  | or (left right : Expr)
  deriving Repr, DecidableEq

inductive Stmt where
  | skip
  | assign (target : String) (value : Expr)
  | seq (first second : Stmt)
  | ifThenElse (condition : Expr) (yes no : Stmt)
  | whileDo (condition : Expr) (body : Stmt)
  deriving Repr, DecidableEq

inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  deriving Repr, DecidableEq

abbrev Env := List (String × Val)

def Env.set (env : Env) (name : String) (val : Val) : Env :=
  (name, val) :: env

-- `Eval env e v`: in `env`, the expression `e` evaluates to `v`.
-- There are no rules for errors: an expression that fails has no derivation.
inductive Eval (env : Env) : Expr → Val → Prop where
  | int (n : Nat) : Eval env (.int n) (.int n)
  | bool (b : Bool) : Eval env (.bool b) (.bool b)
  | name {x : String} {v : Val} : env.lookup x = some v → Eval env (.name x) v
  | add {l r : Expr} {a b : Int} :
    Eval env l (.int a) → Eval env r (.int b) → Eval env (.add l r) (.int (a + b))
  | sub {l r : Expr} {a b : Int} :
    Eval env l (.int a) → Eval env r (.int b) → Eval env (.sub l r) (.int (a - b))
  | mul {l r : Expr} {a b : Int} :
    Eval env l (.int a) → Eval env r (.int b) → Eval env (.mul l r) (.int (a * b))
  | lt {l r : Expr} {a b : Int} :
    Eval env l (.int a) → Eval env r (.int b) → Eval env (.lt l r) (.bool (decide (a < b)))
  | eqInt {l r : Expr} {a b : Int} :
    Eval env l (.int a) → Eval env r (.int b) → Eval env (.eq l r) (.bool (a == b))
  | eqBool {l r : Expr} {a b : Bool} :
    Eval env l (.bool a) → Eval env r (.bool b) → Eval env (.eq l r) (.bool (a == b))
  | not {e : Expr} {b : Bool} : Eval env e (.bool b) → Eval env (.not e) (.bool !b)
  | andFalse {l r : Expr} : Eval env l (.bool false) → Eval env (.and l r) (.bool false)
  | andTrue {l r : Expr} {b : Bool} :
    Eval env l (.bool true) → Eval env r (.bool b) → Eval env (.and l r) (.bool b)
  | orTrue {l r : Expr} : Eval env l (.bool true) → Eval env (.or l r) (.bool true)
  | orFalse {l r : Expr} {b : Bool} :
    Eval env l (.bool false) → Eval env r (.bool b) → Eval env (.or l r) (.bool b)

-- An expression has at most one value.
theorem Eval.det {env : Env} {e : Expr} {v₁ v₂ : Val}
    (h₁ : Eval env e v₁) (h₂ : Eval env e v₂) : v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | int | bool => cases h₂; rfl
  | name hx => cases h₂ with | name hx' => exact Option.some.inj (hx.symm.trans hx')
  | add _ _ ihl ihr | sub _ _ ihl ihr | mul _ _ ihl ihr | lt _ _ ihl ihr =>
    cases h₂; rename_i hl hr; cases ihl hl; cases ihr hr; rfl
  | eqInt _ _ ihl ihr =>
    cases h₂ with
    | eqInt hl hr => cases ihl hl; cases ihr hr; rfl
    | eqBool hl _ => cases ihl hl
  | eqBool _ _ ihl ihr =>
    cases h₂ with
    | eqInt hl _ => cases ihl hl
    | eqBool hl hr => cases ihl hl; cases ihr hr; rfl
  | not _ ih => cases h₂ with | not h => cases ih h; rfl
  | andFalse _ ih =>
    cases h₂ with
    | andFalse => rfl
    | andTrue hl _ => cases ih hl
  | andTrue _ _ ihl ihr =>
    cases h₂ with
    | andFalse hl => cases ihl hl
    | andTrue _ hr => cases ihr hr; rfl
  | orTrue _ ih =>
    cases h₂ with
    | orTrue => rfl
    | orFalse hl _ => cases ih hl
  | orFalse _ _ ihl ihr =>
    cases h₂ with
    | orTrue hl => cases ihl hl
    | orFalse _ hr => cases ihr hr; rfl

-- The operands of `+`, `-`, `*` and `<`, which must both be integers.
def Expr.intOperands : Expr → Option (Expr × Expr)
  | .add l r | .sub l r | .mul l r | .lt l r => some (l, r)
  | _ => none

-- `Fails env e`: in `env`, evaluating `e` gives an error.
inductive Fails (env : Env) : Expr → Prop where
  | name {x : String} : env.lookup x = none → Fails env (.name x)
  | intOpLeft {e l r : Expr} : e.intOperands = some (l, r) → Fails env l → Fails env e
  | intOpRight {e l r : Expr} : e.intOperands = some (l, r) → Fails env r → Fails env e
  | intOpLeftBool {e l r : Expr} {b : Bool} :
    e.intOperands = some (l, r) → Eval env l (.bool b) → Fails env e
  | intOpRightBool {e l r : Expr} {b : Bool} :
    e.intOperands = some (l, r) → Eval env r (.bool b) → Fails env e
  | eqLeft {l r : Expr} : Fails env l → Fails env (.eq l r)
  | eqRight {l r : Expr} : Fails env r → Fails env (.eq l r)
  | eqIntBool {l r : Expr} {a : Int} {b : Bool} :
    Eval env l (.int a) → Eval env r (.bool b) → Fails env (.eq l r)
  | eqBoolInt {l r : Expr} {a : Bool} {b : Int} :
    Eval env l (.bool a) → Eval env r (.int b) → Fails env (.eq l r)
  | not {e : Expr} : Fails env e → Fails env (.not e)
  | notInt {e : Expr} {n : Int} : Eval env e (.int n) → Fails env (.not e)
  | andLeft {l r : Expr} : Fails env l → Fails env (.and l r)
  | andLeftInt {l r : Expr} {n : Int} : Eval env l (.int n) → Fails env (.and l r)
  | andRight {l r : Expr} : Eval env l (.bool true) → Fails env r → Fails env (.and l r)
  | andRightInt {l r : Expr} {n : Int} :
    Eval env l (.bool true) → Eval env r (.int n) → Fails env (.and l r)
  | orLeft {l r : Expr} : Fails env l → Fails env (.or l r)
  | orLeftInt {l r : Expr} {n : Int} : Eval env l (.int n) → Fails env (.or l r)
  | orRight {l r : Expr} : Eval env l (.bool false) → Fails env r → Fails env (.or l r)
  | orRightInt {l r : Expr} {n : Int} :
    Eval env l (.bool false) → Eval env r (.int n) → Fails env (.or l r)

-- An expression that fails has no value.
theorem Fails.not_eval {env : Env} {e : Expr} {v : Val} (hf : Fails env e) :
    ¬ Eval env e v := by
  intro he
  induction hf generalizing v with
  | name hx => cases he with | name hx' => rw [hx] at hx'; cases hx'
  | @intOpLeft e _ _ hop _ ih | @intOpRight e _ _ hop _ ih =>
    cases e <;> cases hop <;> cases he <;> exact ih ‹_›
  | @intOpLeftBool e _ _ _ hop hb | @intOpRightBool e _ _ _ hop hb =>
    cases e <;> cases hop <;> cases he <;> cases hb.det ‹_›
  | eqLeft _ ih | eqRight _ ih => cases he <;> exact ih ‹_›
  | eqIntBool hl hr =>
    cases he with
    | eqInt _ hr' => cases hr.det hr'
    | eqBool hl' _ => cases hl.det hl'
  | eqBoolInt hl hr =>
    cases he with
    | eqInt hl' _ => cases hl.det hl'
    | eqBool _ hr' => cases hr.det hr'
  | not _ ih | andLeft _ ih | orLeft _ ih =>
    cases he <;> exact ih ‹_›
  | notInt hn | andLeftInt hn | orLeftInt hn => cases he <;> cases hn.det ‹_›
  | andRight hl _ ih | orRight hl _ ih =>
    cases he
    · cases hl.det ‹_›
    · exact ih ‹_›
  | andRightInt hl hr | orRightInt hl hr =>
    cases he
    · cases hl.det ‹_›
    · cases hr.det ‹_›

-- `TestFails env c`: in `env`, the condition `c` does not give a boolean.
inductive TestFails (env : Env) (c : Expr) : Prop where
  | fails : Fails env c → TestFails env c
  | int {n : Int} : Eval env c (.int n) → TestFails env c

lemma TestFails.not_eval {env : Env} {c : Expr} {b : Bool} (h : TestFails env c) :
    ¬ Eval env c (.bool b) := by
  intro hb
  cases h with
  | fails hf => exact hf.not_eval hb
  | int hn => cases hn.det hb

inductive Outcome where
  | ok (env : Env)
  | crash
  deriving Repr, DecidableEq

-- `BigStep s env o`: running `s` from `env` finishes with outcome `o`.
-- A program that loops forever has no derivation.
inductive BigStep : Stmt → Env → Outcome → Prop where
  | skip {env : Env} :
    BigStep .skip env (.ok env)
  | assign {x : String} {e : Expr} {env : Env} {v : Val} :
    Eval env e v →
    BigStep (.assign x e) env (.ok (env.set x v))
  | assignCrash {x : String} {e : Expr} {env : Env} :
    Fails env e →
    BigStep (.assign x e) env .crash
  | seq {s t : Stmt} {env env' : Env} {o : Outcome} :
    BigStep s env (.ok env') →
    BigStep t env' o →
    BigStep (.seq s t) env o
  | seqCrash {s t : Stmt} {env : Env} :
    BigStep s env .crash →
    BigStep (.seq s t) env .crash
  | ifTrue {c : Expr} {yes no : Stmt} {env : Env} {o : Outcome} :
    Eval env c (.bool true) →
    BigStep yes env o →
    BigStep (.ifThenElse c yes no) env o
  | ifFalse {c : Expr} {yes no : Stmt} {env : Env} {o : Outcome} :
    Eval env c (.bool false) →
    BigStep no env o →
    BigStep (.ifThenElse c yes no) env o
  | ifCrash {c : Expr} {yes no : Stmt} {env : Env} :
    TestFails env c →
    BigStep (.ifThenElse c yes no) env .crash
  | whileFalse {c : Expr} {body : Stmt} {env : Env} :
    Eval env c (.bool false) →
    BigStep (.whileDo c body) env (.ok env)
  | whileTrue {c : Expr} {body : Stmt} {env env' : Env} {o : Outcome} :
    Eval env c (.bool true) →
    BigStep body env (.ok env') →
    BigStep (.whileDo c body) env' o →
    BigStep (.whileDo c body) env o
  | whileBodyCrash {c : Expr} {body : Stmt} {env : Env} :
    Eval env c (.bool true) →
    BigStep body env .crash →
    BigStep (.whileDo c body) env .crash
  | whileCrash {c : Expr} {body : Stmt} {env : Env} :
    TestFails env c →
    BigStep (.whileDo c body) env .crash

-- A postcondition holds of an outcome if the program finished and `Q` holds.
-- A crash satisfies no postcondition.
def Outcome.Holds (Q : Env → Prop) : Outcome → Prop
  | .ok env => Q env
  | .crash => False

-- `Triple P s Q`: started where `P` holds, `s` does not crash,
-- and if it finishes, `Q` holds.
def Triple (P : Env → Prop) (s : Stmt) (Q : Env → Prop) : Prop :=
  ∀ env o, P env → BigStep s env o → o.Holds Q

-- ## Types

inductive Ty where
  | int
  | bool
  deriving Repr, DecidableEq

def Val.ty : Val → Ty
  | .int _ => .int
  | .bool _ => .bool

-- ## Closed expressions: no names, so the type depends on the text alone

-- One rule per kind of expression. The rules look at the syntax only.
inductive ClosedType : Expr → Ty → Prop where
  | int (n : Nat) : ClosedType (.int n) .int
  | bool (b : Bool) : ClosedType (.bool b) .bool
  | add {l r : Expr} : ClosedType l .int → ClosedType r .int → ClosedType (.add l r) .int
  | sub {l r : Expr} : ClosedType l .int → ClosedType r .int → ClosedType (.sub l r) .int
  | mul {l r : Expr} : ClosedType l .int → ClosedType r .int → ClosedType (.mul l r) .int
  | lt {l r : Expr} : ClosedType l .int → ClosedType r .int → ClosedType (.lt l r) .bool
  | eq {l r : Expr} {τ : Ty} : ClosedType l τ → ClosedType r τ → ClosedType (.eq l r) .bool
  | not {e : Expr} : ClosedType e .bool → ClosedType (.not e) .bool
  | and {l r : Expr} : ClosedType l .bool → ClosedType r .bool → ClosedType (.and l r) .bool
  | or {l r : Expr} : ClosedType l .bool → ClosedType r .bool → ClosedType (.or l r) .bool

-- `1 + 2 < 5`
example : ClosedType (.lt (.add (.int 1) (.int 2)) (.int 5)) .bool :=
  .lt (.add (.int 1) (.int 2)) (.int 5)

-- `1 + True` has no type. Inversion: only `add` concludes a type for a sum,
-- and only `bool` concludes a type for `True`.
example (τ : Ty) : ¬ ClosedType (.add (.int 1) (.bool true)) τ := by
  intro h
  cases h with
  | add _ hr => cases hr

-- ## Names: types come from declarations

-- Every variable has one declared type, as with mypy.
abbrev TyEnv := List (String × Ty)

-- The closed rules, each with `Γ`, and one more rule for names.
inductive HasType (Γ : TyEnv) : Expr → Ty → Prop where
  | int (n : Nat) : HasType Γ (.int n) .int
  | bool (b : Bool) : HasType Γ (.bool b) .bool
  | name {x : String} {τ : Ty} : Γ.lookup x = some τ → HasType Γ (.name x) τ
  | add {l r : Expr} : HasType Γ l .int → HasType Γ r .int → HasType Γ (.add l r) .int
  | sub {l r : Expr} : HasType Γ l .int → HasType Γ r .int → HasType Γ (.sub l r) .int
  | mul {l r : Expr} : HasType Γ l .int → HasType Γ r .int → HasType Γ (.mul l r) .int
  | lt {l r : Expr} : HasType Γ l .int → HasType Γ r .int → HasType Γ (.lt l r) .bool
  | eq {l r : Expr} {τ : Ty} : HasType Γ l τ → HasType Γ r τ → HasType Γ (.eq l r) .bool
  | not {e : Expr} : HasType Γ e .bool → HasType Γ (.not e) .bool
  | and {l r : Expr} : HasType Γ l .bool → HasType Γ r .bool → HasType Γ (.and l r) .bool
  | or {l r : Expr} : HasType Γ l .bool → HasType Γ r .bool → HasType Γ (.or l r) .bool

-- `x + 1 < 5` under `x : int`: no environments, no values.
example : HasType [("x", .int)] (.lt (.add (.name "x") (.int 1)) (.int 5)) .bool :=
  .lt (.add (.name rfl) (.int 1)) (.int 5)

-- ## Semantic typing: what a type should guarantee

-- `ρ ⊨ Γ`: every variable that `Γ` declares holds a value of its declared type.
def EnvMatches (Γ : TyEnv) (env : Env) : Prop :=
  ∀ x τ, Γ.lookup x = some τ → ∃ v, env.lookup x = some v ∧ v.ty = τ

/-
`Γ ⊨ e : τ`: in every environment that matches `Γ`, `e` has a value,
and that value has type `τ`. This is a triple for an expression: the
precondition comes from `Γ` and the postcondition from `τ`.
-/
def SemTyped (Γ : TyEnv) (e : Expr) (τ : Ty) : Prop :=
  ∀ env, EnvMatches Γ env → ∃ v, Eval env e v ∧ v.ty = τ

-- A direct proof: one expression, one proof, about all environments.
example : SemTyped [("x", .int)] (.lt (.add (.name "x") (.int 1)) (.int 5)) .bool := by
  intro env henv
  obtain ⟨v, hv, hty⟩ := henv "x" .int rfl
  cases v with
  | bool => cases hty
  | int a => exact ⟨_, .lt (.add (.name hv) (.int 1)) (.int 5), rfl⟩

-- ## Expression soundness: the type system implies semantic typing

theorem HasType.sound {Γ : TyEnv} {e : Expr} {τ : Ty} (ht : HasType Γ e τ) :
    SemTyped Γ e τ := by
  intro env henv
  induction ht with
  | int n => exact ⟨_, .int n, rfl⟩
  | bool b => exact ⟨_, .bool b, rfl⟩
  | name hx =>
    obtain ⟨v, hv, hty⟩ := henv _ _ hx
    exact ⟨v, .name hv, hty⟩
  | @add l r _ _ ihl ihr =>
    obtain ⟨a | _, hl, ⟨⟩⟩ := ihl
    obtain ⟨b | _, hr, ⟨⟩⟩ := ihr
    exact ⟨_, .add hl hr, rfl⟩
  | sub _ _ ihl ihr | mul _ _ ihl ihr | lt _ _ ihl ihr =>
    obtain ⟨_ | a, hl, ⟨⟩⟩ := ihl
    obtain ⟨_ | b, hr, ⟨⟩⟩ := ihr
    exact ⟨_, by constructor <;> assumption, rfl⟩
  | eq _ _ ihl ihr =>
    obtain ⟨_ | a, hl, rfl⟩ := ihl <;> obtain ⟨_ | b, hr, ⟨⟩⟩ := ihr
    · exact ⟨_, .eqInt hl hr, rfl⟩
    · exact ⟨_, .eqBool hl hr, rfl⟩
  | not _ ih =>
    obtain ⟨_ | b, h, ⟨⟩⟩ := ih
    exact ⟨_, .not h, rfl⟩
  | and _ _ ihl ihr =>
    obtain ⟨_ | a, hl, ⟨⟩⟩ := ihl
    obtain ⟨_ | b, hr, ⟨⟩⟩ := ihr
    cases a
    · exact ⟨_, .andFalse hl, rfl⟩
    · exact ⟨_, .andTrue hl hr, rfl⟩
  | or _ _ ihl ihr =>
    obtain ⟨_ | a, hl, ⟨⟩⟩ := ihl
    obtain ⟨_ | b, hr, ⟨⟩⟩ := ihr
    cases a
    · exact ⟨_, .orFalse hl hr, rfl⟩
    · exact ⟨_, .orTrue hl, rfl⟩

-- ## Statements

-- An assignment keeps the declared type of its variable.
inductive WellTyped (Γ : TyEnv) : Stmt → Prop where
  | skip : WellTyped Γ .skip
  | assign {x : String} {e : Expr} {τ : Ty} :
    Γ.lookup x = some τ → HasType Γ e τ → WellTyped Γ (.assign x e)
  | seq {s t : Stmt} : WellTyped Γ s → WellTyped Γ t → WellTyped Γ (.seq s t)
  | ifThenElse {c : Expr} {yes no : Stmt} :
    HasType Γ c .bool → WellTyped Γ yes → WellTyped Γ no →
    WellTyped Γ (.ifThenElse c yes no)
  | whileDo {c : Expr} {body : Stmt} :
    HasType Γ c .bool → WellTyped Γ body → WellTyped Γ (.whileDo c body)

/-
n = 3
acc = 0
while 0 < n:
    acc = acc + n
    n = n - 1
-/
def triangle : Stmt :=
  .seq (.assign "n" (.int 3))
    (.seq (.assign "acc" (.int 0))
      (.whileDo (.lt (.int 0) (.name "n"))
        (.seq (.assign "acc" (.add (.name "acc") (.name "n")))
          (.assign "n" (.sub (.name "n") (.int 1))))))

example : WellTyped [("n", .int), ("acc", .int)] triangle :=
  .seq (.assign rfl (.int 3)) (.seq (.assign rfl (.int 0))
    (.whileDo (.lt (.int 0) (.name rfl))
      (.seq (.assign rfl (.add (.name rfl) (.name rfl)))
        (.assign rfl (.sub (.name rfl) (.int 1))))))

-- `x = 1` then `x = True`: the second assignment changes the type of `x`.
example : ¬ WellTyped [("x", .int)]
    (.seq (.assign "x" (.int 1)) (.assign "x" (.bool true))) := by
  intro h
  cases h with
  | seq _ h₂ =>
    cases h₂ with
    | assign hx he => cases he; cases hx

lemma EnvMatches.set {Γ : TyEnv} {env : Env} {x : String} {τ : Ty} {v : Val}
    (henv : EnvMatches Γ env) (hx : Γ.lookup x = some τ) (hv : v.ty = τ) :
    EnvMatches Γ (env.set x v) := by
  intro y σ hy
  by_cases hyx : y = x
  · subst hyx
    simp_all [Env.set]
  · simpa [Env.set, List.lookup, beq_false_of_ne hyx] using henv y σ hy

-- A condition of type `bool` evaluates to some boolean.
lemma HasType.test {Γ : TyEnv} {c : Expr} {env : Env}
    (hc : HasType Γ c .bool) (henv : EnvMatches Γ env) : ∃ b, Eval env c (.bool b) := by
  obtain ⟨_ | b, h, ⟨⟩⟩ := hc.sound env henv
  exact ⟨b, h⟩

-- A well-typed statement does not crash and keeps every variable at its type.
theorem WellTyped.sound {Γ : TyEnv} {s : Stmt} (ht : WellTyped Γ s) :
    Triple (EnvMatches Γ) s (EnvMatches Γ) := by
  intro env o henv hstep
  induction hstep with
  | skip => exact henv
  | assign hv =>
    cases ht with
    | assign hx hτ =>
      obtain ⟨v', hv', hty⟩ := hτ.sound _ henv
      rw [hv.det hv'] at *
      exact henv.set hx hty
  | assignCrash hf =>
    cases ht with
    | assign _ hτ =>
      obtain ⟨v, hv, -⟩ := hτ.sound _ henv
      exact hf.not_eval hv
  | seq _ _ ih₁ ih₂ =>
    cases ht with
    | seq h₁ h₂ => exact ih₂ h₂ (ih₁ h₁ henv)
  | seqCrash _ ih =>
    cases ht with
    | seq h₁ _ => exact ih h₁ henv
  | ifTrue _ _ ih =>
    cases ht with
    | ifThenElse _ hyes _ => exact ih hyes henv
  | ifFalse _ _ ih =>
    cases ht with
    | ifThenElse _ _ hno => exact ih hno henv
  | ifCrash hf =>
    cases ht with
    | ifThenElse hc _ _ =>
      obtain ⟨b, hb⟩ := hc.test henv
      exact hf.not_eval hb
  | whileFalse => exact henv
  | whileTrue _ _ _ ih₁ ih₂ =>
    cases ht with
    | whileDo hc hbody => exact ih₂ (.whileDo hc hbody) (ih₁ hbody henv)
  | whileBodyCrash _ _ ih =>
    cases ht with
    | whileDo _ hbody => exact ih hbody henv
  | whileCrash hf =>
    cases ht with
    | whileDo hc _ =>
      obtain ⟨b, hb⟩ := hc.test henv
      exact hf.not_eval hb

-- Well-typed programs do not go wrong. They may still loop forever.
theorem WellTyped.not_crash {Γ : TyEnv} {s : Stmt} {env : Env}
    (ht : WellTyped Γ s) (henv : EnvMatches Γ env) : ¬ BigStep s env .crash :=
  ht.sound env .crash henv

-- ## Incompleteness: the type system says less than the semantics

-- `False and 1` always evaluates to `False`, but it has no type.
example : SemTyped [] (.and (.bool false) (.int 1)) .bool :=
  fun _ _ => ⟨_, .andFalse (.bool false), rfl⟩

example (τ : Ty) : ¬ HasType [] (.and (.bool false) (.int 1)) τ := by
  intro h
  cases h with
  | and _ hr => cases hr

-- ## Checking types

def Expr.inferType (Γ : TyEnv) : Expr → Option Ty
  | .int _ => some .int
  | .bool _ => some .bool
  | .name x => Γ.lookup x
  | .add l r | .sub l r | .mul l r =>
    if l.inferType Γ = some .int ∧ r.inferType Γ = some .int then some .int else none
  | .lt l r =>
    if l.inferType Γ = some .int ∧ r.inferType Γ = some .int then some .bool else none
  | .eq l r =>
    if (l.inferType Γ).isSome ∧ l.inferType Γ = r.inferType Γ then some .bool else none
  | .not e => if e.inferType Γ = some .bool then some .bool else none
  | .and l r | .or l r =>
    if l.inferType Γ = some .bool ∧ r.inferType Γ = some .bool then some .bool else none

example : (Expr.lt (.int 3) (.add (.name "x") (.int 1))).inferType [("x", .int)] =
    some .bool := rfl
example : (Expr.add (.int 3) (.bool true)).inferType [] = none := rfl
example : (Expr.name "y").inferType [("x", .int)] = none := rfl

-- Soundness: every type the checker reports is derivable.
theorem Expr.inferType_sound {Γ : TyEnv} {e : Expr} {τ : Ty}
    (h : e.inferType Γ = some τ) : HasType Γ e τ := by
  induction e generalizing τ with
  | int n => cases h; exact .int n
  | bool b => cases h; exact .bool b
  | name x => exact .name h
  | add l r ihl ihr | sub l r ihl ihr | mul l r ihl ihr | lt l r ihl ihr
  | and l r ihl ihr | or l r ihl ihr =>
    simp only [Expr.inferType] at h
    split_ifs at h with hlr
    cases h
    constructor
    exacts [ihl hlr.1, ihr hlr.2]
  | eq l r ihl ihr =>
    simp only [Expr.inferType] at h
    split_ifs at h with hlr
    cases h
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hlr.1
    exact .eq (ihl hσ) (ihr (hlr.2 ▸ hσ))
  | not e ih =>
    simp only [Expr.inferType] at h
    split_ifs at h with he
    cases h
    exact .not (ih he)

-- Completeness: every derivable type is found.
theorem HasType.inferType_complete {Γ : TyEnv} {e : Expr} {τ : Ty}
    (h : HasType Γ e τ) : e.inferType Γ = some τ := by
  induction h <;> simp_all [Expr.inferType]

theorem Expr.inferType_eq_some_iff {Γ : TyEnv} {e : Expr} {τ : Ty} :
    e.inferType Γ = some τ ↔ HasType Γ e τ :=
  ⟨Expr.inferType_sound, HasType.inferType_complete⟩

instance (Γ : TyEnv) (e : Expr) (τ : Ty) : Decidable (HasType Γ e τ) :=
  decidable_of_iff _ Expr.inferType_eq_some_iff

example : ¬ HasType [("x", .int)] (.eq (.name "x") (.bool true)) .bool := by decide

-- The derivation for `x + 1 < 5`, found by running the checker.
example : HasType [("x", .int)] (.lt (.add (.name "x") (.int 1)) (.int 5)) .bool := by decide

end Lecture14
