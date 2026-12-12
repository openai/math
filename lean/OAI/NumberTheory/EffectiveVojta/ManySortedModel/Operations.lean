module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Language
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Algebraic operations in many-sorted models

`M.N`, `M.Z`, `M.Q` and `M.R` are numerical sorts. Arithmetic operations
and relations on a sort are interpreted through tagged sections over the
standard contexts.

`M.ofNat` takes an internal natural number. The external cast constructs an
internal numeral from zero and successor before applying `M.ofNat`. Powers
with external natural exponents convert the exponent in the same way.
For an internal exponent use `M.pow`.
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.EffectiveVojta.Fam

variable {C : Type u}

abbrev nat : Fam C := ⟨tag% "nat", fun _ => ℕ, fun _ => inferInstance⟩

abbrev int : Fam C := ⟨tag% "int", fun _ => ℤ, fun _ => inferInstance⟩

abbrev rat : Fam C := ⟨tag% "rat", fun _ => ℚ, fun _ => inferInstance⟩

abbrev real : Fam C := ⟨tag% "real", fun _ => ℝ, fun _ => inferInstance⟩

/-!
### Instance inference note

E.g. elaborating `(M.ofInt x : M.R) ≤ M.ofInt y` (for the definitions
below) may require postponing resolution of
`(c : C) → IntCast (Fam.ty ?A c)`. Unfortunately a discrimination tree
key with this projection (stuck on a metavariable) can mean Lean reports
failure immediately, never reaching a concrete instance (like for `ℝ`)
that *could* unify, i.e. that would force postponement.

Workaround for common cases, to cut down on manual annotations of `A`:
have at least one semireducible family with instances (here an unused copy
of the reals), so we can get postponement even with these restricted keys.
-/

def sentinel : Fam C := ⟨tag% "sentinel", fun _ => ℝ, fun _ => inferInstance⟩

instance (c : C) : Field (sentinel c) := inferInstanceAs (Field ℝ)
instance (c : C) : LinearOrder (sentinel c) := inferInstanceAs (LinearOrder ℝ)

end OAI.NumberTheory.EffectiveVojta.Fam

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

variable {C : Type u} (M : ManySortedModel C)

abbrev N := M.ty .nat
abbrev Z := M.ty .int
abbrev Q := M.ty .rat
abbrev R := M.ty .real

variable (A : Fam C)

instance [∀ c, Zero (A c)] : Zero (M.ty A) :=
  ⟨M.fn A (tag% "zero") (fun c => (0 : A c))⟩

instance [∀ c, One (A c)] : One (M.ty A) :=
  ⟨M.fn A (tag% "one") (fun c => (1 : A c))⟩

instance [∀ c, Neg (A c)] : Neg (M.ty A) :=
  ⟨fun x => M.fn (A ⟶ₛ A) (tag% "neg") (fun c (a : A c) => -a) x⟩

instance [∀ c, Inv (A c)] : Inv (M.ty A) :=
  ⟨fun x => M.fn (A ⟶ₛ A) (tag% "inv") (fun c (a : A c) => a⁻¹) x⟩

instance [∀ c, Add (A c)] : Add (M.ty A) :=
  ⟨fun x y => M.fn (A ⟶ₛ A ⟶ₛ A) (tag% "add") (fun c (a b : A c) => a + b) x y⟩

instance [∀ c, Sub (A c)] : Sub (M.ty A) :=
  ⟨fun x y => M.fn (A ⟶ₛ A ⟶ₛ A) (tag% "sub") (fun c (a b : A c) => a - b) x y⟩

instance [∀ c, Mul (A c)] : Mul (M.ty A) :=
  ⟨fun x y => M.fn (A ⟶ₛ A ⟶ₛ A) (tag% "mul") (fun c (a b : A c) => a * b) x y⟩

instance [∀ c, Div (A c)] : Div (M.ty A) :=
  ⟨fun x y => M.fn (A ⟶ₛ A ⟶ₛ A) (tag% "div") (fun c (a b : A c) => a / b) x y⟩

instance [∀ c, Mod (A c)] : Mod (M.ty A) :=
  ⟨fun x y => M.fn (A ⟶ₛ A ⟶ₛ A) (tag% "mod") (fun c (a b : A c) => a % b) x y⟩

instance [∀ c, LE (A c)] : LE (M.ty A) :=
  ⟨fun x y => M.fn (A ⟶ₛ A ⟶ₛ .prop) (tag% "le") (fun c (a b : A c) => a ≤ b) x y⟩

instance [∀ c, LT (A c)] : LT (M.ty A) :=
  ⟨fun x y => M.fn (A ⟶ₛ A ⟶ₛ .prop) (tag% "lt") (fun c (a b : A c) => a < b) x y⟩

instance [∀ c, Min (A c)] : Min (M.ty A) :=
  ⟨fun x y => M.fn (A ⟶ₛ A ⟶ₛ A) (tag% "min") (fun c (a b : A c) => min a b) x y⟩

instance [∀ c, Max (A c)] : Max (M.ty A) :=
  ⟨fun x y => M.fn (A ⟶ₛ A ⟶ₛ A) (tag% "max") (fun c (a b : A c) => max a b) x y⟩

/-- Internal natural successor. -/
def succ (x : M.N) : M.N :=
  M.fn (.nat ⟶ₛ .nat) (tag% "succ") (fun _ => Nat.succ) x

/-- Literal numerals via zero and succ, for effective search. For algebra
in `ManySortedModel`, see below instead (`NatCast`). -/
def raw (n : ℕ) : M.N := Nat.rec 0 (fun _ k => M.succ k) n

theorem raw_zero : M.raw 0 = 0 := rfl
theorem raw_succ (n : ℕ) : M.raw (n + 1) = M.succ (M.raw n) := rfl

theorem raw_std (c : C) (n : ℕ) : (std c).raw n = (n : ℕ) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

variable {A}

/-- Internal natural cast. -/
abbrev ofNat [∀ c, NatCast (A c)] (x : M.N) : M.ty A :=
  M.fn (.nat ⟶ₛ A) (tag% "ofNat") (fun c (n : ℕ) => (n : A c)) x

/-- Internal integer cast. -/
abbrev ofInt [∀ c, IntCast (A c)] (x : M.Z) : M.ty A :=
  M.fn (.int ⟶ₛ A) (tag% "ofInt") (fun c (n : ℤ) => (n : A c)) x

/-- Internal rational cast. -/
abbrev ofRat [∀ c, RatCast (A c)] (x : M.Q) : M.ty A :=
  M.fn (.rat ⟶ₛ A) (tag% "ofRat") (fun c (n : ℚ) => (n : A c)) x

/-- Internal power by natural exponent. -/
abbrev pow [∀ c, Pow (A c) ℕ] (x : M.ty A) (n : M.N) : M.ty A :=
  M.fn (A ⟶ₛ .nat ⟶ₛ A) (tag% "pow") (fun c (a : A c) (k : ℕ) => a ^ k) x n

variable (A)

instance [∀ c, NatCast (A c)] : NatCast (M.ty A) :=
  ⟨fun n => M.ofNat (M.raw n)⟩

instance [∀ c, Pow (A c) ℕ] : Pow (M.ty A) ℕ :=
  ⟨fun x n => M.pow x n⟩

/-- Internal real logarithm. -/
def log (x : M.R) : M.R := M.fn (.real ⟶ₛ .real) (tag% "log") (fun _ => Real.log) x

/-- Internal real exponential. -/
def exp (x : M.R) : M.R := M.fn (.real ⟶ₛ .real) (tag% "exp") (fun _ => Real.exp) x

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
