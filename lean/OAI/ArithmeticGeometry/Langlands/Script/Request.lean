module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Payload
public import OAI.ArithmeticGeometry.Langlands.Script.Scalar
public import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# Finite script requests
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script

open NumberTheory.Langlands

open ED Generic
open scoped Ac Scalar

/-- Signature L with relation symbols of finite arities, and variable names J.
A request consists of linear equations and column tests. -/
structure Req {L : Type} (ar : L → Type) (J : Type) where
  eqs : Finset (J → K0)
  tests : Finset (Σ l, ar l → J)

variable {C : Ac.{0}} [Abel C] [Scalar C]
variable {L : Type} {ar : L → Type} [∀ l, Finite (ar l)]
variable {J : Type} [Fintype J]

/-- Interpretation of the relation symbols on Y. -/
abbrev Pal (ar : L → Type) [∀ l, Finite (ar l)] (Y : C) :=
  (l : L) → Sb (Vec (ar l) Y)

namespace Req

def row (Y : C) (c : J → K0) : Mor (Vec J Y) Y :=
  ∑ j, c j • proj Y j

def sel (Y : C) {I : Type} [Finite I] (s : I → J) : Mor (Vec J Y) (Vec I Y) :=
  bipro.lift fun i => proj Y (s i)

variable {Y : C} (R : Req ar J)

/-- Solution space. -/
def sol (g : Pal ar Y) (p : J → Sb Y) : Sb (Vec J Y) :=
  Sb.prodPi p ⊓
  R.eqs.inf (fun c => (row Y c).ker) ⊓
  R.tests.inf (fun l => (sel Y l.2).pull (g l.1))

omit [Scalar C] in
private theorem mem_inf {I : Type} (s : Finset I) (f : I → Sb Y) (x : El Y) :
    x ∈ s.inf f ↔ ∀ i ∈ s, x ∈ f i := by
  classical
  induction s using Finset.induction_on <;> simp_all

theorem mem_sol {g : Pal ar Y} {p : J → Sb Y} {v : El (Vec J Y)} :
    v ∈ R.sol g p ↔
      (∀ j, proj Y j v ∈ p j) ∧
      (∀ c ∈ R.eqs, ∑ j, c j • proj Y j v = 0) ∧
      ∀ l ∈ R.tests, bipro.tuple (fun i => proj Y (l.2 i) v) ∈ g l.1 := by
  simp only [sol, Sb.mem_inf, Sb.mem_prodPi, and_assoc, mem_inf, Mor.mem_ker,
    row, Mor.sum_apply, Scalar.smul_act, Mor.mem_pull, sel, bipro.lift_apply, proj]

variable [Measured C]

def score (g : Pal ar Y) (p : J → Sb Y) (j : J) : ℝ :=
  (len C).sb ((proj Y j).push (R.sol g p))

variable [Tensor C] {T : Type}

/-- Success criterion for one finite request.

The operators commute. On any test input the operator tuple induces a solution
at the destination supports, up to leakage ε. Each variable in solution support
of rank at least ε gives an operator injective up to rank ε. -/
def Ok (g : Pal ar Y) (p : J → Sb Y)
    (u : T → Sb Y) (q : T → J → Sb Y) (ε : ℝ) : Prop :=
  ∃ (Z : C) (M : J → Mor (Z ⊗ₒ Y) (Z ⊗ₒ Y)), len C Z = 1 ∧
    (∀ j k, Commute (M j) (M k)) ∧
    (∀ j, ε ≤ R.score g p j → (len C).sb (M j).ker ≤ ε) ∧
    ∀ t, leak (wrap M) ((tLeft Z).sub (u t)) ((tLeft Z).sub (R.sol g (q t))) ≤ ε

end Req

end OAI.ArithmeticGeometry.Langlands.Script
