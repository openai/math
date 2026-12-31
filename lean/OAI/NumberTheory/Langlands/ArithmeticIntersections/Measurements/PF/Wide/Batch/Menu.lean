module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Extension
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Weights

/-!
# An adaptive variant of the statistical budget

As in N:pf. The same statistical criterion as in `Extension`.
Once we are asked to pay for a particular list of sensitivities
and probabilities, we can make the payment on an equivalent
presentation of the sensors (see also `Regroup`).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Batch

set_option autoImplicit false

variable {N L : Type} [Nontrivial N] [Finite L] [VerticalSystem]
variable (b : Batch N L) (B : Samples N)

/-- The list d passes (measurements:N:stat) and has
the probability and sensitivity bounds. -/
def Plausible (enhanced : B.Pack L) (err : ℝ) (d : b.Param) : Prop :=
  b.Weights d ∧
  ∀ z : b.Param, (∀ g, (z g).2 = 0) →
    b.price B enhanced 0 + b.pair d z ≤ b.price B enhanced z + err

def PaysTotal (E : Finset Nat.Primes) (d : b.Param) (x : ℝ) : Prop :=
  let v : b.Moves := fun g => ⟨1, fun _ => (b.r g).c, fun _ => (b.r g).s⟩
  ∃ c, b.Pays E v d c ∧ ∑ g, c g ≤ x

/-- All readings the same after pooling. -/
def Pooled (a : Batch N L) (pool : b.Param →ₗ[ℝ] a.Param) : Prop :=
  Function.Surjective pool ∧
  ∀ (t : ℝ), 0 ≤ t → ∀ (bg : B.Pack L) z,
    b.shiftAt B bg t z = a.shiftAt B bg t (pool z)

/-- Budget variant: for every plausible d, we may "pool" into
another sensor presentation. We then ask for payment (within budget)
in the new presentation at any weights e corresponding to d.
We needn't supply proof that such weights exist. -/
def Menu (enhanced : B.Pack L) (E : Finset Nat.Primes) (err fee : ℝ) : Prop :=
  b.Valid →
  ∀ d, b.Plausible B enhanced err d →
  ∀ ε : ℝ, 0 < ε →
  ∃ a : Batch N L, a.Valid ∧
  ∃ pool, b.Pooled B a pool ∧
    ∀ e, a.Weights e → (∀ z, a.pair e (pool z) = b.pair d z) →
      a.PaysTotal E e (fee + ε)

omit [Nontrivial N] [Finite L] [VerticalSystem] in
lemma eq_of_pair (d e : b.Param) (h : ∀ z, b.pair d z = b.pair e z) :
    d = e := by
  classical
  funext g
  ext i
  · simpa [pair_single, Cluster.pair, Pi.single_apply]
      using h (Pi.single g (Pi.single i 1,0))
  · simpa [pair_single, Cluster.pair, Pi.single_apply]
      using h (Pi.single g (0, Pi.single i 1))

theorem Budget.menu {b : Batch N L} {B : Samples N}
    {enhanced : B.Pack L} {E err fee} (h : b.Budget B enhanced E err fee) :
    b.Menu B enhanced E err fee := by
  intro valid d hd ε hε
  refine ⟨b, valid, LinearMap.id, ⟨Function.surjective_id, fun _ _ _ _ => rfl⟩, ?_⟩
  intro e _ he
  rw [b.eq_of_pair e d he]
  exact h d hd.1 hd.2 ε hε

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Batch
