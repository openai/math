module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CoreTest
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Rigid
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Cell

/-!
# Small support on rigid realizations

To use planar support and sector bounds for a core test.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.CoreTest

open Filter NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K k : Type} [Field K] [NumberField K] [Field k] {m : ℕ} {A : SpectralAlgebra k m}
variable {E : Type} {V : View Plane E} {t : CoreTest K A E}

/-- If the interpretation has spectrum at `P`, the holding cell has small support on
rigid approximants of `P`. -/
theorem Available.eventually_support_le (ht : t.Available V)
    {U : Cell} {x : E → 𝓞 K} (hx : V.center.HoldsOn U x)
    {i : ℕ} {P : Momentum} (hp : P ∈ A.spec i (t.eval x)) :
    ∀ᶠ p in P.rigid, U.support p ≤ 3 / 4 := by
  have small (u : ↥U.vertices) : P.coord u ≤ ((3 / 4 : ℝ) : EReal) :=
    le_of_not_gt fun h ↦
      ht.pass (hx u (U.vertices_subset u.prop)) h (A.spec_subset_last i hp)
  filter_upwards [eventually_all.mpr fun u : ↥U.vertices ↦
    ((Momentum.stableObs_coord u).le _).eventually (small u)] with p h
  rw [Cell.support_eq, Finset.sup'_le_iff]
  intro u hu
  exact EReal.coe_le_coe_iff.mp (h ⟨u, hu⟩)

end OAI.NumberTheory.ExtendedRiemannHypothesis.CoreTest
