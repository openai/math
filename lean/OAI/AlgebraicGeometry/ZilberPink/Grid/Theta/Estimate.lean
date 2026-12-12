module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Theta.Compact
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Theta.Activation
import OAI.AlgebraicGeometry.ZilberPink.Grid.Theta.Cost
import all OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.HeatControl
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs

/-!
Absolute uniform heat estimate.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Theta
open OAI.NumberTheory.Transcendence.PeriodBounds

open SurfaceMetric StateSpace Filter SweepEstimates SweepEstimates.Steam
open scoped UpperHalfPlane Alphabet

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Boiler.holds
open scoped SweepEstimates.Boiler

/-- Cost scale in the absolute heat estimate. -/
def costScale (k d t : ℝ) := t/k + d^2 + (√(Real.log k) + 1)

theorem estimate (R : LevelThreeModel) (I : Type) [Finite I] [Nonempty I] :
    ∃ P : ℕ, ∀ (e : Engine) (_ : ↑P ≤ e.k)
      (f : ℍ → ComplexState e.arena .unit I) (_ : AdmissibleBalancedField R f) (d t : ℝ)
      (_ : ∀ z, dist (f z) (CuspComparison.constellation I (activation e) z) ≤ d)
      (_ : ↑P ≤ t),
      (∀ z, dist (simmer f t z) (f z)^2 ≤ P * costScale e.k d t) ∧
        t * StateSpace.price R.p (simmer f t) ≤ P * costScale e.k d t := by
  obtain ⟨K,hK,M,hM,u⟩ := absorb R (I := I)
  obtain ⟨J,E,hJ,hE,coupons⟩ := coupons I R (coast R) K hK
  obtain ⟨k₀,good⟩ := eventually_atTop.mp coupons
  obtain ⟨P,h⟩ := exists_nat_ge (max k₀ (max M (M * (J + 2 + 2 * E))))
  rw [max_le_iff,max_le_iff] at h
  refine ⟨P, ?_⟩
  intro e hk f hf d t close ht
  have hk0 : 0 < e.k := zero_lt_one.trans_le e.fuel.k_one

  have ht0 := hM.trans_le (h.2.1.trans ht)
  let s := √(Real.log e.k)+1
  have hs : 0 ≤ s := by unfold s; positivity
  have cost : M * (t * (J / e.k) + 2 * (d^2 + E * s)) ≤ P * costScale e.k d t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.2.2 (by unfold costScale; positivity))
    rw [show t * (J / e.k) = J * (t / e.k) by ring, mul_assoc M _ (costScale ..)]
    unfold costScale
    rw [add_mul,add_mul,mul_add 2, ← add_assoc,← mul_assoc 2 E]
    gcongr
    · exact (le_add_of_nonneg_right (sq_nonneg d)).trans (le_add_of_nonneg_right hs)
    · exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right hs)
    · exact le_add_of_nonneg_left (by positivity)
  refine And.imp (fun f z => (f z).trans cost) (fun h => h.trans cost)
    (u hf (by positivity) (by positivity) (h.2.1.trans ht) ?_)
  refine (good _ (h.1.trans hk) e rfl).mono ?_
  rintro n ⟨p,hp,g⟩
  refine ⟨p,hp,fun z hz => ?_⟩
  have d0 := (enter R p f (CuspComparison.constellation I (activation e)) z).trans (close z)
  exact (pow_le_pow_left₀ dist_nonneg (dist_triangle _ _ _) _).trans
    (add_sq_le.trans (mul_le_mul_of_nonneg_left (add_le_add
      (pow_le_pow_left₀ dist_nonneg d0 _) (g z hz)) zero_le_two))

end OAI.AlgebraicGeometry.ZilberPink.Grid.Theta
