module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Mono
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Estimates
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Packet -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthTilesPaths

/-!
# Very high frequency estimates

The predicates `Sharp`, `Improve` and `Reduce` state the results; see Estimates.
The constants (`slope`, `cost`, `threshold`) are universal. In EXUltra,
`reduceCost` and `tolerance` need not be universal: see their parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

/-- Slope smallness. -/
def slope : ℝ := /-impl-/ smallSlope

theorem slope_pos : 0 < slope := /-impl-/
  lt_min tileDelta_pos (by norm_num)

theorem slope_le_small : slope ≤ 1e-12 := /-impl-/
  min_le_right _ _

/-- Cost constant (also a frequency exponent threshold in Rule II). -/
def cost : ℝ := /-impl-/ payCost

theorem one_le_cost : 1 ≤ cost := /-impl-/ payCost_ge

/-- Sufficient differentiation order for allowing perturbations. -/
def threshold : ℕ := /-impl-/ depth

theorem threshold_ge : 10 ≤ threshold := /-impl-/ Nat.le_add_left ..

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : Scale} {s : ℋ (Setup ι)} {l : Lane} {n : ℕ}

/-- Rule II, preserving the full Y level, even for negligible perturbations. -/
theorem sharp {x : ℝ}
    (mild : Mild k slope s) (out : Ev (Outflow k.val s))
    (rays : Rays k s l true)
    (hn : 2 ≤ n) (rate : l.rate n < 0)
    (hx : cost ≤ x) :
    Sharp ℝ k s n threshold l cost x := /-impl-/
  (sharp_complex mild out rays hn rate hx).real

/-- Rule I as used for real sources in ERough. -/
theorem improve {W : ℝ} {flag : Bool}
    (mild : Mild k slope s)
    (rays : Rays k s l flag)
    (hn : 2 ≤ n) (hw : 0 < W) :
    Improve ℝ k s n l cost W := /-impl-/
  (improve_complex mild rays hn hw).real

/-- Cost and cap exponent in band reduction.
We allow dependence on fiber through ι, as with `tolerance`. -/
def reduceCost (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (l : Lane) : ℝ := /-impl-/
  Packet.overhead n l

theorem one_le_reduceCost : 1 ≤ reduceCost ι n l := /-impl-/ Packet.overhead_ge

/-- Smallness exponent in band reduction. -/
def tolerance (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (l : Lane) (L : ℝ) : ℝ := /-impl-/
  Packet.precision ι n l L

/-- Reduction to band forcing in EXUltra. -/
theorem reduce_band {L : ℝ} {flag : Bool}
    (mild : Mild k slope s)
    (inlet : Ev (Barrier k.val s.base s.inlet))
    (rays : Rays k s l flag)
    (hn : threshold + 4 ≤ n)
    (rate : l.rate n < 0) (hL : 0 < L) :
    Reduce ℝ k s n (reduceCost ι n l) L (tolerance ι n l L) := /-impl-/
  (Packet.reduction mild inlet rays hn rate hL).real

open Wave Slab

omit [DecidableEq ι] in
/-- Outflow can be checked against future vectors with unit time component. -/
theorem rise_eq {G : Medium ι} {g : Mat 4} {y : X 4} (hg : Temporal g)
    (he : (G y).p = wpOf g) (w : St ℝ) :
    ∃ v : X 4, v 0 = 1 ∧ Future g dtCov v ∧ rise G w y = fderiv ℝ w y v := /-impl-/ by
  let q := wpOf g
  have hq : q.Good := hg.wpOf_good
  have attain (ξ : X 3) :
      ∃ v : X 4, v 0 = 1 ∧ Future g dtCov v ∧ root q false ξ = ξ ⬝ᵥ v.tail := by
    obtain ⟨η, hn, hξη⟩ : ∃ η : X 3, η ≠ 0 ∧ (ξ = η ∨ ξ = 0) := by
      by_cases hn : ξ = 0
      · obtain ⟨η, hη⟩ := exists_ne (0 : X 3)
        exact ⟨η, hη, .inr hn⟩
      exact ⟨ξ, hn, .inl rfl⟩
    let v0 := q.ell.mv (cov q false η)
    let v := (v0 0)⁻¹ • v0
    have hv : v 0 = 1 := inv_mul_cancel₀ (hq.speed_ne false hn)
    have hf := hg.wpOf_lightlike.mp (hq.lightlike false hn)
    refine ⟨v, hv, ⟨hf.1.le, hf.2.le⟩, ?_⟩
    rcases hξη with rfl | rfl
    · have h : cov q false ξ ⬝ᵥ v = 0 := by
        unfold v v0
        rw [dotProduct_smul, ← Mat.bil_eq_dot, hq.null, smul_zero]
      rw [X.dot_tail, hv, mul_one, cov, X.cons_zero, X.tail_cons, neg_add_eq_zero] at h
      exact h
    · rw [root_zero, zero_dotProduct]
  let u : X 4 := fun i => pd i w y
  obtain ⟨v, hv, hf, hd⟩ := attain u.tail
  refine ⟨v, hv, hf, ?_⟩
  rw [rise, he, fderiv_eq_sum]
  change u 0 + root q false u.tail = v ⬝ᵥ u
  rw [dotProduct_comm, X.dot_tail, hv, mul_one, hd]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra
