module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointIntegral -- internal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

-- internal

/-!
# Smooth difference quotients

Hadamard division in Banach spaces. Used to compare functions vanishing
on a face or hypersurface. Two ways to linearize a difference of values,
with one-derivative loss:

* `slopeMap`: CLM depending on base point and displacement. Regularity
  and difference formula require data along the segment.
* `slopeAt`: factor out a signed scalar in the displacement (directional
  difference quotient). Value when scalar zero given by derivative;
  only need data at the endpoints.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set Filter
open scoped Topology

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Mean derivative along a segment. -/
def slopeMap (f : E → F) (p : E × E) : E →L[ℝ] F :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ f (p.1 + t • p.2)

theorem slopeMap_def (f : E → F) (p : E × E) :
    slopeMap f p = ∫ t in (0 : ℝ)..1, fderiv ℝ f (p.1 + t • p.2) := by
  unfold slopeMap; rfl

variable {f : E → F} {x u : E}

section slopeMap
variable [CompleteSpace F]

theorem contDiffAt_slopeMap {k : ℕ∞}
    (hf : ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ (k + 1) f (x + t • u)) :
    ContDiffAt ℝ k (slopeMap f) (x, u) := /-impl-/ by
  refine contDiffAt_intervalIntegral (f := fun t (p : E × E) => fderiv ℝ f (p.1 + t • p.2)) ?_
  intro t ht
  apply joint_of_contDiffAt
  exact ContDiffAt.comp (f := fun z : ℝ × E × E => z.2.1 + z.1 • z.2.2) _
    ((hf t ht).fderiv_right le_rfl) (by fun_prop)

theorem contDiff_slopeMap {k : ℕ∞} (hf : ContDiff ℝ (k + 1) f) :
    ContDiff ℝ k (slopeMap f) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_slopeMap fun _ _ => hf.contDiffAt

theorem slopeMap_zero (f : E → F) (x : E) :
    slopeMap f (x, 0) = fderiv ℝ f x := by
  simp [slopeMap]

theorem slopeMap_apply
    (hf : ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ 1 f (x + t • u)) :
    slopeMap f (x, u) u = f (x + u) - f x := /-impl-/ by
  have hc : ContinuousOn (fun t : ℝ => fderiv ℝ f (x + t • u)) (uIcc 0 1) := by
    intro t ht
    exact (ContinuousAt.comp (f := fun t : ℝ => x + t • u)
      ((hf t ht).continuousAt_fderiv one_ne_zero) (by fun_prop)).continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => f (x + t • u)) (fderiv ℝ f (x + t • u) u) t := by
    have hu : HasDerivAt (fun t => t • u) u t :=
      (ContinuousLinearMap.toSpanSingleton ℝ u).hasFDerivAt
    exact ((hf t ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hu.const_add x)
  rw [slopeMap, ContinuousLinearMap.intervalIntegral_apply hc.intervalIntegrable]
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hc.clm_apply continuousOn_const).intervalIntegrable)

end slopeMap

/-- Directional difference quotient, filled in by the derivative at zero. -/
@[expose] def slopeAt (f : E → F) (x v : E) (t : ℝ) : F :=
  if t = 0 then fderiv ℝ f x v else t⁻¹ • (f (x + t • v) - f x)

variable {v : E} {t : ℝ}

theorem slopeAt_zero (f : E → F) (x v : E) : slopeAt f x v 0 = fderiv ℝ f x v :=
  ite_eq_left rfl

theorem smul_slopeAt (f : E → F) (x v : E) (t : ℝ) :
    t • slopeAt f x v t = f (x + t • v) - f x := by
  by_cases ht : t = 0
  · simp [ht]
  rw [slopeAt, ite_eq_right ht, smul_inv_smul₀ ht]

variable [CompleteSpace F]

theorem slopeMap_eq_slopeAt
    (hf : ∀ s ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ 1 f (x + s • (t • v))) :
    slopeMap f (x, t • v) v = slopeAt f x v t := by
  by_cases ht : t = 0
  · rw [ht, zero_smul, slopeMap_zero, slopeAt_zero]
  apply smul_right_injective F ht
  dsimp only
  rw [← ContinuousLinearMap.map_smul, slopeMap_apply hf, smul_slopeAt]

/-- The filled-in directional difference quotient is regular depending on the base point,
direction and increment; only assumes regularity of `f` at the two endpoints of the segment.
Use with `smul_slopeAt` as a smooth divisibility lemma. -/
theorem contDiffAt_slopeAt
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k : ℕ∞} {a b : P → E} {c : P → ℝ} {p : P}
    (ha : ContDiffAt ℝ k a p) (hb : ContDiffAt ℝ k b p)
    (hc : ContDiffAt ℝ k c p)
    (hf : ContDiffAt ℝ (k + 1) f (a p))
    (hg : ContDiffAt ℝ (k + 1) f (a p + c p • b p)) :
    ContDiffAt ℝ k (fun p => slopeAt f (a p) (b p) (c p)) p := /-impl-/ by
  have hend := ha.add (hc.smul hb)
  by_cases h : c p = 0
  · have hs : ContDiffAt ℝ k (slopeMap f) (a p, c p • b p) :=
      contDiffAt_slopeMap (fun s _ => by simpa [h] using hf)
    apply ((hs.comp p (ha.prodMk (hc.smul hb))).clm_apply hb).congr_of_eventuallyEq
    -- Both endpoints nearby in a ball of regularity.
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      ((hf.of_le (show 1 ≤ _ from le_add_of_nonneg_left bot_le)).eventually (by simp))
    have hr' := Metric.ball_mem_nhds (a p) hr
    filter_upwards [ha.continuousAt hr', hend.continuousAt (by simpa [h] using hr')] with q hq hq'
    refine (slopeMap_eq_slopeAt (fun s hs => hball ?_)).symm
    rw [uIcc_of_le zero_le_one] at hs
    simpa using (convex_ball _ _).add_smul_sub_mem hq hq' hs
  · have hk : (k : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) + 1 :=
      le_add_of_nonneg_right bot_le
    apply ((hc.inv h).smul
      (((hg.of_le hk).comp p hend).sub ((hf.of_le hk).comp p ha))).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually_ne h] with q hq
    exact ite_eq_right hq

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
