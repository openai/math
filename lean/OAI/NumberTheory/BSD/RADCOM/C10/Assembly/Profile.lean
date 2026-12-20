module

public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Blend
import OAI.NumberTheory.BSD.RADCOM.C10.Var.HessAPI
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Blend profile

Variation hypotheses and Hessian computed from the pair data.
All near-zero statements are on a common neighborhood for all
lanes and probes.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10

attribute [local instance_reducible] Scale.raw
open Ends Filter Topology
open scoped RealInnerProductSpace

namespace Assembly
theorem norm_sq_col {I : Type} [Fintype I] (x : QCol I) :
    ‖x‖ ^ 2 = ∑ i, ‖x i ()‖ ^ 2 := by
  simpa using QMat.norm_sq_eq_sum (QMat.rows_univ x) (QMat.cols_univ x)

theorem norm_sq_reindex {I J : Type} [Fintype I] [Fintype J] (p : I ≃ J) (x : QCol J) :
    ‖QMat.select p * x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_sq_col, norm_sq_col]
  exact Fintype.sum_equiv p _ _ fun i => by simp

theorem sum_quad {I : Type} {ι : Type*} (t : Finset ι) (q : ι → HMat I) (x : QCol I) :
    (∑ i ∈ t, q i).quad x = ∑ i ∈ t, (q i).quad x := by
  simp only [← HMat.inner_cov, sum_inner]

end Assembly

namespace Site.Blend
open Assembly

variable {s : Kit} {D C R Λ : Type} [Fintype D] [Fintype C]
  [Fintype R] [Nonempty R] [Fintype Λ]
variable {d : Site s} (hd : d.Laws) {a : D ↪ C} {Y : s.N.Ob}
  {p : Λ → (R × Bool ≃ D)} {w : Λ → ℝ}
  {v : Λ → Ends (d.r.Tpl C Y)} (h : d.Blend a p w v)
include hd h
local notation "S" => d.r.stage a Y
local notation "L" => d.r.all (R × Bool)
local notation "K" => Ends.lo (mix v)
local notation "T" => Ends.hi (mix v)

variable [s.Law] [s.CostLimit]

private theorem end_at {Z} (he : ∀ᶠ Z' in 𝓝 Z, Contact d a p Z') :
    EndAt (S) K T Z (d.driver p w Z) := by
  have hz := he.self_of_nhds
  refine ⟨h.rankT hd hz, h.hT hd hz, ?_, ?_, ?_⟩
  · intro x
    rw [← neg_eq_iff_eq_neg, h.neg_hK hd hz]
    simp only [driver, sum_quad, HMat.smul_quad, HMat.pull_quad]
  · intro x t r ht hr
    rw [h.fee_lo hd hz x ht hr, h.fee_lo hd hz x ht (by positivity)]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ((h.lane i).ratio_nonneg hd)
    conv_rhs => rw [← norm_sq_reindex (p i) x]
    exact (hz.joint i).sat _ ht hr
  · intro B hB
    have hz' : Tendsto (fun t : ℝ => Z + t • B) (𝓝 0) (𝓝 Z) := by
      simpa only [zero_smul, add_zero] using
        (show Continuous (fun t : ℝ => Z + t • B) by fun_prop).tendsto 0
    have he' := (hz'.eventually he).mono fun t ht => h.mass_eq hd ht
    refine HasDerivWithinAt.congr_of_eventuallyEq ?_ (he'.filter_mono nhdsWithin_le_nhds) he'.self_of_nhds
    simp only [driver, sum_inner, real_inner_smul_left, HMat.inner_pull, HMat.add_select, HMat.smul_select]
    apply HasDerivWithinAt.fun_sum
    intro i _
    exact ((hz.joint i).deriv (HMat.select_nonneg hB (p i))).const_mul _

variable [s.EndpointLaw]

theorem profile : EndpointIn (S) K T (d.driver p w) where
  le := h.le hd
  near := (eventually_eventually_nhds.mpr (contact hd a p)).mono fun _ => h.end_at hd
  traceLip := by
    suffices h : LipAt (d.driver p w) 0 from
      HMat.trLinear.toContinuousLinearMap.lipAt.comp h
    unfold driver
    apply LipAt.sum
    intro i _
    exact (LipAt.const (d.ratio R (w i))).smul ((HMat.pullL (QMat.select (p i))).lipAt.comp
      ((Kit.EndpointLaw.out (hd.joint R)).lip.comp_of_eq
        (HMat.selectL (p i)).lipAt (HMat.zero_select _)))

theorem hessian : Hess.atZero ((S).mass K T) = d.hessian p w := by
  let f (i) (Z : HMat D) := (d.joint R).mass (Z.select (p i))
  have hreg : Hess.Reg (d.joint R).mass := (Kit.EndpointLaw.out (hd.joint R)).reg
  have hf (i) : Hess.Reg (f i) := hreg.select _
  have he : (S).mass K T =ᶠ[𝓝 0] ∑ i, d.ratio R (w i) • f i := by
    filter_upwards [contact hd a p] with Z hz
    rw [h.mass_eq hd hz, Finset.sum_apply]; rfl
  rw [(Kit.EndpointLaw.out (h.profile hd)).reg.atZero_congr he,
    Hess.Reg.atZero_sum _ (fun i _ => (hf i).smul _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hes : Hess.atZero (f i) = QEuler.pull (QMat.select (p i)) (Hess.atZero (d.joint R).mass) :=
    ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => hreg.atZero_select (p i) ..
  rw [(hf i).atZero_smul, hes, hd.hess, map_smul, smul_smul, hd.ratio_mul]
end Site.Blend

end OAI.NumberTheory.BSD.RADCOM.C10
