module

public import OAI.MathematicalPhysics.NavierStokes.Periodization.CompactCell
public import OAI.Analysis.HeatKernel.Action

/-! # Time derivatives of periodic trajectories in L∞ -/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.Periodization

open Set
open scoped FastVector

namespace CompactCell

open Filter Metric _root_.MeasureTheory Function OAI.Analysis
open Calculus.JetBounds HeatKernel KernelOperators NormEstimates
open scoped Topology FastLp

variable {Γ : AddSubgroup R3} (K : CompactCell Γ)
include K
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set ℝ} {u v : ℝ → R3 → E}
  (per : ∀ s ∈ I, ∀ g : Γ, Periodic (u s) (g : R3))
include per

theorem asLp_rep (cont : ContinuousOn (uncurry u) (I ×ˢ univ)) {t} (ht : t ∈ I) :
    asLp ⊤ (u t) =ᵐ[volume] u t :=
  asLp_ae (bc_memLp (K.bc (per t ht) (k := 0) <|
    contDiff_zero.mpr (cont.comp_continuous (continuous_const.prodMk continuous_id')
      fun _ => ⟨ht, trivial⟩)))

theorem continuousOn_asLp (cont : ContinuousOn (uncurry u) (I ×ˢ univ)) :
    ContinuousOn (fun t => asLp ⊤ (u t)) I := by
  intro t ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [self_mem_nhdsWithin, K.uniform ht per cont (half_pos hε)] with s hs h
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (norm_lpTop_le (half_pos hε).le ?_) (half_lt_self hε)
  filter_upwards [(Lp.coeFn_sub ..).trans
    ((K.asLp_rep per cont hs).sub (K.asLp_rep per cont ht))] with x hx
  rw [hx]
  exact (h x).le

/-- A periodic C¹ function on an open time interval differentiates into
L∞. Its Banach-space derivative is represented by the pointwise derivative. -/
theorem deriv_asLp (op : IsOpen I) (smooth : ContDiffOn ℝ 1 (uncurry u) (I ×ˢ univ))
    (der : ∀ s ∈ I, ∀ x, HasDerivAt (fun r => u r x) (v s x) s) {t} (ht : t ∈ I) :
    HasDerivAt (fun s => asLp ⊤ (u s)) (asLp ⊤ (v t)) t ∧ asLp ⊤ (v t) =ᵐ[volume] v t := by
  have vper s (hs : s ∈ I) (g : Γ) : Periodic (v s) (g : R3) := fun x =>
    (der s hs _).unique ((der s hs x).congr_of_eventuallyEq
      ((op.eventually_mem hs).mono fun r hr => per r hr g x))
  have cv : ContinuousOn (uncurry v) (I ×ˢ univ) := by
    have openSet := op.prod (isOpen_univ (X := R3))
    have c := smooth.continuousOn_fderiv_of_isOpen openSet (by simp)
    refine (c.clm_apply (continuousOn_const (c := (1, 0)))).congr ?_
    rintro ⟨s, x⟩ h
    have joint := (smooth.contDiffAt (openSet.mem_nhds h)).differentiableAt (by simp)
    have d := joint.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))
    exact (der s h.1 x).unique d
  have rep := K.asLp_rep vper cv ht
  refine ⟨?_, rep⟩
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have small := K.uniform ht vper cv hε
  rw [op.nhdsWithin_eq ht] at small
  obtain ⟨δ, pos, hd⟩ := Metric.eventually_nhds_iff.mp ((op.eventually_mem ht).and small)
  filter_upwards [ball_mem_nhds t pos] with s hs
  have rep_u {r} (hr : r ∈ I) := K.asLp_rep per smooth.continuousOn hr
  apply norm_lpTop_le (by positivity)
  filter_upwards [(Lp.coeFn_sub ..).trans (((Lp.coeFn_sub ..).trans
    ((rep_u (hd hs).1).sub (rep_u ht))).sub ((Lp.coeFn_smul (s - t) _).trans
    (rep.const_smul _)))] with x hx
  rw [hx]
  have linear (r : ℝ) : HasDerivAt (fun a => a • v t x) (v t x) r := by
    simpa using (hasDerivAt_id' r).smul_const (v t x)
  have d r (hr : r ∈ ball t δ) :=
    (der r (hd hr).1 x).fun_sub (linear r)
  simp only [Pi.sub_apply, Pi.smul_apply, sub_smul]
  rw [sub_sub_sub_comm]
  exact (convex_ball t δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (d r hr).hasDerivWithinAt) (fun _ h => ((hd h).2 x).le)
    (mem_ball_self pos) hs

end CompactCell

end OAI.MathematicalPhysics.NavierStokes.Periodization
