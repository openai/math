module

public import OAI.NumberTheory.Langlands.Digit.ShellMeas
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrated gaps and shell laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit


set_option autoImplicit false

open Set Filter MeasureTheory Real
open scoped Topology

namespace ShellProof

variable {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module (AinfC p) M]
variable {a b h k : ℝ} {U V : Shell p M}

local notation "fb" => fiber p M
local notation "sh" => shellOn p M a b
local notation "μ" => volume.restrict (Ioc a b)

variable [FiberFacts p M] [Sampling]

omit [Sampling] in
lemma bound {h' k' : ℝ} (hu : BetweenOn h k U a b) (hv : BetweenOn h' k' V a b)
    {u} (hx : u ∈ Ioc a b) :
    ‖exp u * (fb).gap (U u) (V u)‖ ≤ max (k'-h) 0 * (fb).mass := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos u).le
    ((fb).gap_nonneg (hu hx).isLat (hv hx).isLat))]
  refine (mul_le_mul_of_nonneg_left ((hu hx).window.gap_le (hv hx).window)
    (exp_pos u).le).trans_eq ?_
  rw [← sub_mul, ← mul_assoc, mul_max_of_nonneg _ _ (exp_pos u).le,
    mul_zero, mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]

omit [Sampling] in
lemma nonneg (hU : IsShellOn U a b) (hV : IsShellOn V a b) :
    ∀ᵐ u ∂μ, 0 ≤ exp u * (fb).gap (U u) (V u) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u h
  exact mul_nonneg (exp_pos _).le ((fb).gap_nonneg (hU.isLat h) (hV.isLat h))

lemma ig (hU : IsShellOn U a b) (hV : IsShellOn V a b) :
    Integrable (fun u => exp u * (fb).gap (U u) (V u)) μ := by
  obtain ⟨s,t,_,hu,hv⟩ := pairBound hU hV
  refine Integrable.of_bound (continuous_exp.aestronglyMeasurable.mul
    (((fb).continuous_gap.comp_aestronglyMeasurable ((meas hU).prodMk (meas hV))).congr ?_)) _
    ((ae_restrict_mem measurableSet_Ioc).mono (fun _ h => bound hu hv h))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u h
  rw [(fb).see_val (hU.isLat h), (fb).see_val (hV.isLat h)]

lemma gap_zero (hU : IsShellOn U a b) (hV : IsShellOn V a b) :
    (sh).gap U V = 0 ↔ ∀ᵐ u ∂μ, (fb).gap (U u) (V u) = 0 :=
  (integral_eq_zero_iff_of_nonneg_ae (nonneg hU hV) (ig hU hV)).trans
    (eventually_congr (Eventually.of_forall (fun _ => mul_eq_zero_iff_left (exp_ne_zero _))))

lemma gap_zero_le (hU : IsShellOn U a b) (hV : IsShellOn V a b)
    (h : ∀ u ∈ Ioc a b, U u ≤ V u) : (sh).gap U V = 0 := by
  rw [gap_zero hU hV]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact (fb).gap_of_le (hU.isLat hu) (hV.isLat hu) (h u hu)

lemma window (hU : IsShellOn U a b) (hb : BetweenOn h k U a b) :
    (sh).Window h k U :=
  ⟨hU, gap_zero_le hU (valid_delta _ valid_std) (fun _ hu => (hb hu).2),
    gap_zero_le (valid_delta _ valid_std) hU (fun _ hu => (hb hu).1)⟩

lemma ic (hU : IsShellOn U a b) :
    Integrable (fun u => exp u * (fb).cost (U u)) μ := by
  simp only [Geometry.cost, mul_sub]
  exact (ig valid_std hU).sub (ig hU valid_std)

lemma cost (hU : IsShellOn U a b) :
    (sh).cost U = ∫ u, exp u * (fb).cost (U u) ∂μ := by
  simp only [Geometry.cost, mul_sub]
  exact (integral_sub (ig valid_std hU) (ig hU valid_std)).symm

lemma ir (hU : IsShellOn U a b) (hV : IsShellOn V a b) :
    Integrable (fun u => exp u * (fb).rank (U u) (V u)) μ := by
  simp only [Geometry.rank, mul_add]
  exact (ig hU hV).add (ig hV hU)

lemma rank (hU : IsShellOn U a b) (hV : IsShellOn V a b) :
    (sh).rank U V = ∫ u, exp u * (fb).rank (U u) (V u) ∂μ := by
  simp only [Geometry.rank, mul_add]
  exact (integral_add (ig hU hV) (ig hV hU)).symm

omit [FiberFacts p M] [Sampling] in
lemma gap_eq : (sh).gap U V = ∫ u, exp u * (fb).gap (U u) (V u) ∂μ := rfl

lemma cost_sub (hU : IsShellOn U a b) (hV : IsShellOn V a b) :
    (sh).cost U - (sh).cost V = (sh).gap V U - (sh).gap U V := by
  rw [cost hU, cost hV, gap_eq, gap_eq, ← integral_sub (ic hU) (ic hV),
    ← integral_sub (ig hV hU) (ig hU hV)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u h
  rw [← mul_sub, ← mul_sub, (fb).cost_sub (hU.isLat h) (hV.isLat h)]

lemma cost_delta (t : ℝ) (hU : IsShellOn U a b) :
    (sh).cost (delta t U) = (sh).cost U + t * (sh).mass := by
  have e : t * (sh).mass = ∫ _, t * (fb).mass ∂μ := by
    rw [setIntegral_const, Real.volume_real_Ioc, smul_eq_mul, mul_left_comm]
    rfl
  rw [cost (valid_delta _ hU), cost hU, e, ← integral_add (ic hU) (integrable_const _)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u h
  change exp u * (fb).cost ((fb).delta (t * exp (-u)) (U u)) = _
  rw [(fb).cost_delta _ (hU.isLat h), mul_add, ← mul_assoc (exp u), mul_left_comm (exp u) t,
    ← exp_add, add_neg_cancel, exp_zero, mul_one]

lemma laws : (sh).Laws where
  valid_std := valid_std
  valid_delta t := valid_delta t
  valid_sup := valid_sup
  valid_inf := valid_inf
  mass_nonneg := mul_nonneg (le_max_right ..) (fb).mass_nonneg
  gap_nonneg hU hV := integral_nonneg_of_ae (nonneg hU hV)
  gap_of_le hU hV h := gap_zero_le hU hV (fun u _ => h u)
  gap_triangle hU hV hW := by
    rw [gap_eq, gap_eq, gap_eq, ← integral_add (ig hU hV) (ig hV hW)]
    refine integral_mono_ae (ig hU hW) ((ig hU hV).add (ig hV hW)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u h
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((fb).gap_triangle (IsShellOn.isLat hU h)
      (IsShellOn.isLat hV h) (IsShellOn.isLat hW h)) (exp_pos _).le
  gap_sup hU hV := by
    rw [gap_eq, gap_eq]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u h
    rw [Pi.sup_apply, (fb).gap_sup (IsShellOn.isLat hU h) (IsShellOn.isLat hV h)]
  gap_inf hU hV := by
    rw [gap_eq, gap_eq]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u h
    rw [Pi.inf_apply, (fb).gap_inf (IsShellOn.isLat hU h) (IsShellOn.isLat hV h)]
  cost_sub := cost_sub
  cost_delta t := cost_delta t
  delta_zero U := by
    funext u
    change shift (0 * exp (-u)) _ = _
    rw [zero_mul, shift_zero]
  delta_antitone _ _ _ h u := shift_anti (mul_le_mul_of_nonneg_right h (exp_pos _).le)
  delta_delta_le s t _ u := by
    change _ ≤ shift ((s+t) * exp (-u)) _
    rw [add_mul]
    exact shift_shift_le ..
  delta_sup _ _ _ := funext fun _ => shift_sup ..
  delta_inf _ _ _ := funext fun _ => shift_inf ..
  gap_delta_delta t _ _ hU hV := by
    rw [gap_eq, gap_eq]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u h
    exact congrArg (exp u * ·) ((fb).gap_delta_delta (t * exp (-u))
      (IsShellOn.isLat hU h) (IsShellOn.isLat hV h))
  exists_window hU := let ⟨_,_,hb⟩ := IsShellOn.bounded hU; ⟨_,_,window hU hb⟩

lemma tendsto_rank {V : ℕ → Shell p M}
    (hU : IsShellOn U a b) (hV : ∀ n, IsShellOn (V n) a b)
    (hb : ∀ n, BetweenOn h k (V n) a b)
    (ht : ∀ᵐ u ∂μ, Tendsto (fun n => (fb).rank (V n u) (U u)) atTop (𝓝 0)) :
    Tendsto (fun n => (sh).rank (V n) U) atTop (𝓝 0) := by
  obtain ⟨s,t,hu⟩ := hU.bounded
  simp_rw [fun n => rank (hV n) hU]
  rw [← integral_zero («μ» := μ) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence
    (fun _ => max (t-h) 0 * (fb).mass + max (k-s) 0 * (fb).mass)
    (fun n => (ir (hV n) hU).aestronglyMeasurable) (integrable_const _) (fun n => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hx
    rw [Geometry.rank, mul_add]
    exact (norm_add_le ..).trans (add_le_add (bound (hb n) hu hx) (bound hu (hb n) hx))
  · filter_upwards [ht] with u h
    simpa using h.const_mul (exp u)

variable [Module.Finite (AinfC p) M]

omit [Sampling] in
lemma fiberApprox {s : ℝ} {r : ℚ} {X : Raw p M} (hb : Between s (r * logP p) X)
    (ε : ℝ) (he : 0 < ε) :
    ∃ Y, Between s (r * logP p) Y ∧ Y.FG ∧ (fb).rank Y X < ε := by
  obtain ⟨Y, hl, hr, fg, h⟩ := FiberFacts.approx_fg hb.isLat ((isLat_std ..).shift _)
    (by rw [shift_q]; exact fg_qshift fg_std _) hb.1 ε he
  exact ⟨Y, ⟨hl, hr.trans hb.2⟩, fg, h⟩

lemma approx_fg {s : ℝ} {r : ℚ} (hU : IsShellOn U a b)
    (hb : BDepth s (r * logP p) U a b) (ε : ℝ) (he : 0 < ε) :
    ∃ V, FGOn V a b ∧ BDepth s (r * logP p) V a b ∧ (sh).rank V U < ε := by
  obtain ⟨σ,hs,hmap,ht⟩ := sample (fun _ => hU.isLat) (meas hU)
  obtain ⟨δ,_,hd,h0⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose! Y hy hf hr using fun n u (hu : u ∈ Ioc a b) => fiberApprox (hb hu) _ (hd n)
  let V n u := Y n (σ n u)
  have bd (n) : BDepth s (r * logP p) (V n) a b := fun _ hu => hy n _ (hmap n hu)
  have st (n) : StepOn (V n) (Ioc a b) := (hs n).map (Y n)
  have hv (n) : IsShellOn (V n) a b := step (st n) (fun _ hu => (bd n hu).isLat)
  have t : Tendsto (fun n => (sh).rank (V n) U) atTop (𝓝 0) := by
    apply tendsto_rank hU hv (fun n =>
      ((bd n).mono (min_le_left ..) (le_max_left ..)).betweenOn
        (min_le_right ..) (le_max_right ..))
    filter_upwards [ht, ae_restrict_mem measurableSet_Ioc] with u ht hu
    refine squeeze_zero (fun n => (fb).rank_nonneg ((hv n).isLat hu) (hU.isLat hu))
      (fun n => ((fb).rank_triangle ((hv n).isLat hu) (hU.isLat (hmap n hu))
        (hU.isLat hu)).trans (add_le_add_left (hr n _ (hmap n hu)).le _)) ?_
    simpa using h0.add ht
  obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds he)).exists
  exact ⟨V n, ⟨st n, fun _ => (hv n).isLat, fun _ hu => hf n _ (hmap n hu)⟩, bd n, hn⟩

end ShellProof

end OAI.NumberTheory.Langlands.Digit
