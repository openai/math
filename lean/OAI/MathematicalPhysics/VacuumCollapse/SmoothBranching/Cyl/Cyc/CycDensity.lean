module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc.Cyc
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-!
# Smooth approximation with echo

For surgery in Ma3 we perturb fields, raising the regularity level at the same
time. We need the higher levels to have dense image, also to test vertical rank.

Average in `Cyc` over shifts `x ↦ x - rad x • z`. Pointwise this is convolution
with a smooth radial-scale-dependent kernel.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {p k n j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

omit [CompleteSpace E] in
private theorem local_int (f : Cyc p k E n) : LocallyIntegrable f.val volume := by
  have hc : ContinuousOn f.val {0}ᶜ :=
    fun _ hx => (f.isCd.contDiffAt hx).continuousAt.continuousWithinAt
  refine (locallyIntegrable_const ‖f‖).mono ?_ (.of_forall fun x => ?_)
  · have he : ({0}ᶜ : Set (V n)).indicator f.val = f.val :=
      indicator_eq_self.mpr (fun _ hx => by rintro rfl; exact hx f.at_zero)
    rw [← he]
    have hs := (measurableSet_singleton (0 : V n)).compl
    exact (aestronglyMeasurable_indicator_iff hs).mpr (hc.aestronglyMeasurable hs)
  · simpa using f.norm_eval_le x

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure]

omit [CompleteSpace E] in
private theorem smooth {f : X → E} (hf : LocallyIntegrable f μ)
    {g : X → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {r : ℝ} (hr : 0 < r) (x : X) :
    ContDiffAt ℝ ∞
      (fun p : ℝ × X => ∫ z, g z • f (p.2 - p.1 • z) ∂μ) (r, x) := by
  let s := Ioo 0 (r + 1)
  have hs : s ×ˢ (@univ X) ∈ 𝓝 (r, x) :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hr, by simp⟩, mem_univ _⟩
  let G (t : ℝ) (z : X) := g (t⁻¹ • z)
  let K := (fun p : ℝ × X => p.1 • p.2) '' (Icc 0 (r + 1) ×ˢ tsupport g)
  have hk : IsCompact K := (isCompact_Icc.prod hc).image (by fun_prop)
  have hG t z (ht : t ∈ s) (hz : z ∉ K) : G t z = 0 := by
    by_contra h
    exact hz ⟨(t, t⁻¹ • z), ⟨Ioo_subset_Icc_self ht,
      subset_tsupport _ h⟩, smul_inv_smul₀ ht.1.ne' z⟩
  have cdG : ContDiffOn ℝ ∞ (Function.uncurry G) (s ×ˢ univ) := by
    exact hg.comp_contDiffOn ((contDiffOn_fst.inv fun _ h => h.1.1.ne').smul contDiffOn_snd)
  have H := (contDiffOn_convolution_left_with_param (ContinuousLinearMap.lsmul ℝ ℝ)
    isOpen_Ioo hk hG hf cdG).contDiffAt hs
  have hscale : ContDiffAt ℝ ∞ (fun p : ℝ × X => (p.1 ^ Module.finrank ℝ X)⁻¹) (r, x) :=
    (contDiffAt_fst.pow _).inv (pow_ne_zero _ hr.ne')
  refine (hscale.smul H).congr_of_eventuallyEq (mem_of_superset hs ?_)
  rintro ⟨t, y⟩ ⟨⟨ht, -⟩, -⟩
  have h := μ.integral_comp_smul (fun z => G t z • f (y - z)) t
  rw [abs_of_pos (inv_pos.mpr (pow_pos ht _))] at h
  simp only [G, inv_smul_smul₀ ht.ne'] at h
  exact h
end

private theorem mean (φ : ContDiffBump (0 : V n)) (F : V n → E) (f : E) {r : ℝ}
    (h : ∀ z ∈ tsupport (φ.normed volume), ContinuousAt F z ∧ dist (F z) f ≤ r) :
    Integrable (fun z => φ.normed volume z • F z) ∧
      dist (∫ z, φ.normed volume z • F z) f ≤ r := by
  have hi : Integrable (fun z => φ.normed volume z • F z) := by
    apply Continuous.integrable_of_hasCompactSupport _ φ.hasCompactSupport_normed.smul_right
    exact continuous_of_tsupport fun z hz =>
      φ.continuous_normed.continuousAt.smul (h z (tsupport_smul_subset_left _ _ hz)).1
  refine ⟨hi, ?_⟩
  rw [dist_eq_norm, ← φ.integral_normed_smul volume f, ← φ.integral_normed_smul volume r,
    ← integral_sub hi (φ.integrable_normed.smul_const f)]
  apply norm_integral_le_of_norm_le (φ.integrable_normed.smul_const r)
  filter_upwards with z
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed z)]
  by_cases hz : φ.normed volume z = 0
  · simp [hz]
  · rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (h z (subset_tsupport _ hz)).2 (φ.nonneg_normed z)

/-- Smooth fields are dense in the space of echoing fields at every finite level. -/
public theorem dense_smooth (hp : 0 < p) :
    Dense {f : Cyc p k E n | IsCd ∞ f.val} := by
  rw [Metric.dense_iff]
  intro f r hr
  let u (z x : V n) := f.val (x - rad x • z)
  let F z := lift p k (u z)
  have hu : ∀ᶠ z in 𝓝 0, Echo p (u z) ∧ u z 0 = 0 := by
    refine .of_forall fun z => ⟨fun x => ?_, by simp [u]⟩
    unfold u
    rw [rad_dy, mul_smul]
    simpa only [dy, smul_sub] using f.echo (x - rad x • z)
  have hc x (hx : x ≠ 0) : ContDiffAt ℝ k (Function.uncurry u) (0, x) :=
    ContDiffAt.comp (f := fun w : V n × V n => w.2 - rad w.2 • w.1) (0, x)
      (f.isCd.contDiffAt (by simpa))
      (contDiffAt_snd.sub (((contDiffAt_rad hx).comp ((0 : V n), x) contDiffAt_snd).smul
        contDiffAt_fst))
  have hv := val_lift_eventually hp hu hc
  have hF := cd_lift (k := k) (j := 0) hp hu hc
  have h0 : F 0 = f := ext ((hv.self_of_nhds).trans (by ext; simp [u]))
  have hn := (hF.eventually (by simp)).and (hv.and
    (Metric.tendsto_nhds.mp hF.continuousAt (r / 2) (half_pos hr)))
  obtain ⟨R, hR, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  let φ : ContDiffBump (0 : V n) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let g := ∫ z, φ.normed volume z • F z
  have hφ : tsupport (φ.normed volume) = Metric.closedBall 0 R := φ.tsupport_normed_eq
  rw [← hφ] at h
  obtain ⟨hi, hd⟩ := mean φ F (F 0)
    (fun z hz => ⟨(h hz).1.continuousAt, (h hz).2.2.le⟩)
  rw [h0] at hd
  refine ⟨g, hd.trans_lt (half_lt_self hr), g.at_zero, fun {x} hx => ?_⟩
  have S := smooth (g := φ.normed volume)
    (local_int f) φ.contDiff_normed φ.hasCompactSupport_normed
    (rad_pos_iff.mpr hx) x
  have H := S.comp (f := fun x => (rad x, x)) x ((contDiffAt_rad hx).prodMk contDiffAt_id)
  refine H.congr_of_eventuallyEq (.of_forall fun y => ?_)
  unfold g
  rw [← eval_apply, ← ContinuousLinearMap.integral_comp_comm _ hi]
  apply integral_congr_ae
  filter_upwards with z
  rw [map_smul, eval_apply]
  by_cases hz : φ.normed volume z = 0
  · simp [hz]
  · have he : (F z).val = u z := (h (subset_tsupport _ hz)).2.1
    rw [he]

public theorem denseRange_lower (hp : 0 < p) (h : j ≤ k) :
    DenseRange (lower h : Cyc p k E n → _) := by
  refine (dense_smooth hp).mono ?_
  intro f hf
  exact ⟨of hp f.echo ⟨f.at_zero, fun hx => (hf.contDiffAt hx).of_le
    (WithTop.coe_le_coe.mpr le_top)⟩, ext (by simp)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc
