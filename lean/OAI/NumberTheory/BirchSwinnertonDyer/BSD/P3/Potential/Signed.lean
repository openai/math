module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

namespace BSD.P3.Potential

variable {s K : Set ℂ} {μ ν : Mass} {r : ℝ} {f φ : ℂ → ℝ}

private theorem disk_sandwich {L D : Set ℂ} (hK : MeasurableSet K) (hL : MeasurableSet L)
    (hKD : K ⊆ D)
    (hKL : ∀ w ∈ K, closedBall w r ⊆ L)
    (hLD : ∀ w ∈ L, closedBall w r ⊆ D) {σ : Measure ℂ} (hfin : σ D < ⊤) :
    (∫⁻ z in L, σ (closedBall z r)) ∈
      Icc (volume (closedBall (0:ℂ) r) * σ K) (volume (closedBall (0:ℂ) r) * σ D) := by
  have := isFiniteMeasure_restrict.mpr hfin.ne
  let t : Set (ℂ × ℂ) := {p | dist p.2 p.1 ≤ r}
  have ht : MeasurableSet t := measurableSet_le (by fun_prop) measurable_const
  have hv (w : ℂ) : volume (closedBall w r) = volume (closedBall (0:ℂ) r) := by
    rw [← measure_preimage_add volume w]
    congr 1
    ext x
    simp [mem_closedBall, dist_eq_norm]
  have he : (∫⁻ z in L, σ (closedBall z r)) =
      ∫⁻ w in D, volume (closedBall w r ∩ L) ∂σ := by
    trans ((volume.restrict L).prod (σ.restrict D)) t
    · rw [Measure.prod_apply ht]
      refine setLIntegral_congr_fun hL (fun z hz => ?_)
      change _ = (σ.restrict D) (closedBall z r)
      rw [Measure.restrict_apply measurableSet_closedBall,
        inter_eq_self_of_subset_left (hLD z hz)]
    · rw [Measure.prod_apply_symm ht]
      refine lintegral_congr fun w => ?_
      have : (fun z => (z,w)) ⁻¹' t = closedBall w r := by
        ext z
        change dist w z ≤ r ↔ dist z w ≤ r
        rw [dist_comm]
      rw [this, Measure.restrict_apply measurableSet_closedBall]
  rw [he]
  constructor
  · rw [← setLIntegral_const]
    refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono hKD le_rfl) le_rfl)
    apply le_of_eq
    exact setLIntegral_congr_fun hK (fun w hw => by
      rw [inter_eq_self_of_subset_left (hKL w hw), hv w])
  · rw [← setLIntegral_const]
    apply lintegral_mono
    intro w
    exact (measure_mono inter_subset_left).trans_eq (hv w)

private theorem sandwich (hs : IsOpen s) (hf : μ.FiniteOn s)
    (hK : IsCompact K) (hKs : K ⊆ s)
    (h : ∀ δ, 0 < δ → cthickening δ K ⊆ s →
      μ.pos K ≤ μ.neg (cthickening δ K) ∧ μ.neg K ≤ μ.pos (cthickening δ K)) :
    μ.pos K = μ.neg K := by
  obtain ⟨δ,hδ,hδs⟩ := hK.exists_cthickening_subset_open hs hKs
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), μ.pos K ≤ μ.neg (cthickening ε K) ∧
      μ.neg K ≤ μ.pos (cthickening ε K) := by
    filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε
    exact h ε hε.1 ((cthickening_mono hε.2 K).trans hδs)
  exact le_antisymm
    (ge_of_tendsto ((tendsto_measure_cthickening_of_isClosed
      ⟨δ,hδ,(hf.neg hK.cthickening hδs).ne⟩ hK.isClosed).mono_left nhdsWithin_le_nhds)
      (he.mono fun _ => And.left))
    (ge_of_tendsto ((tendsto_measure_cthickening_of_isClosed
      ⟨δ,hδ,(hf.pos hK.cthickening hδs).ne⟩ hK.isClosed).mono_left nhdsWithin_le_nhds)
      (he.mono fun _ => And.right))

private theorem disk_detect (hs : IsOpen s) (hf : μ.FiniteOn s)
    (h : ∀ z r, 0 < r → closedBall z r ⊆ s → μ.pos (closedBall z r) = μ.neg (closedBall z r))
    (hK : IsCompact K) (hKs : K ⊆ s) : μ.pos K = μ.neg K := by
  apply sandwich hs hf hK hKs
  intro δ hδ hδs
  let L := cthickening (δ/2) K
  have hr : 0 < δ/2 := by positivity
  have hL : MeasurableSet L := hK.cthickening.measurableSet
  have hLD : ∀ w ∈ L, closedBall w (δ/2) ⊆ cthickening δ K := by
    intro w hw
    have hh := cthickening_cthickening_subset hr.le hr.le K
    rw [add_halves] at hh
    exact (closedBall_subset_cthickening hw _).trans hh
  have hp := disk_sandwich hK.measurableSet hL (self_subset_cthickening _)
    (fun _ hw => closedBall_subset_cthickening hw _) hLD (hf.pos hK.cthickening hδs)
  have hn := disk_sandwich hK.measurableSet hL (self_subset_cthickening _)
    (fun _ hw => closedBall_subset_cthickening hw _) hLD (hf.neg hK.cthickening hδs)
  rw [setLIntegral_congr_fun hL (fun z hz => h z _ hr ((hLD z hz).trans hδs))] at hp
  have hv := (measure_closedBall_pos volume (0:ℂ) hr).ne'
  exact ⟨(ENNReal.mul_le_mul_iff_right hv measure_closedBall_lt_top.ne).mp (hp.1.trans hn.2),
    (ENNReal.mul_le_mul_iff_right hv measure_closedBall_lt_top.ne).mp (hn.1.trans hp.2)⟩

theorem cutoff_lower (hK : MeasurableSet K) {σ : Measure ℂ} (hi : Integrable φ σ)
    (hn : ∀ w, 0 ≤ φ w) (he : ∀ w ∈ K, φ w = 1) :
    σ K ≤ ENNReal.ofReal (∫ w, φ w ∂σ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn),
    ← lintegral_indicator_one hK]
  apply lintegral_mono
  intro w
  by_cases hw : w ∈ K
  · simp [hw, he w hw]
  · simp [hw]

private theorem bump_sandwich {z : ℂ} (b : ContDiffBump z) {σ : Measure ℂ}
    (hi : Integrable b σ) :
    ENNReal.ofReal (∫ w, b w ∂σ) ∈ Icc (σ (closedBall z b.rIn)) (σ (closedBall z b.rOut)) := by
  refine ⟨cutoff_lower measurableSet_closedBall hi (fun _ => b.nonneg)
    (fun _ => b.one_of_mem_closedBall), ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => b.nonneg),
    ← lintegral_indicator_one measurableSet_closedBall]
  apply lintegral_mono
  intro w
  by_cases hw : w ∈ closedBall z b.rOut
  · simpa [hw] using ENNReal.ofReal_le_ofReal (b.le_one (x := w))
  · rw [← b.tsupport_eq] at hw
    simp [image_eq_zero_of_notMem_tsupport hw]

private theorem zero_mass (hf : HasCurvature 0 μ s)
    (hK : IsCompact K) (hKs : K ⊆ s) : μ.eval K = 0 := by
  suffices μ.pos K = μ.neg K by simp [Mass.eval, measureReal_def, this]
  refine disk_detect hf.isOpen hf.finite ?_ hK hKs
  intro z r hr hs
  apply sandwich hf.isOpen hf.finite (isCompact_closedBall ..) hs
  intro δ hδ hδs
  rw [cthickening_closedBall hδ.le hr.le] at hδs ⊢
  let b : ContDiffBump z := ⟨r,δ+r,hr,by linarith⟩
  have hb : tsupport b ⊆ s := by rw [b.tsupport_eq]; exact hδs
  have he := (hf.test b b.contDiff b.hasCompactSupport hb).symm
  have heq : (∫ w, b w ∂μ.pos) = ∫ w, b w ∂μ.neg := by
    simp only [Pi.zero_apply, zero_mul, integral_zero] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by positivity))
  have hi : Integrable b (μ.pos + μ.neg) :=
    hf.finite.integrable b.continuous b.hasCompactSupport hb
  have hp := bump_sandwich b hi.left_of_add_measure
  have hn := bump_sandwich b hi.right_of_add_measure
  rw [heq] at hp
  exact ⟨hp.1.trans hn.2, hn.1.trans hp.2⟩

theorem HasCurvature.eval_eq_proof {f : ℂ → ℝ} {μ ν : Mass} {s : Set ℂ}
    (hf : HasCurvature f μ s) (hg : HasCurvature f ν s)
    ⦃K⦄ (hK : IsCompact K) (hKs : K ⊆ s) : μ.eval K = ν.eval K := by
  have h := hf.sub hg
  rw [sub_self] at h
  rw [← sub_eq_zero,
    ← Mass.eval_sub (hf.finite.total hK hKs) (hg.finite.total hK hKs)]
  exact zero_mass h hK hKs

private theorem integral_zero_disks (hs : IsOpen s) (hf : μ.FiniteOn s)
    (h : ∀ z r, 0 < r → closedBall z r ⊆ s → μ.eval (closedBall z r) = 0)
    (hc : HasCompactSupport φ) (ht : tsupport φ ⊆ s) : μ.integral φ = 0 := by
  have hk {K} (hK : IsCompact K) (hKs : K ⊆ s) : μ.pos K = μ.neg K := by
    refine disk_detect hs hf ?_ hK hKs
    intro z r hr hi
    exact (ENNReal.toReal_eq_toReal_iff'
      (hf.pos (isCompact_closedBall ..) hi).ne (hf.neg (isCompact_closedBall ..) hi).ne).mp
      (sub_eq_zero.mp (h z r hr hi))
  have he : μ.pos.restrict (tsupport φ) = μ.neg.restrict (tsupport φ) := by
    have := isFiniteMeasure_restrict.mpr (hf.pos hc ht).ne
    apply ext_of_generate_finite _ borel_eq_generateFrom_isClosed isPiSystem_isClosed
    · intro L (hL : IsClosed L)
      rw [Measure.restrict_apply hL.measurableSet, Measure.restrict_apply hL.measurableSet, inter_comm]
      exact hk ((show IsCompact (tsupport φ) from hc).inter_right hL) (inter_subset_left.trans ht)
    · simpa using hk hc ht
  have hoff : ∀ z ∉ tsupport φ, φ z = 0 := fun _ => image_eq_zero_of_notMem_tsupport
  rw [Mass.integral, ← setIntegral_eq_integral_of_forall_compl_eq_zero hoff, he,
    setIntegral_eq_integral_of_forall_compl_eq_zero hoff, sub_self]

theorem HasCurvature.congr_eval_proof {f : ℂ → ℝ} {μ ν : Mass} {s : Set ℂ}
    (hf : HasCurvature f μ s) (hg : ν.FiniteOn s)
    (h : ∀ z r, 0 < r → closedBall z r ⊆ s →
      μ.eval (closedBall z r) = ν.eval (closedBall z r)) :
    HasCurvature f ν s := by
  refine ⟨hf.isOpen, hf.locallyIntegrable, hg, fun φ hd hc ht => ?_⟩
  rw [hf.test φ hd hc ht]
  congr 1
  have hi : (μ - ν).integral φ = 0 := by
    refine integral_zero_disks hf.isOpen (hf.finite.sub hg) ?_ hc ht
    intro z r hr hs
    rw [Mass.eval_sub (hf.finite.total (isCompact_closedBall ..) hs)
      (hg.total (isCompact_closedBall ..) hs), h z r hr hs, sub_self]
  rw [Mass.sub_def, Mass.integral_add (hf.finite.integrable hd.continuous hc ht)
    (hg.neg'.integrable hd.continuous hc ht), Mass.integral_neg, ← sub_eq_add_neg] at hi
  exact sub_eq_zero.mp hi

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
