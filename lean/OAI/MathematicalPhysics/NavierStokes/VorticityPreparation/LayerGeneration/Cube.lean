module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Exhibit
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import OAI.Analysis.VectorCalculus.Basic

/-!
# Cubature on the site grid

Geometry of the closed cubes used in memory reads.

For cubature: apply `(p.cubeSep_sites b).mono hsites` (if rescaling use
`CubeSep.scaled`); then `CubeSep.estimate` with two regions:
all cubes fit within U and the integral domain T, and we have a quiet
estimate on T outside all the cubes. For means on each cell can use
`mean_err_cube` and `test_cube`.

Throughout `cube x h` has center `x` and side length `h` (empty if `h < 0`).
See `TierBudgets.sites` and `cube` in `Exhibit`.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration

open Set _root_.MeasureTheory
open scoped FastNormed FastVector

variable {x y : R3} {h : ℝ}

lemma mem_cube_iff : y ∈ cube x h ↔ ∀ i, |y i - x i| ≤ h / 2 :=
  forall_congr' fun _ => abs_le.symm

lemma mem_cube_of_norm (hy : ‖y - x‖ ≤ h / 2) : y ∈ cube x h :=
  mem_cube_iff.mpr fun i => (PiLp.norm_apply_le (y - x) i).trans hy

lemma center_mem_cube (hh : 0 ≤ h) : x ∈ cube x h :=
  mem_cube_of_norm (by rw [sub_self, norm_zero]; positivity)

lemma norm_sub_of_mem_cube (hy : y ∈ cube x h) : ‖y - x‖ ≤ 2 * h := by
  have H : ‖y - x‖ ≤ 3 * (h / 2) := norm_le_three_mul _ (mem_cube_iff.mp hy)
  linarith [norm_nonneg (y - x)]

lemma isClosed_cube (x : R3) (h : ℝ) : IsClosed (cube x h) := by
  unfold cube
  rw [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_Icc.preimage
    ((EuclideanSpace.proj i).continuous.sub continuous_const)

lemma isCompact_cube (x : R3) (h : ℝ) : IsCompact (cube x h) :=
  (isCompact_closedBall x (2 * h)).of_isClosed_subset (isClosed_cube ..)
    (fun _ hy => by rw [Metric.mem_closedBall, dist_eq_norm]; exact norm_sub_of_mem_cube hy)

lemma measurableSet_cube (x : R3) (h : ℝ) : MeasurableSet (cube x h) :=
  (isClosed_cube ..).measurableSet

lemma volume_cube_lt_top (x : R3) (h : ℝ) : volume (cube x h) < ⊤ :=
  (isCompact_cube ..).measure_lt_top

private lemma volume_inter_cube (x y : R3) (h : ℝ) :
    volume (cube x h ∩ cube y h) =
      ∏ i, ENNReal.ofReal (h - |x i - y i|) := by
  let s (i : Fin 3) := Icc (x i - h / 2) (x i + h / 2) ∩ Icc (y i - h / 2) (y i + h / 2)
  have H : cube x h ∩ cube y h = WithLp.ofLp ⁻¹' (univ.pi s) := by
    ext z
    simp only [mem_inter_iff, mem_cube_iff, mem_preimage, mem_pi, mem_univ, forall_const, s,
      ← Real.closedBall_eq_Icc, Metric.mem_closedBall, Real.dist_eq, forall_and]
  rw [H, (PiLp.volume_preserving_ofLp _).measure_preimage, volume_pi_pi]
  · refine Finset.prod_congr rfl fun i _ => ?_
    unfold s
    rw [Icc_inter_Icc, Real.volume_Icc]
    congr 1
    rw [← inf_add, ← sup_sub, abs_sub_comm, ← sup_sub_inf_eq_abs_sub]
    ring
  · exact MeasurableSet.nullMeasurableSet (.univ_pi fun _ =>
      measurableSet_Icc.inter measurableSet_Icc)

lemma volume_cube (x : R3) (h : ℝ) : volume (cube x h) = ENNReal.ofReal h ^ 3 := by
  simpa using volume_inter_cube x x h

lemma volume_real_cube (x : R3) (hh : 0 ≤ h) : volume.real (cube x h) = h ^ 3 := by
  rw [measureReal_def, volume_cube, ENNReal.toReal_pow, ENNReal.toReal_ofReal hh]

lemma aeDisjoint_cube (hxy : ∃ i, h ≤ |x i - y i|) :
    AEDisjoint volume (cube x h) (cube y h) := by
  obtain ⟨i, hi⟩ := hxy
  rw [AEDisjoint, volume_inter_cube]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hi))

lemma smul_mem_cube_iff {c : ℝ} (hc : 0 < c) :
    c • y ∈ cube (c • x) (c * h) ↔ y ∈ cube x h := by
  simp only [mem_cube_iff]
  refine forall_congr' fun i => ?_
  change |c * y i - c * x i| ≤ _ ↔ _
  rw [← mul_sub, abs_mul, abs_of_pos hc, mul_div_assoc, mul_le_mul_iff_right₀ hc]

/-- Cubes with disjoint interiors: each pair is separated in some coordinate. -/
def CubeSep (S : Set R3) (h : ℝ) : Prop :=
  S.Pairwise fun x y => ∃ i, h ≤ |x i - y i|

namespace CubeSep

variable {S T U : Set R3}

lemma mono (hS : CubeSep S h) (hT : T ⊆ S) : CubeSep T h :=
  fun _ hx _ hy => hS (hT hx) (hT hy)

lemma scaled (hS : CubeSep S h) {c : ℝ} (hc : 0 ≤ c) :
    CubeSep ((c • ·) '' S) (c * h) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  obtain ⟨i, hi⟩ := hS hx hy (fun e => hxy (congrArg _ e))
  use i
  change _ ≤ |c * x i - c * y i|
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  gcongr

lemma aeDisjoint (hS : CubeSep S h) :
    S.Pairwise (fun x y => AEDisjoint volume (cube x h) (cube y h)) :=
  fun _ hx _ hy hxy => aeDisjoint_cube (hS hx hy hxy)

lemma pack {s : Finset R3} (hS : CubeSep s h) (hh : 0 ≤ h)
    (hU : volume U < ⊤) (inU : ∀ x ∈ s, cube x h ⊆ U) :
    s.card * h ^ 3 ≤ volume.real U := by
  have hm := measureReal_mono (iUnion₂_subset inU) hU.ne
  rw [measureReal_biUnion_finset₀ hS.aeDisjoint
    (fun _ _ => (measurableSet_cube ..).nullMeasurableSet)
    (fun _ _ => (volume_cube_lt_top ..).ne)] at hm
  simpa only [volume_real_cube _ hh, Finset.sum_const, nsmul_eq_mul] using hm

lemma finite (hS : CubeSep S h) (hh : 0 < h) (hU : volume U < ⊤)
    (inU : ∀ x ∈ S, cube x h ⊆ U) : S.Finite := by
  by_contra hinf
  obtain ⟨n, hn⟩ := exists_nat_gt (volume.real U / h ^ 3)
  obtain ⟨s, hs, rfl⟩ := Set.Infinite.exists_subset_card_eq hinf n
  exact (not_lt_of_ge ((hS.mono hs).pack hh.le hU (fun x hx => inU x (hs hx))))
    ((div_lt_iff₀ (pow_pos hh _)).mp hn)

private lemma restrict {s : Finset R3} (hS : CubeSep s h) :
    volume.restrict (⋃ x ∈ s, cube x h) = ∑ x ∈ s, volume.restrict (cube x h) := by
  ext D hD
  rw [Measure.restrict_apply hD, Measure.finsetSum_apply]
  simp only [inter_iUnion, Measure.restrict_apply hD]
  exact measure_biUnion_finset₀
    (fun _ hx _ hy hxy => (hS.aeDisjoint hx hy hxy).mono inter_subset_right inter_subset_right)
    (fun _ _ => (hD.inter (measurableSet_cube ..)).nullMeasurableSet)

/-- Cubature: error per cell, plus outside error. The regions U, T needn't
be measurable. If `ε` controls the mean in each cube and `δ` is a
pointwise bound outside, our bound is `ε * vol U + δ * vol T`; this
allows one to roughly estimate support volumes and still exploit sparsity. -/
theorem estimate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hS : CubeSep S h) (hh : 0 < h) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hU : volume U < ⊤) (inU : ∀ x ∈ S, cube x h ⊆ U)
    (hT : volume T < ⊤) (inT : ∀ x ∈ S, cube x h ⊆ T)
    {f : R3 → E} (hf : IntegrableOn f T)
    (cell : ∀ x ∈ S, ‖∫ y in cube x h, f y‖ ≤ ε * h ^ 3)
    (quiet : ∀ y ∈ T, (∀ x ∈ S, y ∉ cube x h) → ‖f y‖ ≤ δ) :
    ‖∫ y in T, f y‖ ≤ ε * volume.real U + δ * volume.real T := by
  obtain ⟨s, rfl⟩ : ∃ s : Finset R3, (s : Set R3) = S :=
    ⟨_, (hS.finite hh hU inU).coe_toFinset⟩
  let D := ⋃ x ∈ s, cube x h
  have dm : MeasurableSet D := Finset.measurableSet_biUnion s (fun _ _ => measurableSet_cube ..)
  have dt : D ⊆ T := iUnion₂_subset inT
  rw [← add_sub_cancel (∫ y in D, f y) (∫ y in T, f y),
    ← setIntegral_sdiff dm hf dt]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · unfold D
    rw [hS.restrict, integral_finsetSum_measure (fun x hx => hf.mono_set (inT x hx))]
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum cell).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hS.pack hh.le hU inU) hε
  · refine (norm_setIntegral_le_of_norm_le_const ((measure_mono sdiff_subset).trans_lt hT)
      (C := δ) ?_).trans (mul_le_mul_of_nonneg_left (measureReal_mono sdiff_subset hT.ne) hδ)
    exact fun y hy => quiet y hy.1 fun x hx h => hy.2 (mem_iUnion₂.mpr ⟨x, hx, h⟩)

end CubeSep

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Freeze the test at the cell center. -/
theorem test_cube [CompleteSpace E] [CompleteSpace F]
    {f : R3 → E} {L : R3 → E →L[ℝ] F}
    (hh : 0 ≤ h)
    (hf : ContinuousOn f (cube x h)) (hc : ContinuousOn L (cube x h))
    {A B C ε : ℝ}
    (hA : ∀ y ∈ cube x h, ‖f y‖ ≤ A)
    (hB : ∀ y ∈ cube x h, ‖L y - L x‖ ≤ B)
    (hC : ‖L x‖ ≤ C)
    (he : ‖∫ y in cube x h, f y‖ ≤ ε * h ^ 3) :
    ‖∫ y in cube x h, L y (f y)‖ ≤ (C * ε + B * A) * h ^ 3 := by
  have hfi : IntegrableOn f (cube x h) := hf.integrableOn_compact (isCompact_cube ..)
  rw [← add_sub_cancel (L x (∫ y in cube x h, f y)) (∫ y in cube x h, L y (f y)),
    add_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [mul_assoc]
    exact ((L x).le_opNorm _).trans (mul_le_mul hC he (norm_nonneg _) ((norm_nonneg _).trans hC))
  · rw [← (L x).integral_comp_comm hfi,
      ← integral_sub ((hc.clm_apply hf).integrableOn_compact (isCompact_cube ..))
        ((L x).integrable_comp hfi), ← volume_real_cube x hh]
    refine norm_setIntegral_le_of_norm_le_const (volume_cube_lt_top ..) fun y hy => ?_
    exact ((L y - L x).le_opNorm _).trans
      (mul_le_mul (hB y hy) (hA y hy) (norm_nonneg _) ((norm_nonneg _).trans (hB y hy)))

/-- Mean error against a target whose variation is controlled on this cell. -/
lemma mean_err_cube [CompleteSpace E]
    {f g : R3 → E} (hh : 0 < h)
    (hf : IntegrableOn f (cube x h)) (hg : IntegrableOn g (cube x h)) {ε δ : ℝ}
    (hm : ‖(h ^ 3)⁻¹ • (∫ y in cube x h, f y) - g x‖ ≤ ε)
    (hv : ∀ y ∈ cube x h, ‖g x - g y‖ ≤ δ) :
    ‖∫ y in cube x h, (f y - g y)‖ ≤ (ε + δ) * h ^ 3 := by
  rw [integral_sub hf hg, add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((h ^ 3) • g x) _).trans (add_le_add ?_ ?_)
  · rw [mul_comm, ← smul_inv_smul₀ (pow_pos hh 3).ne' (∫ y in cube x h, f y),
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hh _)]
    gcongr
  · have hi : IntegrableOn (fun _ => g x) (cube x h) :=
      continuousOn_const.integrableOn_compact (isCompact_cube ..)
    rw [← volume_real_cube x hh.le, ← setIntegral_const, ← integral_sub hi hg]
    exact norm_setIntegral_le_of_norm_le_const (volume_cube_lt_top ..) hv

open scoped Pointwise in
lemma cube_integral_scale (f : R3 → E) {c : ℝ} (hc : 0 < c) :
    (∫ y in cube x h, f (c • y)) = (c ^ 3)⁻¹ • ∫ y in cube (c • x) (c * h), f y := by
  have : c • cube x h = cube (c • x) (c * h) := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact (smul_mem_cube_iff hc).mpr hy
    · intro y hy
      refine ⟨c⁻¹ • y, (smul_mem_cube_iff hc).mp ?_, smul_inv_smul₀ hc.ne' _⟩
      rwa [smul_inv_smul₀ hc.ne']
  rw [Measure.setIntegral_comp_smul_of_pos volume f _ hc, this]
  simp

/-! ## The site lattice -/

namespace TierBudgets

variable (p : TierBudgets) (b : Store)

lemma pitch_bounds : 0 < p.pitch b ∧ p.pitch b ≤ 1 := by
  cases b <;> simp only [pitch, hb, Tb] <;> constructor <;> payfund []

lemma norm_depot_spec : ‖p.depot .spectator‖ = p.storage := by
  simp [depot, norm_smul, abs_of_pos (show 0 < p.storage by payfund [])]

lemma cubeSep_lattice : CubeSep (p.lattice b) (p.pitch b) := by
  intro x hx y hy h
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! he; exact h (by ext; apply he)
  obtain ⟨n, hn⟩ := hx i
  obtain ⟨m, hm⟩ := hy i
  have : n ≠ m := by rintro rfl; exact hi (hn.trans hm.symm)
  have hnm : (1 : ℝ) ≤ |(n : ℝ) - m| := by
    exact_mod_cast show 1 ≤ |n - m| from Int.add_one_le_iff.mpr (abs_pos.mpr (sub_ne_zero.mpr this))
  refine ⟨i, ?_⟩
  rw [hn, hm, add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos (p.pitch_bounds b).1]
  exact le_mul_of_one_le_left (p.pitch_bounds b).1.le hnm

lemma cubeSep_sites : CubeSep (p.sites b) (p.pitch b) :=
  (cubeSep_lattice ..).mono inter_subset_left

lemma lattice_cube_cover (y : R3) :
    ∃ x ∈ p.lattice b, y ∈ cube x (p.pitch b) := by
  let a i := p.depot b i - 4 * p.grid
  let n i := round ((y i - a i) / p.pitch b)
  refine ⟨WithLp.toLp _ (fun i => a i + n i * p.pitch b), fun i => ⟨_, rfl⟩, ?_⟩
  refine mem_cube_iff.mpr fun i => ?_
  have hs := (p.pitch_bounds b).1
  have h : |(y i - a i) / p.pitch b - (n i : ℝ)| ≤ 1 / 2 := abs_sub_round _
  rw [div_sub' hs.ne', abs_div, abs_of_pos hs, div_le_iff₀ hs] at h
  simpa only [← sub_add_eq_sub_sub, one_div_mul_eq_div, mul_comm (p.pitch b) (n i : ℝ)] using h

lemma cube_sites_subset (x : R3) (hx : x ∈ p.sites b) :
    cube x (p.pitch b) ⊆ cube (p.depot b) (8 * p.grid + p.pitch b) := by
  intro y hy i
  obtain ⟨hy1, hy2⟩ := hy i
  obtain ⟨hx1, hx2⟩ := hx.2 i
  constructor <;> linarith

lemma finite_sites : (p.sites b).Finite :=
  (cubeSep_sites ..).finite (p.pitch_bounds b).1 (volume_cube_lt_top ..) (cube_sites_subset p b)

/-- Enough sites to cover the read region. Round on the infinite lattice;
the finite lattice (`sites`) cuts off beyond the region, even allowing one cube of margin. -/
lemma site_cover {y : R3} (hy : dist y (p.depot b) ≤ p.grid) :
    ∃ x ∈ p.sites b, y ∈ cube x (p.pitch b) := by
  obtain ⟨x, hx, hxy⟩ := p.lattice_cube_cover b y
  have hn : ‖x - p.depot b‖ < 4 * p.grid := by
    have h := dist_triangle x y (p.depot b)
    rw [dist_eq_norm, dist_comm x y, dist_eq_norm] at h
    payfund [h, hy, norm_sub_of_mem_cube hxy, p.pitch_bounds b]
  refine ⟨x, ⟨hx, fun i => ?_⟩, hxy⟩
  have hh := abs_lt.mp ((PiLp.norm_apply_le _ i).trans_lt hn)
  exact ⟨hh.1.le, hh.2⟩

end TierBudgets
end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
