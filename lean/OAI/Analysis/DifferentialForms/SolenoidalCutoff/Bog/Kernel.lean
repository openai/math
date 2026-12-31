module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.DifferentialForms.SolenoidalCutoff.Bog.Family
public import OAI.Analysis.VectorCalculus.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Estimates for the two homotopies

Here we bound all operators except `trim` and also record some facts on ingredients
(e.g., bump normalization). No differentiation is needed beyond that in the general
`Family` API.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.DifferentialForms

@[expose] public noncomputable section

open Set Filter Metric _root_.MeasureTheory
open scoped ContDiff Topology

namespace SolenoidalCutoff.Bog
open scoped FastNormed FastVector

variable (𝕜 : Type) [RCLike 𝕜]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {a x : R3} {R : ℝ}

variable (E F) in
abbrev Contraction := R3 →L[ℝ] E →L[ℝ] F

variable (E F) in
abbrev Symbol := Fin 3 → E →L[ℝ] F

def ofVec [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F]
    (L : V 3 𝕜 →L[𝕜] E →L[𝕜] F) (hL : ‖L‖ ≤ 1) : Bil 𝕜 R3 E F where
  map := (L.bilinearRestrictScalars ℝ).comp (ofRealVec 𝕜)
  norm_le := by
    apply (ContinuousLinearMap.opNorm_comp_le ..).trans
    rw [ContinuousLinearMap.norm_bilinearRestrictScalars]
    exact ProductBound.le_one hL (norm_nonneg _) norm_ofRealVec_le_one
  smul c x y := (L (ofRealVec 𝕜 x)).map_smul c y

def bDot : Bil 𝕜 R3 (V 3 𝕜) 𝕜 := ofVec 𝕜 (dotCLM 𝕜) norm_dotCLM_le
def bCross : Bil 𝕜 R3 (V 3 𝕜) (V 3 𝕜) := ofVec 𝕜 (crossCLM 𝕜) norm_crossCLM_le
def bVec : Bil 𝕜 R3 𝕜 (V 3 𝕜) :=
  ofVec 𝕜 (ContinuousLinearMap.lsmul 𝕜 𝕜).flip
    (by rw [ContinuousLinearMap.opNorm_flip]; exact ContinuousLinearMap.opNorm_lsmul_le)

variable {𝕜}
def Bil.neg (L : Bil 𝕜 Q E F) : Bil 𝕜 Q E F where
  map := -L.map
  norm_le := (norm_neg L.map).le.trans L.norm_le
  smul c x y := by
    change -(L.map x (c • y)) = c • -L.map x y
    rw [L.smul, smul_neg]

theorem coeff_param (f : Q → E) {u A w} (hA : 0 ≤ A)
    (hc : ContDiff ℝ ∞ f) (h : ∀ q x, (q, x) ∈ u → ‖f q‖ ≤ A) :
    Coeff (fun q _ => f q) u A w where
  nonneg := hA
  smooth := hc.comp contDiff_fst
  jetAt _ _ _ _ _ hx := (JetBoundAt.const _).weaken (h _ _ hx)

section Star

theorem smooth_ray : ContDiff ℝ ∞ (Function.uncurry (ray a)) :=
  contDiff_const.add (contDiff_fst.smul (contDiff_snd.sub contDiff_const))

theorem ray_mem {t : ℝ} (ht : t ∈ unitInterval) : ray a t x ∈ segment ℝ a x :=
  ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel _ _,
    by rw [ray, sub_smul, one_smul, smul_sub]; abel⟩

theorem norm_unit {t : ℝ} (ht : t ∈ unitInterval) : ‖t‖ ≤ 1 := by
  simpa [Real.norm_of_nonneg ht.1] using ht.2

theorem star_on (hR : 0 ≤ R) (n : ℕ) (L : Bil 𝕜 R3 E F) :
    On 𝕜 (star a (L.map · ·) n) (closedBall a R) (closedBall a R) (2 * R) R := by
  have h : Family 𝕜 (fun t (f : R3 → E) x => f (ray a t x))
      (closedBall a R) (unitInterval ×ˢ closedBall a R) 1 R := by
    refine Family.pull hR _ smooth_ray ?_ ?_
    · exact fun _ hx => (convex_closedBall a R).segment_subset
        (mem_closedBall_self hR) hx.2 (ray_mem hx.1)
    · intro t x hx
      exact ⟨a - t • a, t, norm_unit hx.1, fun _ => by rw [ray, smul_sub]; abel⟩
  have hm : Coeff (fun _ x => x - a) (unitInterval ×ˢ closedBall a R) (2 * R) R := by
    refine ⟨by positivity, contDiff_snd.sub contDiff_const, ?_⟩
    intro k σ h _ hh hw _ x hx
    simp_rw [sub_eq_neg_add]
    exact JetBoundAt.id.shift.weaken (by
      rw [← sub_eq_neg_add, max_eq_right hh, two_mul]
      exact add_le_add (mem_closedBall_iff_norm.mp hx.2) hw)
  have hc : Coeff (fun t _ => t ^ n) (unitInterval ×ˢ closedBall a R) 1 R :=
    coeff_param _ zero_le_one (contDiff_id.pow n)
      (fun _ _ hx => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_unit hx.1))
  rw [star_def, ← mul_one (2 * R), ← one_mul (_ * 1)]
  exact ((h.mult L hm).mult (scalar 𝕜 F) hc).unitIntegral (nonempty_closedBall.mpr hR)

theorem starGrad_on (hR : 0 ≤ R) :
    On 𝕜 (starGrad (𝕜 := 𝕜) a) (closedBall a R) (closedBall a R) (2 * R) R := by
  exact star_on hR 0 (bDot 𝕜)

theorem starCurl_on (hR : 0 ≤ R) :
    On 𝕜 (starCurl (𝕜 := 𝕜) a) (closedBall a R) (closedBall a R) (2 * R) R := by
  exact star_on hR 1 (bCross 𝕜).neg

theorem starDiv_on (hR : 0 ≤ R) :
    On 𝕜 (starDiv (𝕜 := 𝕜) a) (closedBall a R) (closedBall a R) (2 * R) R :=
  star_on hR 2 (bVec 𝕜)

end Star

/-! ### Bump normalization -/

theorem mass_lower (hR : 0 < R) :
    volume.real (closedBall a (R / 4)) ≤ mass a R := by
  have hs : R / 4 < R / 2 := by linarith
  have hi : Integrable (cutBall a (R / 4) (R / 2)) :=
    contDiff_cutBall.continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_cutBall (by positivity) hs)
  have h := setIntegral_le_integral (s := closedBall a (R / 4)) hi
    (Eventually.of_forall fun _ => cutBall_nonneg)
  rw [setIntegral_congr_fun (g := fun _ => 1) measurableSet_closedBall
      (fun _ hx => cutBall_one hs hx), setIntegral_const, smul_eq_mul, mul_one] at h
  exact h

theorem mass_pos (hR : 0 < R) : 0 < mass a R :=
  lt_of_lt_of_le (ENNReal.toReal_pos
    (measure_closedBall_pos volume a (by positivity)).ne'
    (isCompact_closedBall ..).measure_ne_top) (mass_lower hR)

theorem volume_bound (hR : 0 < R) : volume.real (domain R) ≤ 512 * mass a R := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_lower hR) (by norm_num))
  unfold domain
  rw [Measure.addHaar_real_closedBall _ _ (by positivity),
      Measure.addHaar_real_closedBall _ _ (by positivity),
      finrank_euclideanSpace, Fintype.card_fin]
  exact le_of_eq (by ring)

theorem integral_bump (hR : 0 < R) : ∫ y, bogBump a R y = 1 := by
  unfold bogBump
  rw [integral_smul, smul_eq_mul]
  exact inv_mul_cancel₀ (mass_pos hR).ne'

theorem smooth_bump : ContDiff ℝ ∞ (bogBump a R) := by
  unfold bogBump
  exact (contDiff_const (c := (mass a R)⁻¹)).smul (contDiff_cutBall (a := a))

theorem bump_zero (hR : 0 < R) (hx : R / 2 ≤ dist x a) : bogBump a R x = 0 := by
  unfold bogBump
  rw [cutBall_zero (by positivity) (by linarith) hx, smul_zero]

theorem jetNorm_bump (hR : 0 < R) {k : ℕ} {σ h} (hσ : 2 ≤ σ) (hh : h ≤ R / 32768) :
    JetBoundAt k σ h (bogBump a R) x (36 / mass a R) := by
  unfold bogBump
  have hcut : JetBoundAt k σ h (cutBall a (R / 4) (R / 2)) x 36 :=
    (jetAt_cutBall (by positivity) (by linarith)).mono le_rfl hσ (by linarith)
  have hp : 0 < mass a R := mass_pos hR
  simpa [Real.norm_eq_abs, abs_of_pos hp, div_eq_inv_mul] using hcut.const_smul (mass a R)⁻¹

/-! ### Compact kernel -/

abbrev Param := ℝ × R3

def foot (p : Param) (x : R3) : R3 := x - p.1 • p.2
def tip (p : Param) (x : R3) : R3 := x + (1 - p.1) • p.2

theorem smooth_foot : ContDiff ℝ ∞ (Function.uncurry foot) :=
  contDiff_snd.sub (contDiff_fst.fst.smul contDiff_fst.snd)

theorem smooth_tip : ContDiff ℝ ∞ (Function.uncurry tip) :=
  contDiff_snd.add ((contDiff_const.sub contDiff_fst.fst).smul contDiff_fst.snd)

theorem dist_tip (p : Param) : dist (tip p x) (foot p x) = ‖p.2‖ := by
  rw [dist_eq_norm, tip, foot, sub_smul, one_smul]
  congr 1
  abel

abbrev inputs (a : R3) (R : ℝ) := closedBall a (3 * R)
abbrev outputs (R : ℝ) := (unitInterval ×ˢ domain R) ×ˢ (univ : Set R3)

theorem coeff_bump (hR : 0 < R) :
    Coeff (fun p x => bogBump a R (foot p x)) (outputs R)
      (36 / mass a R) (R / 32768) where
  nonneg := div_nonneg (by norm_num) (mass_pos hR).le
  smooth := smooth_bump.comp smooth_foot
  jetAt hσ _ hh p x _ := by
    simp only [foot, sub_eq_neg_add]
    exact (jetNorm_bump hR hσ hh).shift

variable (𝕜 E) in
theorem slide_family (hR : 0 < R) :
    Family 𝕜 (fun p (f : R3 → E) x => slide a R f p.1 x p.2) (inputs a R) (outputs R)
      (36 / mass a R) (R / 32768) := by
  have h : Family 𝕜 (fun p (f : R3 → E) x => f (tip p x))
      (inputs a R) {z | tip z.1 z.2 ∈ inputs a R} 1 (R / 32768) :=
    Family.pull (by positivity) _ smooth_tip (fun _ h => h)
      (fun p _ _ => ⟨(1 - p.1) • p.2, 1, by simp, fun _ => by rw [tip, one_smul, add_comm]⟩)
  rw [← mul_one (36 / _)]
  refine h.mask (scalar 𝕜 E) (coeff_bump hR) ?_
  intro p x hx
  rcases le_or_gt (dist (foot p x) a) (R / 2) with h | h
  · left
    have ht : dist (tip p x) a < 3 * R := by
      apply lt_of_le_of_lt (dist_triangle _ (foot p x) _)
      rw [dist_tip]
      have hu : ‖p.2‖ ≤ 2 * R := mem_closedBall_zero_iff.mp hx.1.2
      linarith
    exact (smooth_tip.continuous.continuousWithinAt (x := (p, x)))
      (closedBall_mem_nhds_of_mem ht)
  · right
    filter_upwards [((smooth_foot.continuous.dist continuous_const).tendsto (p, x)) (Ioi_mem_nhds h)]
      with z hz using bump_zero hR (le_of_lt hz)

theorem kernel_family (hR : 0 < R) (L : Bil 𝕜 R3 E F) (n : ℕ) :
    Family 𝕜 (fun p f x => kernel a R (L.map · ·) n f p.1 x p.2)
      (inputs a R) (outputs R) (2 * R * (36 / mass a R)) (R / 32768) := by
  have h := (slide_family (a := a) 𝕜 E hR).mult L
    (coeff_param Prod.snd (mul_nonneg (by norm_num) hR.le) contDiff_snd
      (fun _ _ hx => mem_closedBall_zero_iff.mp hx.1.2))
  rw [← one_mul (2 * R * _)]
  exact h.mult (scalar 𝕜 F) (coeff_param (fun p : Param => -(p.1 ^ n)) zero_le_one
    (contDiff_fst.pow n).neg
    (fun _ _ hx => by rw [norm_neg, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_unit hx.1.1)))

theorem bog_on (hR : 0 < R) (L : Bil 𝕜 R3 E F) (n : ℕ) :
    On 𝕜 (bog a R (L.map · ·) n) (inputs a R) univ (36864 * R) (R / 32768) := by
  have hi : (inputs a R).Nonempty := nonempty_closedBall.mpr (by positivity)
  have h := (kernel_family (a := a) hR L n).integral (v := unitInterval ×ˢ univ)
    (D := domain R) volume (isCompact_closedBall ..) (fun u t => (t, u))
    (contDiff_snd.prodMk contDiff_fst)
    (fun hx _ hu => ⟨⟨hx.1, hu⟩, hx.2⟩)
  rw [bog_def]
  refine (h.unitIntegral hi).weaken hi ?_
  have hp : 0 < mass a R := mass_pos hR
  grw [volume_bound (a := a) hR]
  exact le_of_eq (by field_simp; ring)

theorem bogCurl_eq :
    bogCurl (𝕜 := 𝕜) a R = bog a R ((bCross 𝕜).neg.map · ·) 1 := rfl

theorem bogDiv_eq :
    bogDiv (𝕜 := 𝕜) a R = bog a R ((bVec 𝕜).map · ·) 0 := rfl

/-! ### Geometry and endpoints -/

variable {f : R3 → E} {t : ℝ} {u : R3}

theorem slide_support (hR : 0 < R) (hf : Function.support f ⊆ closedBall a R)
    (h : slide a R f t x u ≠ 0) :
    u ∈ domain R ∧ (t ∈ unitInterval → x ∈ closedBall a R) := by
  change bogBump a R (foot (t, u) x) • f (tip (t, u) x) ≠ 0 at h
  have hf' : dist (foot (t, u) x) a < R / 2 :=
    lt_of_not_ge fun h' => h (by rw [bump_zero hR h', zero_smul])
  have ht : tip (t, u) x ∈ closedBall a R := hf (fun he => h (by rw [he, smul_zero]))
  have hfw : dist (foot (t, u) x) a ≤ R := by linarith
  constructor
  · rw [domain, mem_closedBall_zero_iff, two_mul]
    calc
      ‖u‖ = dist (tip (t, u) x) (foot (t, u) x) := (dist_tip (x := x) (t, u)).symm
      _ ≤ _ := (dist_triangle_right _ _ a).trans (add_le_add (mem_closedBall.mp ht) hfw)
  · intro ht'
    have he : ray (foot (t, u) x) t (tip (t, u) x) = x := by
      rw [ray, foot, tip]
      dsimp only
      rw [sub_smul, one_smul, show x + (u - t • u) - (x - t • u) = u by abel, sub_add_cancel]
    rw [← he]
    exact (convex_closedBall a R).segment_subset
      (mem_closedBall.mpr hfw) ht (ray_mem ht')

theorem slide_full (hR : 0 < R) (hf : Function.support f ⊆ closedBall a R) :
    (∫ u in domain R, slide a R f t x u) = ∫ u, slide a R f t x u := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => ?_)
  by_contra h
  exact hu (slide_support hR hf h).1

theorem slide_zero (hR : 0 < R) (hf : Function.support f ⊆ closedBall a R) :
    (∫ u in domain R, slide a R f 0 x u) = bogBump a R x • ∫ y, f y := by
  rw [slide_full hR hf]
  simp only [slide, zero_smul, sub_zero, one_smul]
  rw [integral_smul, integral_add_left_eq_self]

theorem slide_one [CompleteSpace E] (hR : 0 < R)
    (hf : Function.support f ⊆ closedBall a R) :
    (∫ u in domain R, slide a R f 1 x u) = f x := by
  rw [slide_full hR hf]
  simp only [slide, one_smul, sub_self, zero_smul, add_zero]
  rw [integral_smul_const, integral_sub_left_eq_self, integral_bump hR, one_smul]

theorem support_bog (hR : 0 < R) (hf : Function.support f ⊆ closedBall a R)
    (A : Contraction E F) (n : ℕ) :
    Function.support (bog a R (A · ·) n f) ⊆ closedBall a R := by
  intro x hx
  by_contra h
  apply hx
  rw [bog_def]
  have he : ∀ t ∈ unitInterval, (∫ u in domain R, kernel a R (A · ·) n f t x u) = 0 := by
    intro t ht
    have hs (u : R3) : slide a R f t x u = 0 := by
      by_contra h'
      exact h ((slide_support hR hf h').2 ht)
    simp [kernel, hs]
  exact (setIntegral_congr_fun (g := fun _ => 0) measurableSet_Icc (fun t => he t)).trans
    (integral_zero _ _)

end SolenoidalCutoff.Bog

end

end OAI.Analysis.DifferentialForms
