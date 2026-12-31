module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum
import OAI.Analysis.Langlands.Age.Score.Kernel
import OAI.Analysis.Langlands.Age.Convolve

/-! # Utilities for tiles and pitch translations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}

open Multiplicative

variable {f g : Age R.G}

/-- Scale on sliding by x. -/
def vol (x : ℝ) : ℝ := Real.exp (x / 2)

lemma vol_pos (x : ℝ) : 0 < vol x := Real.exp_pos _

@[simp] lemma vol_zero : vol 0 = 1 := by simp [vol]

lemma vol_neg (x : ℝ) : vol (-x) = (vol x)⁻¹ := by
  rw [vol, neg_div, Real.exp_neg, vol]

lemma vol_add (x y : ℝ) : vol (x + y) = vol x * vol y := by
  rw [vol, add_div, Real.exp_add]
  rfl

lemma vol_mono : Monotone vol := fun _ _ h =>
  Real.exp_le_exp.mpr (by linarith)

lemma vol_sq (x : ℝ) : vol x ^ 2 = Real.exp x := by
  rw [vol, sq, ← Real.exp_add, add_halves]

/-- Shift by pitch. -/
def Spectrum.shift (R : Spectrum ι) (x : ℝ) : R.Time := (ofAdd x, 1)

lemma slide_apply (f : Age R.G) (t z) :
    f.slide t z = (vol t)⁻¹ * f ((R.shift t)⁻¹ * z) :=
  Age.left_apply ..

lemma slide_add (f : Age R.G) (s t : ℝ) :
    (f.slide s).slide t = f.slide (s+t) := by
  rw [Age.slide, Age.slide, Age.slide, Age.left_left, add_comm]
  simp

lemma slide_zero (f : Age R.G) : f.slide 0 = f :=
  f.left_one

lemma slide_H (f : Age R.G) (t) : Age.H (f.slide t) = (vol t)⁻¹ * Age.H f :=
  Age.H_left ..

lemma slide_V (f : Age R.G) (t) : Age.V (f.slide t) = vol t * Age.V f :=
  Age.V_left ..

lemma slide_norm (f : Age R.G) (t) : ‖R.M.vec (f.slide t)‖ = ‖R.M.vec f‖ :=
  R.valid.toSound.norm_left ..

lemma slide_scalar (hf : f.Scalar) (t) : (f.slide t).Scalar := by
  intro z
  rw [slide_apply, slide_apply, hf (_ * z), hf (_ * (_, _))]
  rfl

lemma slide_ne {t z} (h : f.slide t z ≠ 0) : f ((R.shift t)⁻¹ * z) ≠ 0 :=
  right_ne_zero_of_mul (slide_apply f t z ▸ h)

namespace Spectrum.Tile

lemma convolve (cf : f.Compact) (cg : g.Compact) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    R.Tile (f.convolve g) where
  nonneg := Age.convolve_nonneg cf cg hf hg
  compact := cf.convolve cg
  continuous := Age.continuous_convolve cf cg
  test := R.valid.toSound.test_convolve cf cg

lemma sub (hf : R.Tile f) (hg : R.Tile g) (le : g ≤ f) : R.Tile (f - g) where
  nonneg := sub_nonneg.mpr le
  compact := hf.compact.sub hg.compact
  continuous := hf.continuous.sub hg.continuous
  test := hf.test.sub hg.test

lemma smul (hf : R.Tile f) {c : ℝ} (hc : 0 ≤ c) : R.Tile (c • f) where
  nonneg z := mul_nonneg hc (hf.nonneg z)
  compact := hf.compact.smul _
  continuous := hf.continuous.const_mul _
  test := hf.test.smul _

lemma left (hf : R.Tile f) (a) : R.Tile (f.left a) where
  nonneg := by simpa using Age.left_mono a hf.nonneg
  compact := hf.compact.left a
  continuous := by
    simp_rw [show ⇑(f.left a) = _ from funext (Age.left_apply f a)]
    exact continuous_const.mul (hf.continuous.comp (continuous_const.mul continuous_id))
  test := hf.test.left R.valid.toSound a

lemma slide (hf : R.Tile f) (t) : R.Tile (f.slide t) := hf.left _

lemma slide_r (hf : R.Tile f) (t z) :
    R.M.r (f.slide t) z = vol t * R.M.r f ((R.shift t)⁻¹ * z) :=
  hf.test.r_left R.valid.toSound _ _

end Spectrum.Tile

open _root_.MeasureTheory


lemma H_pos (hf : Continuous (⇑f)) (hf0 : 0 ≤ f) {z} (hz : f z ≠ 0) :
    0 < Age.H f :=
  integral_pos_of_integrable_nonneg_nonzero hf f.integrable hf0 hz

lemma V_pos (hf : Continuous (⇑f)) (hf0 : 0 ≤ f) {z} (hz : f z ≠ 0) :
    0 < Age.V f :=
  integral_pos_of_integrable_nonneg_nonzero (Age.continuous_u.mul hf) f.integrable_u
    (fun z => mul_nonneg (Age.u_pos z).le (hf0 z))
    (mul_ne_zero (Age.u_pos z).ne' hz)

/-- Scalar plateau. -/
lemma Spectrum.plateau (R : Spectrum ι) (A : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ f : Age R.G, R.Tile f ∧ f.Scalar ∧
      ∀ z, |z.1.toAdd| ≤ A → f z = c := by
  obtain ⟨p, cp, hp, hp0, hp1, _⟩ := R.valid.rich.bump 1 Set.univ Filter.univ_mem
  have hph := H_pos hp hp0 hp1.ne'
  obtain ⟨B, hB⟩ := cp
  have cp' : p.Compact := ⟨B, hB⟩
  let D := A + B + 1
  let g : Age R.G := Age.box (1/2) (-D) D
  have cg : g.Compact := Age.compact_box ..
  refine ⟨(c / Age.H p) • p.convolve g, ?_, ?_, ?_⟩
  · exact (Tile.convolve cp' cg hp0 (Age.box_nonneg _ _ _)).smul (by positivity)
  · intro z
    change _ * (p.convolve g z) = _ * (p.convolve g (z.1, 1))
    rw [Age.convolve_apply cp' cg, Age.convolve_apply cp' cg]
    rfl
  · intro z hz
    have e : p.convolve g z = Age.H p := by
      rw [Age.convolve_apply cp' cg, Age.H_def]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro y
      by_cases hy : y.1.toAdd ∈ Set.Icc (-B) B
      · have hyz : (y⁻¹ * z).1.toAdd ∈ Set.Ioc (-D) D := by
          change -y.1.toAdd + z.1.toAdd ∈ _
          constructor <;> unfold D <;> linarith [hy.1, hy.2, abs_le.mp hz]
        simp only [g, Age.box_apply, ite_eq_left hyz, sub_self, zero_mul, Real.exp_zero, mul_one]
      · simp [hB y hy]
    change c / Age.H p * (p.convolve g z) = c
    rw [e, div_mul_cancel₀ _ hph.ne']


lemma Spectrum.Tile.majorant (hf : R.Tile f) (A : ℝ) :
    ∃ g : Age R.G, R.Tile g ∧ g.Scalar ∧ ∀ t, |t| ≤ A → f.slide t ≤ g := by
  obtain ⟨B, hB⟩ := hf.compact
  obtain ⟨C, hC⟩ := f.bounded
  obtain ⟨g, hg, hs, he⟩ := R.plateau (A + B)
    (mul_nonneg (vol_pos A).le ((abs_nonneg _).trans (hC 1)))
  refine ⟨_, hg, hs, fun t ht z => ?_⟩
  change f.slide t z ≤ g z
  rw [slide_apply]
  by_cases hz : ((R.shift t)⁻¹ * z).1.toAdd ∈ Set.Icc (-B) B
  · change -t + z.1.toAdd ∈ _ at hz
    have hz' : |z.1.toAdd| ≤ A + B := by
      rw [abs_le]
      constructor <;> linarith [abs_le.mp ht, hz.1, hz.2]
    rw [he z hz', ← vol_neg]
    exact mul_le_mul (vol_mono ((neg_le_abs t).trans ht))
      ((le_abs_self _).trans (hC _)) (hf.nonneg _) (vol_pos A).le
  · rw [hB _ hz, mul_zero]
    exact hg.nonneg z

end OAI.NumberTheory.Langlands.BlochKato.SR
