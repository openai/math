module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Swatch
import OAI.Analysis.Langlands.Age.Score.Kernel

/-! # Thickness-preserving pitch shift -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Skate

open Analysis.Langlands

open Age
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}

def roll (t : ℝ) : Age R.G →ₗ[ℝ] Age R.G where
  toFun f := vol (-t) • f.slide t
  map_add' _ _ := by
    ext z
    simp [slide_apply, mul_add]
  map_smul' _ _ := by
    ext z
    simp [slide_apply]; ring

lemma roll_apply (t) (f : Age R.G) : roll t f = vol (-t) • f.slide t := rfl

lemma roll_add (t s) (f : Age R.G) : roll t (roll s f) = roll (s+t) f := by
  rw [roll_apply s, map_smul, roll_apply, slide_add, roll_apply, smul_smul,
    ← vol_add, ← neg_add]

lemma slot (T t : ℝ) (f : Age R.G) : V (T • roll t f) = T * V f := by
  rw [roll_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul, slide_V,
    vol_neg, inv_mul_cancel_left₀ (vol_pos _).ne']

lemma thick (T t : ℝ) (f : Age R.G) (z) :
    u z * (T • roll t f) z =
      T * (u ((R.shift t)⁻¹*z) * f ((R.shift t)⁻¹*z)) := by
  rw [roll_apply, Age.smul_apply, Age.smul_apply, slide_apply,
    u_mul, u_inv, show u (R.shift t) = _ from (vol_sq t).symm, vol_neg]
  ring

variable {f : Age R.G}

lemma roll_ne {T t : ℝ} {z} (h : (T • roll t f) z ≠ 0) :
    f ((R.shift t)⁻¹*z) ≠ 0 :=
  slide_ne (right_ne_zero_of_mul (right_ne_zero_of_mul h))

lemma tile (hf : R.Tile f) {T : ℝ} (hT : 0 ≤ T) (t) : R.Tile (T • roll t f) :=
  ((hf.slide t).smul (vol_pos _).le).smul hT

lemma cost (hf : R.Tile f) (T t z) :
    R.M.K (T • roll t f) z =
      T * vol (-t) * R.M.K f ((R.shift t)⁻¹*z) := by
  rw [roll_apply, smul_smul, (hf.slide t).test.K_smul R.valid.toSound,
    Pi.smul_apply]
  change T * vol (-t) * R.M.K (f.left (R.shift t)) z = _
  rw [hf.test.K_left R.valid.toSound]

lemma scalar (hf : f.Scalar) (T t : ℝ) : (T • roll t f).Scalar := by
  intro z
  simp only [roll_apply, Age.smul_apply]
  rw [slide_scalar hf t z]

lemma color (hf : R.PureColor f) (T t : ℝ) : R.PureColor (T • roll t f) := by
  obtain ⟨⟨l,hl⟩,e⟩ := hf
  refine ⟨⟨l, fun z hz => ?_⟩, fun x a b ab => ?_⟩
  · by_contra h
    exact roll_ne h (hl _ (by simpa [Spectrum.shift]))
  · simp only [roll_apply, Age.smul_apply, slide_apply]
    have lift (c) : (R.shift t)⁻¹ * (x,c) = (((R.shift t)⁻¹).1 * x,c) :=
      Prod.ext rfl (by simp [Spectrum.shift])
    rw [lift, lift, e _ a b ab]

end OAI.NumberTheory.Langlands.BlochKato.SR.Skate
