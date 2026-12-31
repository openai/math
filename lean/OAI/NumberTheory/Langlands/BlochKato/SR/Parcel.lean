module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Swatch
public import OAI.NumberTheory.Langlands.BlochKato.SR.Trip.Route
import OAI.Analysis.Langlands.Age.Profile
import OAI.Analysis.Langlands.Age.Score.Kernel

/-! # Thermal intercept costs -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}

variable {f : Age R.G}

/-- Size control for a slot at volume scale E. -/
structure Parcel (R : Spectrum ι) (f : Age R.G) (B E : ℝ) : Prop where
  tile : R.Tile f
  tiny : R.Narrow f
  b : 0 ≤ B
  pos : 0 < E
  h : E * Age.H f ≤ B
  v : Age.V f ≤ E * B
  vec : ‖R.M.vec f‖ ≤ B
  sig (z) : f.sig z ≤ B
  tax (z) : f z ≠ 0 → |R.M.r f z| ≤ E * B

lemma Spectrum.Narrow.slide (hf : R.Narrow f) (x : ℝ) : R.Narrow (f.slide x) := by
  obtain ⟨a,l,h⟩ := hf
  refine ⟨a+x,l,?_⟩
  intro z hz
  obtain ⟨h₁,h₂⟩ := h _ (slide_ne hz)
  change |-x + z.1.toAdd - a| ≤ _ at h₁
  rw [show z.1.toAdd - (a+x) = -x + z.1.toAdd - a by ring]
  refine ⟨h₁, ?_⟩
  simpa [Spectrum.shift] using h₂

open _root_.MeasureTheory


lemma Spectrum.Tile.parcel (hf : R.Tile f) (hnt : R.Narrow f) :
    ∃ B, 0 ≤ B ∧ ∀ x, Parcel R (f.slide x) B (vol x) := by
  obtain ⟨C,hC,h⟩ := f.regular.bound
  have sig (z) : f.sig z ≤ C := by
    apply ((le_abs_self _).trans (h z)).trans
    exact mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
  obtain ⟨D,hD⟩ := hf.compact.hasCompactSupport.bddAbove_image
    (R.M.continuous_r f).abs.continuousOn
  let B := Age.H f + Age.V f + ‖R.M.vec f‖ + C + |D|
  have := hf.H
  have := hf.V
  have := norm_nonneg (R.M.vec f)
  have := abs_nonneg D
  have b : 0 ≤ B := by unfold B; positivity
  refine ⟨_, b, fun x => ⟨hf.slide x, hnt.slide x, b, vol_pos x, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [slide_H, mul_inv_cancel_left₀ (vol_pos _).ne']
    unfold B; linarith
  · rw [slide_V]
    apply mul_le_mul_of_nonneg_left _ (vol_pos x).le
    unfold B; linarith
  · rw [slide_norm]
    unfold B; linarith
  · intro z
    rw [Age.slide, Age.sig_left]
    exact (sig _).trans (by unfold B; linarith)
  · intro z hz
    rw [hf.slide_r, abs_mul, abs_of_pos (vol_pos x)]
    apply mul_le_mul_of_nonneg_left _ (vol_pos x).le
    apply le_trans (b := D)
    · exact hD ⟨_, subset_tsupport f (slide_ne hz), rfl⟩
    · unfold B; linarith [le_abs_self D]

lemma cost_scale (f : Age R.G) (c : ℝ) :
    R.cost (c • f) = c^2 * R.cost f := by
  rw [Spectrum.cost, map_smul, map_smul, LinearMap.smul_apply, Spectrum.cost]
  simp only [smul_eq_mul]
  ring

lemma cost_low (hf : 0 ≤ f) : -R.cost f ≤ ‖R.M.vec f‖^2 / 2 := by
  rw [Spectrum.cost, Age.Score.I_def, real_inner_self_eq_norm_sq]
  linarith [mul_nonneg (Age.H_nonneg hf) (Age.V_nonneg hf)]

lemma Trip.bill_const (hf : R.M.Test f) (v : ℝ) :
    Trip.bill R f (fun _ => v) = v * R.cost f := by
  rw [Trip.bill, integral_mul_const, ← hf.I, Spectrum.cost]
  ring

lemma Trip.bill_scale (hf : R.M.Test f) (c : ℝ) (N) :
    Trip.bill R (c • f) N = c^2 * Trip.bill R f N := by
  rw [Trip.bill, Trip.bill, ← integral_const_mul, hf.r_smul R.valid.toSound]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  change (c * f z) * (c * R.M.r f z) * _ = _
  ring

namespace Parcel
variable {B E : ℝ} (F : Parcel R f B E)

include F

/-- Variable-temperature bill, needed at dummy cooling nodes. -/
lemma bill_le {N : R.Time → ℝ} (hc : Continuous N) (hn : 0 ≤ N)
    {U : ℝ} (hU : 0 ≤ U) (h : ∀ z, f z ≠ 0 → N z ≤ U) :
    Trip.bill R f N ≤ B^2 * (U/2) := by

  have i : Integrable (fun z => f z * R.M.r f z * (N z / 2)) (TimeGroup.kappa R.G) :=
    ((F.tile.continuous.mul (R.M.continuous_r f)).mul (hc.div_const _))
      |>.integrable_of_hasCompactSupport (F.tile.compact.hasCompactSupport.mul_right.mul_right)
  have eb := mul_nonneg F.pos.le F.b
  calc
    _ ≤ ∫ z, f z * (E*B*(U/2)) ∂TimeGroup.kappa R.G := by
      apply integral_mono i (f.integrable.mul_const _)
      intro z
      dsimp only
      rw [mul_assoc]
      by_cases ne : f z = 0
      · simp [ne]
      apply mul_le_mul_of_nonneg_left _ (F.tile.nonneg z)
      exact mul_le_mul ((le_abs_self _).trans (F.tax _ ne))
        (by gcongr; exact h z ne) (div_nonneg (hn z) (by norm_num)) eb
    _ = E * Age.H f * B * (U/2) := by rw [integral_mul_const, Age.H_def]; ring
    _ ≤ _ := by rw [sq]; gcongr; exacts [F.b, F.h]

end Parcel
end OAI.NumberTheory.Langlands.BlochKato.SR
