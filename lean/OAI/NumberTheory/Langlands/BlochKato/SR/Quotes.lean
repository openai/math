module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Quote.Pay
public import OAI.NumberTheory.Langlands.BlochKato.SR.Swatch
import OAI.Analysis.Langlands.Age.Score.Kernel

/-! # Obtaining quotes, uniformly after sliding -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}

variable {f g : Age R.G}

lemma slide_u (t : ℝ) (z : R.Time) :
    vol t + (vol t)⁻¹ * Age.u z = (1 + Age.u ((R.shift t)⁻¹ * z)) * vol t := by
  rw [Age.u_mul, Age.u_inv, show Age.u (R.shift t) = vol t ^ 2 from (vol_sq t).symm]
  have := vol_pos t
  field_simp

lemma Quote.slide {C : ℝ} (Q : Quote R f 1 1 C) (t : ℝ) :
    Quote R (f.slide t) (vol t) (vol t)⁻¹ C where
  tile := Q.tile.slide t
  ha := vol_pos _
  hb := inv_pos.mpr (vol_pos t)
  ab := mul_inv_cancel₀ (vol_pos _).ne'
  nn := Q.nn
  h := by
    rw [slide_H, mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa using Q.h) (inv_pos.mpr (vol_pos t)).le
  v := by
    rw [slide_V, mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa using Q.v) (vol_pos t).le
  u z hz := by
    rw [slide_u]
    exact mul_le_mul_of_nonneg_right (by simpa using Q.u _ (slide_ne hz)) (vol_pos t).le
  tax z hz := by
    rw [Q.tile.slide_r, mul_comm, ← neg_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using Q.tax _ (slide_ne hz)) (vol_pos t).le

  col z hz := by
    rw [slide_H, slide_V, mul_inv_cancel_left₀ (vol_pos _).ne',
      inv_mul_cancel_left₀ (vol_pos _).ne', slide_u, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using Q.col _ (slide_ne hz)) (vol_pos t).le

namespace Spectrum.Tile

lemma uniform (hg : R.Tile g) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C, 0 ≤ C ∧ ∀ f : Age R.G, R.Tile f → f ≤ g →
      (∀ z, |R.M.K f z| ≤ K) → Quote R f 1 1 C := by
  obtain ⟨B, hB⟩ := hg.compact
  let m := Age.H g + Age.V g
  let u := 1 + Real.exp B
  let r := vol B * K
  let C := m + u + r + m*u
  have := hg.H
  have := hg.V
  have hm : 0 ≤ m := by unfold m; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  have hr : 0 ≤ r := mul_nonneg (vol_pos _).le hK
  have hmu := mul_nonneg hm hu
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C, hc, ?_⟩
  intro f hf h k
  have hz {z} (ne : f z ≠ 0) : z.1.toAdd ≤ B := by
    by_contra! hn
    exact ne (le_antisymm ((h z).trans_eq (hB z (fun hh => (not_le.mpr hn) hh.2))) (hf.nonneg z))
  have vz {z} (ne : f z ≠ 0) : 1 + Age.u z ≤ u :=
    add_le_add le_rfl (Real.exp_le_exp.mpr (hz ne))

  have hh := Age.H_mono h
  have hv := Age.V_mono h
  refine ⟨hf, one_pos, one_pos, mul_one _, hc, ?_, ?_, ?_, ?_, ?_⟩
  · unfold C; linarith [show m = Age.H g + Age.V g from rfl]
  · unfold C; linarith [show m = Age.H g + Age.V g from rfl]
  · intro z ne
    unfold C
    linarith [vz ne]
  · intro z ne
    have hk : Age.rt z * R.M.K f z ≤ r :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (k z)) (Age.rt_pos z).le).trans
        (mul_le_mul_of_nonneg_right (vol_mono (hz ne)) hK)
    unfold Age.Score.r C
    linarith [hf.V, mul_nonneg (Age.u_pos z).le hf.H]
  · intro z ne
    have hp := Age.u_pos z
    simp only [one_mul, mul_one]
    apply (mul_le_mul (add_le_add hh hv) (vz ne) (by positivity) hm).trans
    change m * u ≤ C
    unfold C
    linarith

lemma quote (hf : R.Tile f) : ∃ C, Quote R f 1 1 C := by
  obtain ⟨K, hK⟩ := R.M.bounded_K f
  obtain ⟨C, -, hC⟩ := hf.uniform K ((abs_nonneg _).trans (hK 1))
  exact ⟨C, hC _ hf le_rfl hK⟩

lemma quote_sub (hg : R.Tile g) (hf : R.Tile f) :
    ∃ C, Quote R g 1 1 C ∧
      ∀ t, f.slide t ≤ g → Quote R (g - f.slide t) 1 1 C := by
  obtain ⟨J, hJ⟩ := R.M.bounded_K g
  obtain ⟨K, hK⟩ := R.M.bounded_K f
  have h₁ := (abs_nonneg _).trans (hJ 1)
  have h₂ := (abs_nonneg _).trans (hK 1)
  obtain ⟨C, -, hC⟩ := hg.uniform (J + K) (by positivity)
  refine ⟨C, hC _ hg le_rfl (fun z => (hJ z).trans (le_add_of_nonneg_right h₂)), ?_⟩
  intro t h
  have hs := hg.sub (hf.slide t) h
  refine hC _ hs (sub_le_self _ (hf.slide t).nonneg) ?_
  intro z
  have e := hs.test.K_add (hf.slide t).test R.valid.toSound
  rw [sub_add_cancel] at e
  rw [show R.M.K (g - f.slide t) z = R.M.K g z - R.M.K (f.slide t) z from
    (eq_sub_iff_add_eq.mpr (congrFun e.symm z))]
  apply (abs_sub _ _).trans
  apply add_le_add (hJ z)
  rw [Age.slide, hf.test.K_left R.valid.toSound]
  exact hK _

end Spectrum.Tile
end OAI.NumberTheory.Langlands.BlochKato.SR
