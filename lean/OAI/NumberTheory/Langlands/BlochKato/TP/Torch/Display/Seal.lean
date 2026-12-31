module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Bearing
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Rad
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FirstIndex
import OAI.NumberTheory.Langlands.Generators
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Seal: radial pins read Reed weights
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open ArithmeticIntersections Toric.Axis First Mixed OrdFrame

variable {μ : Type} [Finite μ] {g : ℕ} {T : PlaceTower} {M : Machine (frame g) T}
  {e : μ ≃ Fin g} {F : GField} {a : Vec g} {W : (frame g).Width}

lemma Display.bearing {r : ℝ} (D : Display M e F a W)
    (h : (M.reed F (axes a) W).Valid r W.w) : Bearing D := by
  intro p t
  obtain ⟨v, rfl⟩ := FinPlace.p_surjective (K := ℚ) p
  let d : Dial μ := .pin (Pin.base v.toPlace)
  let X := D.reel.emit d
  have fit (z : ℝ) (hz : 0 ≤ z) (le : z ≤ W.w) :
      X.gt (-z) = (M.reed F (axes a) W).index (Finsupp.single v.p z) := by
    let V := (frame g).width (W.w-z)
    have eq : V.w = W.w-z := width_w (sub_nonneg.mpr le)
    rw [show X = D.reel.emit d from rfl, Cartridge.gt_emit, neg_neg]
    refine (D.pin_rad v hz V (by linarith)).trans (M.rad_ker ⟨?_, V.nonneg, ?_⟩)
    · exact Finsupp.single_nonneg.mpr hz
    · simpa using eq.symm
  refine ⟨.min (.const 0) (.shift (-t) d), ⟨trivial, Pin.through_base ..⟩, ?_⟩
  rw [Cartridge.emit_min, Cartridge.emit_const, Cartridge.emit_shift, neg_zero, neg_neg]
  refine Score.ext_gt_nonneg le_sup_left (Reed.weight_nonneg _ _ _) fun s hs => ?_
  rw [h.gt_weight _ _ hs, Score.gt_sup, Score.gt_constant, ite_eq_right (not_lt_of_ge hs),
    bot_sup_eq, Score.gt_addConst, ← neg_sub]
  rcases le_total (t-s) 0 with hn | hn
  · rw [max_eq_right hn, Finsupp.single_zero, h.index_zero, ← le_bot_iff]
    apply le_trans (X.gt_antitone (neg_le_neg hn))
    rw [fit 0 le_rfl W.nonneg, Finsupp.single_zero, h.index_zero]
  rw [max_eq_left hn]
  rcases le_total (t-s) W.w with le | le
  · exact fit _ hn le
  rw [h.index_top (Finsupp.single_nonneg.mpr hn) (by simpa), ← top_le_iff]
  refine le_trans ?_ (X.gt_antitone (neg_le_neg le))
  rw [fit _ W.nonneg le_rfl, h.index_top (Finsupp.single_nonneg.mpr W.nonneg) (by simp)]

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
