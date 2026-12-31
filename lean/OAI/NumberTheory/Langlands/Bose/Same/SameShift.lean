module

public import OAI.NumberTheory.Langlands.Bose.Same
public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
public import OAI.NumberTheory.Langlands.Tensor.BasicOps

/-! # Shifts preserve interchangeability -/

public section
namespace OAI.NumberTheory.Langlands.Bose.Same

open Tensor

variable [SheetAPI] {E K : Type} [Field K] {p : Price E K} {τ}
  {A : Type} [AddCommMonoid A] [Module K A] {x y : Sheet E A}

theorem shift (h : Same p x y) (hp : p.Law τ) (c : ℝ) :
    Same p (x.shift c) (y.shift c) := by
  intro s
  rw [Sheet.zipWith_shift_right, Sheet.zipWith_shift_right, hp.sheet.shift, hp.sheet.shift, h]

theorem translate [AddCommGroup E] [Module ℝ E] (h : Same p x y)
    (hp : p.Law τ) (hτ : τ.side = 0) (hd : p.FlatGap τ) (z : E) :
    Same p (x.place (z + ·)) (y.place (z + ·)) := by
  intro s
  have f : (fun v => z + (-z + v)) = id := funext (add_neg_cancel_left z)
  have e := h (s.place (-z + ·))
  replace e := (hp.sheet.translate hτ hd _ z).trans (e.trans
    (hp.sheet.translate hτ hd _ z).symm)
  simpa only [Sheet.place_zipWith, Sheet.place_place, f, Sheet.place_id] using e

end OAI.NumberTheory.Langlands.Bose.Same
