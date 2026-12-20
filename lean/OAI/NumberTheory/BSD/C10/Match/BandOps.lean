module
public import OAI.NumberTheory.BSD.C10.Match.Bands
public import OAI.NumberTheory.BSD.C10.Match.SpanOps

/-!
# Band transport

Band assertions compose across products of cubes. The variance
budget adds, charged as sum over axes of quartic powers.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.C10.Carrier

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open scoped Matrix Matrix.Norms.Frobenius

variable {L M : Stage} [L.Tensor] [M.Tensor] [M.Full]
    [M.TensorFlat] [M.TensorVol] [L.Full] {c : Carrier L M} [c.Good]
    {I J : Idx} {E F : L.Obj}

namespace Profile.Band

variable {π : c.Profile}
    [Nonempty I] [Nonempty J]
    {s : Span (c.cube I E)} {t : Span (c.cube J F)}
    {q : QHerm I} {r : QHerm J} {u v ε : ℝ}
    (h : π.Band I s u q ε) (g : π.Good)

include h g

theorem braid (e : I ≃ J) (f : E ≅ₒ F)
    (hr : ∀ y, r.eval y = q.eval (y.submatrix e id)) :
    π.Band J (E := F) (s.map (c.braid I J e f).hom) u r ε where
  lo := (g.reg_braid I J e f _).mpr h.lo
  hi := (g.reg_braid I J e f _).mpr h.hi
  law y := by
    rw [Span.map_lo, Span.map_hi, ← Iso.cut_eq_map, ← Iso.cut_eq_map,
      g.spectrum_braid I J e f y s.le h.lo h.hi, hr,
      ← e.sum_comp (fun i => ‖y i ()‖ ^ 4)]
    exact h.law _

theorem block (k : π.Band J t v r ε) {z : QHerm (I ⊕ J)}
    (hz : ∀ x y, z.eval (Matrix.fromRows x y) = q.eval x + r.eval y) :
    π.Band (I.sum J) (E := E ⊗ₒ F)
      ((s.tens t).map (c.block I J E F).hom) (u*v) z ε := by
  have box (a b) : (c.blk I J E F).box a b = (c.block I J E F).hom.map (a ⊗ₛ b) := by
    rw [blk, rectOfIso_box, Iso.symm_symm]
  have lo : ((s.tens t).map (c.block I J E F).hom).lo =
      (c.blk I J E F).corner s.lo s.hi t.lo t.hi := by
    rw [Span.map_lo, Span.tens_lo, Hom.map_sup, Rect.corner, box, box]
  have hi : ((s.tens t).map (c.block I J E F).hom).hi =
      (c.blk I J E F).box s.hi t.hi := by
    rw [Span.map_hi, Span.tens_hi, box]
  constructor
  · rw [lo]
    exact (g.grid I J E F 0 0).reg_corner h.lo h.hi k.lo k.hi
  · rw [hi]
    exact (g.grid I J E F 0 0).reg_box h.hi k.hi
  · intro w
    rw [lo, hi, ← Matrix.fromRows_toRows w,
      g.spectrum_block I J E F _ _ s.le t.le h.lo h.hi k.lo k.hi, hz,
      Fintype.sum_sum_type, mul_add]
    exact (h.law _).mul (k.law _)

theorem boost (F : L.Obj) :
    π.Band I (E := E ⊗ₒ F)
      ((s.cyl (.left _ _)).map (c.boost I E F).hom) (u*F.vol) q ε := by
  have box (a b) : (c.bst I E F).box a b =
      (c.boost I E F).hom.map (a ⊗ₛ c.F.cut b) := by
    change (rectOfIso (c.boost I E F).symm).box a (c.F.cut b) = _
    rw [rectOfIso_box, Iso.symm_symm]
  have lo : ((s.cyl (.left _ _)).map (c.boost I E F).hom).lo =
      (c.bst I E F).corner s.lo s.hi ⊥ ⊤ := by
    rw [Span.map_lo, Span.cyl_lo, Slot.left_cut, Rect.corner_bot_right, box, AddFun.cut_top]
  have hi : ((s.cyl (.left _ _)).map (c.boost I E F).hom).hi =
      (c.bst I E F).box s.hi ⊤ := by
    rw [Span.map_hi, Span.cyl_hi, Slot.left_cut, box, AddFun.cut_top]
  constructor
  · rw [lo]
    exact (g.grid_boost I E F 0).reg_corner h.lo h.hi trivial trivial
  · rw [hi]
    exact (g.grid_boost I E F 0).reg_box h.hi trivial
  · intro x
    rw [lo, hi, g.spectrum_boost I E F x s.le bot_le h.lo h.hi, F.len_top,
      HeckeWeil.AR.len_bot, sub_zero, mul_comm u]
    exact (h.law x).amp F.vol_nonneg

end Profile.Band
end OAI.NumberTheory.BSD.C10.Carrier
