module
public import OAI.NumberTheory.BSD.RADCOM.C13.Stock

/-! Stock identifications. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Stock
open Translation

variable {T : Tower} [T.Bridge]
    {W D : Coh} [W.Coords] [D.Coords]
    {Ps : GoodSet} [W.RRegular Ps] [D.RRegular Ps]
    [EvalTheory] {G : QGroup}
    {i : W.Strong D} [i.Coords] {Q : Tests T W.N}
    {R : Rotation (W.evalBase Ps) G} {K : ℝ}
    {n : ℕ} {M : Mix T D n}
    {j : Fin n} {o : Renew.Output W D Ps G T}
    {d : ℕ} {v : PhaseV T W Ps G} {V : Vertical T D}
    {Q' : Tests T D.N} {s : PhaseV T D Ps G}
    (h : Stock i Q R K M j o (d := d) v V Q' s)
include h

lemma gen_eq [RFTransport] (B r) :
    (s.vertical B r).gen = (v.vertical B r).gen.push i.g := by
  rw [h.push]
  apply Pen.mk.injEq .. |>.mpr
  refine ⟨rfl,rfl,?_,?_⟩
  · exact funext fun _ => i.ob_gv_rf ..
  · exact funext fun _ => funext fun _ => funext fun _ => i.arr_gv_rf ..

lemma base_obj {a : HMat ℕ} (ha : a.DP (Y d)) (B r) :
    (V.pen B r).obj a = (Vertical.base v o a).S B r := by
  simpa only [add_zero, HMat.diagonal_zero] using
    h.vertical.grid B r ha HMat.Width.zero

end OAI.NumberTheory.BSD.RADCOM.C13.Stock
