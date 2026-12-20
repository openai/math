module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Cover
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.LimitBasic
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Action

/-! # R links right action via neutral bundle links -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
open Coh Filter

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {W V : Coh} [W.Here] [V.Here]
variable {L : Limit U (fun _ => W) V}
variable {P : GoodSet} [W.RRegular P] [V.RRegular P] [L.RFRegular P]
variable [Wide W.Neutral] [WideTensor W.Neutral] [Wide V.Neutral] [WideTensor V.Neutral]

section
variable (l : (L.rf P).UPLink)
    (X : ι → (W.C.narrow W.Neutral).Ob) (Y : (V.C.narrow V.Neutral).Ob)
    (a : L.BBind (fun i => (X i).widen) Y.widen)

include l a

def rightBind : (L.rf P).UPLink :=
  L.byCover
    (X := fun i => l.src i ⋆[W.ract P] X i) (Y := l.tgt ⋆[V.ract P] Y)
    ((l.coverRF.right a).retype
      (funext fun i => (W.rf_star P (l.src i) (X i)).symm)
      (V.rf_star P l.tgt Y).symm)

@[simp] theorem src_rightBind :
    (l.rightBind X Y a).src = fun i => l.src i ⋆[W.ract P] X i := rfl
@[simp] theorem tgt_rightBind :
    (l.rightBind X Y a).tgt = l.tgt ⋆[V.ract P] Y := rfl

@[simp] theorem vertex_rightBind (j) :
    (l.rightBind X Y a).vertex j = l.vertex j * a.link := by
  simp only [rightBind, Limit.vertex_byCover, Ultra.Cover.pt_retype, Ultra.Cover.pt_right]
  rfl

end

variable {l m : (L.rf P).UPLink}
  {X X' : ι → (W.C.narrow W.Neutral).Ob} {Y Y' : (V.C.narrow V.Neutral).Ob}
  {a : L.BBind (fun i => (X i).widen) Y.widen}
  {b : L.BBind (fun i => (X' i).widen) Y'.widen}

theorem Arr.rightBind {f g} (h : l.Arr m f g)
    {u : ι → (W.C.narrow W.Neutral).Arr} {v : (V.C.narrow V.Neutral).Arr}
    (k : a.link.Arr b.link (fun i => (u i).widen) v.widen) :
    (l.rightBind X Y a).Arr (m.rightBind X' Y' b)
      (fun i => f i ⋆[W.ract P] u i) (g ⋆[V.ract P] v) := by
  refine arr_of_gv ?_ ?_ (j := .tape 1) (by simp) ?_
  · filter_upwards [h.host, k.host] with i hf hu
    have : u i :ₒ X i ⟶ X' i :=
      ⟨Ob.widen_injective hu.src, Ob.widen_injective hu.tgt⟩
    rw [src_rightBind, src_rightBind]
    wt
  · have := h.on
    have : v :ₒ Y ⟶ Y' := ⟨Ob.widen_injective k.src, Ob.widen_injective k.tgt⟩
    rw [tgt_rightBind, tgt_rightBind]
    wt
  · simp only [vertex_rightBind, Coh.arr_gv_star, Ultra.BLink.g_mul]
    exact (h.vertex _).eta.mul k.eta

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
