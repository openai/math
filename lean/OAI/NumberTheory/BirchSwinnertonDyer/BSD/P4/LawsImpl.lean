module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.SpectatorRibbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ReadDress
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PeelRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWirePlay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Valid.Over

/-!
# Peeling wire operations

Increment and transition are restrictions directly. To compare the
reads use the common dress in the read triangle.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat Log _root_.CategoryTheory CategoryTheory

variable {C : Context}

namespace WX.WireBox.Records

variable {W : WX C} {x : W.WireBox} {X : W.α → TreeWire C}
variable {k : W.Depth} {a : W.Cap}

/-- The globally read triangle in readDress. -/
lemma dress_triangle (h : x.Records X) (v : W.Plc) (l : W.Depth) (hk : k ≤ -v.get a)
    (i) (ha : (X i).High (a i)) :
    let D := (X i).readDress C (v i) (k i) (l i) (a i)
    ((X i).dressE (a i)).cell.Refines D.cell ∧
    (X i).wide.read (v i) (l i) ha (hk i) ≫
      ((X i).dressB (v i) (k i) (l i)).res D = ((X i).dressE (a i)).res D := by
  have e := (h.readDress h.valid (fun i => (h.wires i).data) v k l a).sees i
  refine ⟨(h.seesE a i ha).refines e (x.refines_readE ..),?_⟩
  rw [← h.send_read v l hk i ha]
  exact ((congrArg (_ ≫ ·) ((h.seesB ..).send_res e (x.refines_readB ..))).symm.trans
    (((h.seesE a i ha).send_comp ..).symm.trans
      ((congrArg ((h.seesE a i ha).send e) (h.valid.read_sup ..)).trans
        ((h.seesE a i ha).send_res e (x.refines_readE ..)))))

end WX.WireBox.Records

namespace TreeWire.Valid
variable {X : TreeWire C} {a b : Wide.Pole (Place ℚ)} {k l k' l' : ℝ}
variable (h : X.Valid)
include h

lemma dress_inc (ha : X.High a) (ab : a ≤ b) :
    (X.dressE a).cell.Refines (X.dressE b).cell := by
  obtain ⟨W,i,c⟩ := h.block.exists_cover
  obtain ⟨x,t⟩ := h.exists_records c
  exact (t.seesE (.const _ a) i ha).refines
    (t.seesE (.const _ b) i (ha.trans (Wide.deg_mono ab))) (x.refinesE (fun _ => ab))

lemma dress_tr (v) (hk : k' ≤ k) (hl : l' ≤ l) :
    (X.dressB v k l).cell.Refines (X.dressB v k' l').cell := by
  obtain ⟨W,i,c⟩ := h.block.exists_cover
  obtain ⟨x,t⟩ := h.exists_records c
  exact (t.seesB (.const _ v) (.const _ k) (.const _ l) i).refines
    (t.seesB (.const _ v) (.const _ k') (.const _ l') i)
    (x.refinesB _ (fun _ => hk) (fun _ => hl))

public lemma dress_triangle (v) (l : ℝ) (ha : X.High a) (hk : k ≤ -a v) :
    let D := X.readDress C v k l a
    (X.dressE a).cell.Refines D.cell ∧ (X.dressB v k l).cell.Refines D.cell ∧
    X.wide.read v l ha hk ≫ (X.dressB v k l).res D = (X.dressE a).res D ∧
    IsIso ((X.dressB v k l).res D) := by
  obtain ⟨W,i,c⟩ := h.block.exists_cover
  obtain ⟨x,t⟩ := h.exists_records c
  have e := t.dress_triangle (a := .const _ a) (k := .const _ k)
    (.const _ v) (.const _ l) (fun _ => hk) i ha
  have r := h.data.res_readDress v k l a hk (h.validB ..) le_rfl rfl
  exact ⟨e.1,r.1,e.2,r.2.isIso⟩

end TreeWire.Valid

namespace Ribbon.More

variable {X Y : Ribbon} {D : C.R.Rect} (h : More C X D Y)
include h

lemma PeelRead (v k l a) :
    Dress.Peel ((X.wire C).readDress C v k l a) (C.plain D)
      ((Y.wire C).readDress C v k l a) := by
  refine ⟨h.src.wire.data.readDress ..,h.plain.valid,h.tgt.wire.data.readDress ..,
    h.disjoint,rfl,?_⟩
  change (Y.wireData C).readCell v k l a =
    ((X.wireData C).readCell v k l a).attach C.R.ref (C.plainCell D)
  unfold TreeWireData.readCell
  rw [h.cellE]

  simp [TreeWireData.mark,h.root,TCell.cut,TCell.attach]

public theorem laws_impl : h.Laws where
  inc {a b} ha ab := by
    unfold wide
    rw [(X.wire C).inc_eq ha ab,(Y.wire C).inc_eq (h.high ha) ab]
    exact ((h.PeelE ha).res_left (h.PeelE (ha.mono ab)) (h.src.wire.dress_inc ha ab)).symm
  tr v {_ _ _ _} hk hl := by
    unfold wide
    rw [(X.wire C).tr_eq v hk hl,(Y.wire C).tr_eq v hk hl]
    exact ((h.PeelB ..).res_left (h.PeelB ..) (h.src.wire.dress_tr v hk hl)).symm
  read v {k} l {a} ha hk := by
    obtain ⟨r,s,x,-⟩ := h.src.wire.dress_triangle v l ha hk
    obtain ⟨-,-,y,i⟩ := h.tgt.wire.dress_triangle v l (h.high ha) hk
    unfold wide
    rw [← cancel_mono (((Y.wire C).dressB v k l).res ((Y.wire C).readDress C v k l a)),y,
      (h.PeelB ..).res_left (h.PeelRead ..) s]
    erw [(h.tightB ..).map_comp _ _ h.cross (h.src.over_B v k l)
      (h.src.wire.over.read v l ha hk) h.plain.valid.over.id,
      x,Category.id_comp]
    exact ((h.PeelE ha).res_left (h.PeelRead ..) r).symm

end Ribbon.More
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
