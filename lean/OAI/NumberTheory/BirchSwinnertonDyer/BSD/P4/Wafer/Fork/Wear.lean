module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Boot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Fork
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Fork.Draw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Cross
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Segment.Exact

/-!
The damping criterion applies in the section category.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Fork

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

open WX

variable {C : Context} {W : WX C}

section
variable {a b x y : W.WireBox} {X Y : W.α → TreeWire C}
    (hx : x.Records X) (hy : y.Records Y) (v : W.Plc) (k l : W.Depth)

private abbrev toe (ax : a.Refines x) :
    (a.boxB v k l).sec ⟶ (reps W.vp).obj (hx.B v k l) :=
  (ax.boxB v k l).hom ≫ (hx.capturesB v k l).rep.iso.hom

private lemma ses (s : a.Segment x y) (valid : a.Valid) :
    IsSES (toe hx v k l s.fst) ((reps W.vp).map (hx.resB hy s.snd v k l)) :=
  ((s.boxB ..).ses (valid.band ..) (hx.valid.blankB ..) (hy.valid.blankB ..)).of_iso
    (.refl _) (hx.capturesB ..).rep.iso (hy.capturesB ..).rep.iso
      (Category.id_comp _) (hx.lifts_app hy s.snd _ _ _).rel.hom.symm

private lemma toe_res (ax : a.Refines x) (by' : b.Refines y) (ab : a.Refines b) (xy : x.Refines y) :
    toe hx v k l ax ≫ (reps W.vp).map (hx.resB hy xy v k l) =
      (ab.boxB v k l).hom ≫ toe hy v k l by' := by
  unfold toe
  erw [Category.assoc, ← (hx.lifts_app hy xy v k l).rel.hom,
    Box.Refines.hom_comp_assoc, Box.Refines.hom_comp_assoc]

private lemma toe_tr (ax : a.Refines x) {k l k' l' : W.Depth} (hk : k' ≤ k) (hl : l' ≤ l) :
    toe hx v k l ax ≫ (reps W.vp).map (hx.tr v hk hl) =
      (a.refinesB v hk hl).hom ≫ toe hx v k' l' ax := by
  unfold toe
  erw [Category.assoc, ← (hx.lifts_tr v hk hl).rel.hom,
    Box.Refines.hom_comp_assoc, Box.Refines.hom_comp_assoc]

end

variable [Nonempty W.α] (F : Fork W) (v : W.Plc)

private def wear (d : F.Drawing) (k l : W.Depth) :
    Shoe ((reps W.vp).mapSquare.obj (F.square v k l)) where
  X := (d.A.boxB v k l).sec
  Y := (d.B.boxB v k l).sec
  i := toe F.x.records _ _ _ d.segX.fst
  j := toe F.l.records _ _ _ d.segL.fst
  top := ses _ F.t.records _ _ _ d.segX d.va
  bot := ses _ F.m.records _ _ _ d.segL d.vb
  d := (d.link.boxB ..).hom
  comm := toe_res _ _ v k l d.segX.fst d.segL.fst d.link F.xl

lemma wears {k l k' l' : W.Depth} (hk : k' ≤ k) (hl : l' ≤ l)
    (pay : v.get F.g ≤ k-k') (eq : l-k = l'-k') :
    Boots ((reps W.vp).mapSquare.map (F.retain v hk hl)) := by
  obtain ⟨d⟩ := F.draw
  exact ⟨wear F v d k l, wear F v d k' l',
    (d.A.refinesB v hk hl).hom, (d.B.refinesB v hk hl).hom,
    toe_tr F.x.records v d.segX.fst hk hl,
    toe_tr F.l.records v d.segL.fst hk hl,
    d.saddle.cross d.link d.va v hk hl pay eq⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Fork
