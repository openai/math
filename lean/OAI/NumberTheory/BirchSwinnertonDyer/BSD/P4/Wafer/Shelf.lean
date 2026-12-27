module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Joint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Ware
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Blinds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Record
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Lifted
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Polish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Restrict.Concord

/-!
Placing ribbons in joint slot context.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

open _root_.CategoryTheory CategoryTheory Limits SharedCat

open Log BSD.Bound WX

variable {C : Context} {s : Set ℝ} (B : C.Block s)

abbrev shelf := (basis B).pull (fun _ => ()) price

lemma shelve (X : Ware C) (h : X.val.axes C ⊆ s) :
    ∃ p : (shelf B).Pose, p.Lays (W := shelf B) (fun _ => X.val) := by
  obtain ⟨p,hp⟩ := ((covers_basis B).mono h).lays X.valid
  exact ⟨p,hp.pull _ _ ⟨⟨.const ..,.const _ (scale 0 / scale 0),
      .const _ (scale 0 / scale 0)⟩,.const _ ((basis B).b.u ())⟩⟩

abbrev arch := Places.const price.u hereInf

structure Slot extends Span where
  cheap : Lin price.u fun i => (lo i : ℝ)
  cheap' : Lin price.u fun i => (hi i : ℝ)

abbrev Slot.k (S : Slot) : P2.Ctrl price.u ℝ := ⟨fun i => S.lo i,S.cheap.expLin⟩

abbrev Slot.l (S : Slot) : P2.Ctrl price.u ℝ := ⟨fun i => S.hi i,S.cheap'.expLin⟩

abbrev bead : Slot := ⟨atom,price.v_lin, by
  simp only [Int.cast_add]
  exact price.v_lin.add (.const ..)⟩

abbrev belt (n : ℕ) (b : Bool) : Slot where
  toSpan := span n b
  cheap := by
    cases b
    · simp only [span, Int.cast_sub]
      exact price.v_lin.sub (.const ..)
    · exact price.v_lin
  cheap' := by
    cases b
    · exact bead.cheap'
    · simp only [span, Int.cast_add]
      exact (price.v_lin.add (.const ..)).add (.const ..)


abbrev bundle : (shelf B).vp ⥤ Joint C.R.W.plotA := VP.enlarge (fun _ => le_top)

variable {B} {X Y : Ware C} {p q : (shelf B).Pose}
    (x : p.Lays (fun _ => X.val)) (y : q.Lays (fun _ => Y.val))

lemma strict (S : Slot) :
    ((bundle B).obj (x.records.B arch S.k S.l)).IsConcrete :=
  x.strictB ..

def see (S : Slot) :
    trade.obj ((warehouse C).space S.toSpan X) ≅
    (bundle B).obj (x.records.B arch S.k S.l) :=
  Joint.swap (Dia.strict _) (strict x S) rfl

lemma see_read (S : Slot) (f : X ⟶ Y) (r : x.wireBox.Refines y.wireBox) :
    trade.map ((warehouse C).read S.toSpan f) ≫ (see y S).hom =
    (see x S).hom ≫ (bundle B).map (x.records.resB y.records r arch S.k S.l) := by
  apply VP.Hom.ext
  intro i
  refine (Category.comp_id _).trans
    (((Ware.short f).res_app X.valid Y.valid _ _ _).trans ?_)
  exact (X.valid.wire.res_app Y.valid.wire
    ((Ware.short f).refines X.valid Y.valid) _ _ _).symm.trans (Category.id_comp _).symm

lemma see_diag (f : X ⟶ Y) (r : x.wireBox.Refines y.wireBox) :
    trade.map (diag.map ((casesTri C).map f)) ≫ (see y bead).hom =
    (see x bead).hom ≫ (bundle B).map (x.records.resB y.records r arch bead.k bead.l) := by
  erw [(warehouse C).diagonal]
  exact see_read x y bead f r

variable (n : ℕ) (b : Bool)

lemma lower : (belt n false).k ≤ (belt n true).k := low n
lemma upper : (belt n false).l ≤ (belt n true).l := high n

def wrap :
    trade.obj ((win n b).obj ((casesTri C).obj X)) ≅
    (bundle B).obj (x.records.B arch (belt n b).k (belt n b).l) :=
  trade.mapIso ((warehouse C).blinds n b X) ≪≫ see x (belt n b)

lemma wrap_read (f : X ⟶ Y) (r : x.wireBox.Refines y.wireBox) :
    trade.map ((win n b).map ((casesTri C).map f)) ≫ (wrap y n b).hom =
    (wrap x n b).hom ≫
      (bundle B).map (x.records.resB y.records r arch (belt n b).k (belt n b).l) := by
  simp only [wrap,Iso.trans_hom,Functor.mapIso_hom]
  erw [← Category.assoc, ← trade.map_comp, (warehouse C).blinds_hom, trade.map_comp,
    Category.assoc, Category.assoc, see_read x y (belt n b) f r]

lemma wrap_pass :
    trade.map ((retain n).app ((casesTri C).obj X)) ≫ (wrap x n false).hom =
    (wrap x n true).hom ≫ (bundle B).map (x.records.tr arch (lower n) (upper n)) := by
  have mid :
      trade.map ((warehouse C).shutter n X) ≫ (see x (belt n false)).hom =
      (see x (belt n true)).hom ≫ (bundle B).map (x.records.tr arch (lower n) (upper n)) :=
    VP.Hom.ext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm
  simp only [wrap,Iso.trans_hom,Functor.mapIso_hom]
  erw [← Category.assoc, ← trade.map_comp, (warehouse C).through, trade.map_comp,
    Category.assoc, Category.assoc, mid]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer
