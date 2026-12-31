module

public import OAI.NumberTheory.Langlands.Performance
public import OAI.NumberTheory.Langlands.DG.Exact
public import OAI.NumberTheory.Langlands.Calibration.Defs

/-!
# Calibration of enhanced actions: triangles
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.DG
open _root_.CategoryTheory Calibration
open scoped Ac
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

/-- Suspension on the homotopy category. -/
def triShift (D : DGCat.{0}) [Stable D] : TriShift D.triCat where
  shift := acFunctor D.S
  equiv := inferInstanceAs ((D.shiftF 1).h.IsEquivalence)
  susp := D.susp_S
  full := fun {X Y Z} => @DGCat.FullTri D _ X Y Z
  tri := fun t => t.tri
  rot := fun t => t.rotate
  extend := fun {X Y Z} f g => @DGCat.Tri.full D _ X Y Z f g
  complete := fun a b t t' => t.complete t' a b

namespace Play
variable {D : DGCat.{0}} [Stable D] {A : Ac.{0}} [Tensor A] (S : Play D A)

lemma shift_comm {X Y : D.Obj} {a b} (f : X ⟶ Y) (u : Mor a b) :
    S.actMap (D.S.map f) u ≫ (S.obj b).shiftMap 1 Y =
      (S.obj a).shiftMap 1 X ≫ D.S.map (S.actMap f u) := by
  change S.actMap ((D.shiftF 1).h.map f) u ≫ _ = _
  rw [actMap, Category.assoc,
    show atV (S.map u) ((D.shiftF 1).h.obj Y) ≫ _ = _ from DGCat.Obj.shift_trans (S.map u) 1 Y,
    DGCat.Obj.shift_nat_assoc,
    actMap, Functor.map_comp]

def shiftMove : S.action.Move S.action (acFunctor D.S) where
  app X a := acIso (((S.obj a).shiftIso 1).app X)
  natural := fun {X Y a b} => @shift_comm D _ A _ S X Y a b


lemma actMap_full {X Y Z : D.Obj} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ D.S.obj X}
    (a : A) (t : D.FullTri f g h) :
    D.FullTri (S.actMap f (aid a)) (S.actMap g (aid a))
      (S.actMap h (aid a) ≫ (S.obj a).shiftMap 1 X) := by
  rw [actMap_aid, actMap_aid, actMap_aid]
  exact (S.obj a).fullTri t

def actionShift : ActionShift S.action where
  toTriShift := triShift D
  move := S.shiftMove
  map_full := fun {X Y Z} => @actMap_full D _ A _ S X Y Z

end Play

namespace OverAF
variable {D : DGCat.{0}} [Stable D] {f g : AF D.triCat.ac D.triCat.ac}

def shift (p : OverAF f) (X : D.triCat.ac) :
    IsoA (f ((triShift D).shift X)) ((triShift D).shift (f X)) :=
  acIso ((p.enh.shiftIso 1).app X)

def shiftLink (p : OverAF f) : (triShift D).shift.Link (triShift D).shift f f := by
  refine ⟨p.shift, ?_⟩
  intro X Y a
  rw [AF.seq_map,AF.seq_map, ← p.map_eq, ← p.map_eq]
  exact (p.enh.shiftIso 1).hom.naturality (X := X) (Y := Y) a

lemma promoted.shift {p : OverAF f} {q : OverAF g} {t : AT f g} (h : p.promoted q t) :
    p.shiftLink.Rel q.shiftLink t t := by
  obtain ⟨a,rfl⟩ := h
  intro X
  exact DGCat.Obj.shift_trans a 1 X

end OverAF

namespace Performance
variable {D : DGCat.{0}} [Stable D] {A : Ac.{0}} [Tensor A] (s : Performance D A)

def seqShift : s.data.Shuttle s.data (triShift D).shift where
  square a := (s.perform.obj a).shiftLink
  map f := (s.perform.arrow f).shift

def actionShift : ActionShift s.action where
  toTriShift := triShift D
  move := s.seqShift.cross s.sound s.sound
  map_full := by
    intro X Y Z f g h a t
    change (triShift D).full (s.action.map f (aid a)) (s.action.map g (aid a)) (s.action.map h (aid a) ≫ₐ _)
    rw [s.actor_map,s.actor_map,s.actor_map]
    exact (s.actor a).fullTri t

end Performance
end OAI.NumberTheory.Langlands.DG
