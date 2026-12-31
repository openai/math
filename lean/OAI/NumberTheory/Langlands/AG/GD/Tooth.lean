module

public import OAI.NumberTheory.Langlands.AG.GD.Action.Swing
public import OAI.NumberTheory.Langlands.AG.Stroke.StrokeProd

/-! Dividing a groupoid orientation by a fiber orientation of an action. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.GD
open Space
open scoped Stroke

variable {k : Type} [CommRing k] {L M : Space k} {G : GD L}

def ends (G : GD L) : G.arr ⟶ L ×ₛ L := prod.lift G.src G.tgt

namespace Action


variable [BM (Space k)] [Biv (Space k)]
    (w : Stroke L M) (P : G.Action w.f)
    (z : Stroke (L ×ₛ L) G.arr) (e : z.f = G.ends)

include e

lemma west_pb :
    IsPullback P.map.arr (P.gd.ends ≫ (w.west _).f) z.f (w.east _).f := by
  rw [e]
  refine .of_bot ?_
    (prod.hom_ext (Space.hom_ext fun _ x => P.map.src x)
      (Space.hom_ext fun _ x => P.map.tgt x)) (w.east_copy _).pb.flip
  exact P.targetSquare.flip

private lemma east_pb :
    IsPullback P.map.arr (P.gd.ends ≫ (w.east _).f) z.f (w.west _).f := by
  rw [e]
  refine .of_bot ?_
    (prod.hom_ext (Space.hom_ext fun _ x => P.map.src x)
      (Space.hom_ext fun _ x => P.map.tgt x)) (w.west_copy _).pb.flip
  exact (pb.isPullback ..)

variable [BMLaws (Space k)]

def tooth : Stroke (M ×ₛ M) P.gd.arr :=
  (w.west _).quotient (g := P.gd.ends) (z.base (west_pb w P z e)) rfl

variable {w z}

lemma bite (h : w.Strong) :
    z.Copy (w.east _).f P.map.arr (w.west _ ⨟ tooth w P z e) := by
  erw [tooth,(h.west _).quot]
  exact z.copy _


lemma comb (h : w.Strong) (a : BAcyclic G.src) :
    z.Copy (w.west _).f P.map.arr (w.east _ ⨟ tooth w P z e) := by
  suffices w.east _ ⨟ tooth w P z e = z.base (east_pb w P z e) by
    rw [this]
    exact z.copy _
  let x : Stroke _ P.gd.arr := w.base (pb.isPullback G.src w.f).flip
  have s : w.Copy G.src P.gd.src x := w.copy _
  have t : w.Copy G.tgt P.gd.tgt x := ⟨P.targetSquare, P.baseTarget w.rep a _⟩
  have ca : (w.east L).Copy z.f (w.west _ ⨟ tooth w P z e).f x := by
    rw [e]
    refine (t.east G.src).change rfl ?_
    exact prod.hom_ext (Space.hom_ext fun _ y => P.map.src y) rfl
  have cb : (w.west L).Copy z.f (z.base (east_pb w P z e)).f x := by
    refine (s.west G.tgt).change e.symm ?_
    exact prod.hom_ext rfl (Space.hom_ext fun _ y => P.map.tgt y)
  refine (h.west L).cancel rfl ?_
  rw [← Stroke.assoc,Stroke.swap,Stroke.assoc,(P.bite e h).swap ca]
  exact cb.swap (z.copy (east_pb w P z e))

end Action
end OAI.NumberTheory.Langlands.AG.GD
