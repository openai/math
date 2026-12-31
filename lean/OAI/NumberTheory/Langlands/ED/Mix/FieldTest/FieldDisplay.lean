module

public import OAI.NumberTheory.Langlands.ED.Mix.Displays
public import OAI.NumberTheory.Langlands.ED.Mix.ForecastEngine
public import OAI.NumberTheory.Langlands.ED.Mix.Bobbin
import OAI.NumberTheory.Langlands.AFExact
import OAI.CategoryTheory.Langlands.BiexactTensor

/-! # Displaying a field in normalized coordinates -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix.FieldTest

open CategoryTheory.Langlands

open ArithmeticIntersections Arith Bobbin
open scoped Ac

section

variable {C : Ac} [Tensor C] [Abel C] [TensorExact C] {X X' P Y : C}

private theorem push_ahead (f : Mor X X') (Y : C) (a : Sb (X ⊗ₒ P)) :
    ((f ▷ₐ P) ▷ₐ Y).push (ahead a Y) = ahead ((f ▷ₐ P).push a) Y :=
  ((tRight_exact _).sub_push _ _).symm

private theorem push_fringe (f : Mor X X') (P Y : C) (x : Sb X) :
    ((f ▷ₐ P) ▷ₐ Y).push (fringe x P Y) = fringe (f.push x) P Y := by
  rw [fringe, push_ahead, fringe, (tRight_exact _).sub_push]
  rfl

private theorem push_cross (i : IsoA X X') (x : Sb X) (a : Sb (X ⊗ₒ P)) (b : Sb (P ⊗ₒ Y)) :
    ((i.hom ▷ₐ P) ▷ₐ Y).push (crosscut x a b) =
      crosscut (i.hom.push x) ((i.hom ▷ₐ P).push a) b := by
  have e : ((i.hom ▷ₐ P) ▷ₐ Y).Monic :=
    ((i.tensor (.refl _)).tensor (.refl _)).hom_monic
  rw [crosscut, e.push_inf, Mor.push_sup, push_behind _ i.hom_epic, push_ahead,
    push_fringe, crosscut]

end

variable {R S : Arith} {W : Ac.{0}} [Tensor W]
  {F : TFun W R.B} {H : TFun W S.B} {m : AddMap R S}
  (t : FieldTest F H)

def carrier (X : S.Bundle) := (X.tensor (H.bundle t.P)).tensor t.Y

def Shows (M : m.Mover F H) (X : S.Bundle) (x : X.Cut) (a : (X.tensor (H.bundle t.P)).Cut) :=
  Displays (t.top M) (t.low M) (t.carrier X) (fringe x _ _) (crosscut x a t.b)

variable {M : m.Mover F H} {B : Bobbin H}

private theorem shows_iso (X : S.Bundle) (i : IsoA (m.bundle (F.bundle t.C)).obj X.obj) :
    let g := ((m.bundle (F.bundle t.C)).mapIso X i)
    t.Shows M X (g.hom.push (m.g.sub t.x)) ((g.hom ▷ₐ _).push (carry M _ _ t.a)) := by
  intro g
  let P := H.bundle t.P
  let j : IsoA (t.top M).V.obj (t.carrier X).obj := (i.tensor (.refl _)).tensor (.refl _)
  have e : ((t.top M).V.mapIso (t.carrier X) j).hom =
      (g.hom ▷ₐ P.gen) ▷ₐ t.Y.gen :=
    (WindowSpan.fiber_right _ _ _ _).trans (congrArg (· ▷ₐ t.Y.gen)
      (WindowSpan.fiber_right _ _ _ _))
  unfold Shows
  rw [← push_cross, ← push_fringe, ← e]
  exact Displays.refl.transport j

def packed : (F.bundle (t.C ⊗ₒ t.P)).Cut :=
  ((wire F).tooth t.C t.P).hom.pull t.a

theorem shows (p : (wire F).Link B M) :
    t.Shows M (B.obj t.C) (p.cut t.x)
      ((B.tooth t.C t.P).hom.push (p.cut t.packed)) := by
  erw [← p.tooth_cut, packed, ((wire F).tooth t.C t.P).hom_epic.push_pull]
  exact t.shows_iso _ (p.app t.C)

end OAI.NumberTheory.Langlands.ED.Mix.FieldTest
