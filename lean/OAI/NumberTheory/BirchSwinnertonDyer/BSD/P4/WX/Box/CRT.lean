module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Sends
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.StripeSES

/-!
# CRT on sections

If q is invertible on the p-slot, then sections of (p+q)-slot project
isomorphically onto the direct sum.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat QSlot

section
variable {A B : Type*} [Category* A] [Preadditive A] [Category* B] [Preadditive B]
variable {X Y Z : A} [HasBinaryBiproduct Y Z]

lemma map_isIso_lift (F : A ⥤ B) [F.Additive] [HasBinaryBiproduct (F.obj Y) (F.obj Z)]
    {f : X ⟶ Y} {g : X ⟶ Z} (h : IsIso (biprod.lift f g)) :
    IsIso (biprod.lift (F.map f) (F.map g)) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  rw [← biprod.map_lift_mapBiprod]
  infer_instance

end

variable {C : Context} {W : WX C} {p q : Cut W.T}

lemma Refines.hom_shrink (a : W.Box) (h : (a.cut p).Refines (a.cut q)) (l : q ≤ p) :
    h.hom = (sections W.I _).map ((shrink a.slot l).app a.d) :=
  congrArg (sections W.I _).map (h.sends.step.hom_eq_shrink l)

open scoped Cut

lemma crt_exact (a : W.Box)
    (f : (a.cut (p+q)).Refines (a.cut p)) (g : (a.cut (p+q)).Refines (a.cut q))
    (i : IsIso (increase (a.cut p).slot q)) :
    IsIso (biprod.lift f.hom g.hom) := by
  rw [f.hom_shrink a (self_le_add_right ..), g.hom_shrink a le_add_self]
  exact map_isIso_lift (sections W.I _) (map_isIso_lift ((evaluation ..).obj a.d)
    (isIso_shrink a.slot i))

variable {x y z : W.Box}

/-- Pointwise slot CRT: no regularity needed once the separator is invertible. -/
lemma crt (a : W.Box)
    (hx : x.Same (a.cut (p+q))) (hy : y.Same (a.cut p)) (hz : z.Same (a.cut q))
    (f : x.Refines y) (g : x.Refines z)
    (i : IsIso (increase (a.cut p).slot q)) :
    IsIso (biprod.lift f.hom g.hom) := by
  let f' := hx.symm.refines.trans (f.trans hy.refines)
  let g' := hx.symm.refines.trans (g.trans hz.refines)
  have := crt_exact a f' g' i
  have := hx.refines.isIso hx.symm.refines
  have : IsIso (biprod.map hy.symm.refines.hom hz.symm.refines.hom) :=
    (biprod.mapIso hy.symm.iso hz.symm.iso).isIso_hom
  have t : hx.refines.hom ≫ biprod.lift f'.hom g'.hom ≫
      biprod.map hy.symm.refines.hom hz.symm.refines.hom = biprod.lift f.hom g.hom := by
    apply biprod.hom_ext
    · rw [Category.assoc, Category.assoc, biprod.map_fst, biprod.lift_fst_assoc,
        Refines.hom_comp, Refines.hom_comp, biprod.lift_fst]
    · rw [Category.assoc, Category.assoc, biprod.map_snd, biprod.lift_snd_assoc,
        Refines.hom_comp, Refines.hom_comp, biprod.lift_snd]
  rw [← t]
  infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box
