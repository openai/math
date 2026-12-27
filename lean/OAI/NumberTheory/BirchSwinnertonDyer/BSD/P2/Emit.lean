module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.DayBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End

/-! Read an operator in a projective representation. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P2
open SharedCat

universe h
variable {P Q R : Type*}
  [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
  {X : Obj P} {Y : Obj Q} {Z : Obj R}
  {x : P} {y : Q} {z : R}
  (i : X ≅ (reps P).obj x)
  (j : Y ≅ (reps Q).obj y)
  (k : Z ≅ (reps R).obj z)

def emit : End X →+* End x where
  toFun a := (reps P).preimage (i.inv ≫ a.coeHom ≫ i.hom)
  map_zero' := by
    change (reps P).preimage _ = (0 : x ⟶ x)
    apply (reps P).map_injective
    simp
  map_one' := by
    apply (reps P).map_injective
    simp [-End.one_def]
    exact ((reps P).map_id _).symm
  map_add' a b := by
    change (reps P).preimage _ = (_ + _ : x ⟶ x)
    apply (reps P).map_injective
    simp
  map_mul' a b := by
    apply (reps P).map_injective
    simp
    exact Category.assoc _ _ _

@[reassoc]
theorem emit_rule (a : End X) :
    a.coeHom ≫ i.hom = i.hom ≫ (reps P).map (emit i a).coeHom := by
  change _ = _ ≫ (reps P).map ((reps P).preimage _)
  rw [Functor.map_preimage,Iso.hom_inv_id_assoc]

theorem emit_change (F : P ⥤ Q) [F.Additive]
    (s : (Obj.change F).obj X ⟶ Y) (t : F.obj x ⟶ y)
    (h : s ≫ j.hom = (Obj.change F).map i.hom ≫ (reps Q).map t)
    (a : End X) (b : End Y)
    (hab : (Obj.change F).map a.coeHom ≫ s = s ≫ b.coeHom) :
    F.map (emit i a).coeHom ≫ t = t ≫ (emit j b).coeHom := by
  apply (reps Q).map_injective
  rw [(reps Q).map_comp,(reps Q).map_comp]
  change (Obj.change F).map ((reps P).map (emit i a).coeHom) ≫ _ = _
  rw [← cancel_epi ((Obj.change F).map i.hom), ← Functor.map_comp_assoc, ← emit_rule,
    Functor.map_comp,Category.assoc, ← h, ← Category.assoc, hab, Category.assoc, emit_rule,
    ← Category.assoc,h,Category.assoc]

theorem emit_day (μ : BiAdd P Q R)
    (s : μ.day.obj X Y ⟶ Z) (t : μ.obj x y ⟶ z)
    (h : s ≫ k.hom = μ.day.map i.hom j.hom ≫ (reps R).map t)
    (a : End X) (b : End Y) (c : End Z)
    (hab : μ.day.map a.coeHom b.coeHom ≫ s = s ≫ c.coeHom) :
    μ.map (emit i a).coeHom (emit j b).coeHom ≫ t = t ≫ (emit k c).coeHom := by
  have eq (f : x ⟶ x) (g : y ⟶ y) :
      μ.day.map ((reps P).map f) ((reps Q).map g) = (reps R).map (μ.map f g) := by
    have e := μ.dayReps.naturality f g
    exact (Category.comp_id _).symm.trans (e.trans (Category.id_comp _))
  apply (reps R).map_injective
  rw [(reps R).map_comp,(reps R).map_comp, ← eq]
  have : IsIso (μ.day.map i.hom j.hom) :=
    ⟨μ.day.map i.inv j.inv, by rw [← BiAdd.map_comp,Iso.hom_inv_id,Iso.hom_inv_id,BiAdd.map_id],
      by rw [← BiAdd.map_comp,Iso.inv_hom_id,Iso.inv_hom_id,BiAdd.map_id]⟩
  erw [← cancel_epi (μ.day.map i.hom j.hom), ← Category.assoc, ← BiAdd.map_comp, ← emit_rule, ← emit_rule,
    BiAdd.map_comp, Category.assoc, ← h, ← Category.assoc, hab, Category.assoc, emit_rule,
    ← Category.assoc,h,Category.assoc]

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
