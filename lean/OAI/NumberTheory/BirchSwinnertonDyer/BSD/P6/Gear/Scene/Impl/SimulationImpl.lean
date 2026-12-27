module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Scene
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Gluing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Realize

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.P3.Stars BSD.SharedCat

namespace BSD.P6.Gear.Scene

variable {I G : Type} [Group G]
  {p q : Aster I G → Prop} {d d' : Base I G}
  {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D]
  [FDel C]
  {X : Subtype p ⥤ C} (s : Scene d X)
  {Y : Subtype q ⥤ D} {h : p ≤ q} {F : C ⥤ D}

namespace Impl

lemma factors (v : Move h F X Y) (le : d.Valid ≤ q) (hy : Subdivision Y)
    (U : FKar C ⥤ D) [U.Additive] (η : FKar.of C ⋙ U ≅ F) :
    s.Factors v le := by
  let R := restrict (C:=D) s.dom.valid
  let Z := s.wide ⋙ U
  let Y' := (restrict le).obj Y
  have hz : Placid Z := s.placid.map U
  have hup := (hy.restrict le).morphismUP s.dom (.long d) s.dom.valid
  have zup := hz.toSubdivision.morphismUP s.dom (.long d) s.dom.valid

  let a := Functor.isoWhiskerRight s.step.iso U
  let b := Functor.isoWhiskerLeft X η
  let e : R.obj Z ≅ R.obj Y' := a.symm ≪≫ b ≪≫ v.iso
  let w := hup.liftIso zup e
  refine ⟨U, inferInstance, ⟨w⟩, η.hom, fun i => ?_⟩
  have he : R.map w.hom = e.hom := hup.map_lift e.hom
  have he' : a.hom ≫ R.map w.hom = b.hom ≫ v.iso.hom := by
    erw [he]
    exact a.hom_inv_id_assoc _
  exact congrArg (fun t => t.app i) he'.symm

end Impl
end BSD.P6.Gear.Scene

end OAI.NumberTheory.BirchSwinnertonDyer
