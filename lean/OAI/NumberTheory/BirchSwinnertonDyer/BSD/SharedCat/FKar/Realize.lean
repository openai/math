module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Kar
import Mathlib.CategoryTheory.Idempotents.FunctorExtension

/-!
# Additive realization on the fast Karoubi envelope
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FKar

open CategoryTheory Idempotents

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [FDel C]

section
variable [Preadditive D]

lemma additive (V : FKar C ⥤ D) [(of C ⋙ V).Additive] : V.Additive where
  map_add {P Q} f g := by
    conv_lhs => rw [← via_f (f+g), add_f]
    conv_rhs => rw [← via_f f, ← via_f g]
    have : V.map ((of C).map (f.f + g.f)) = V.map ((of C).map f.f) + V.map ((of C).map g.f) :=
      (of C ⋙ V).map_add ..
    simp only [Functor.map_comp, this, Preadditive.add_comp, Preadditive.comp_add]

end


variable [IsIdempotentComplete D] (U : C ⥤ D)

/-- Extend through the fast Karoubi envelope. -/
def extend : FKar C ⥤ D :=
  forget C ⋙ ((Functor.whiskeringLeft _ _ _).obj (toKaroubi C)).objPreimage U

def extendIso : of C ⋙ extend U ≅ U :=
  ((Functor.whiskeringLeft _ _ _).obj (toKaroubi C)).objObjPreimageIso U

variable [Preadditive D]

instance [U.Additive] : (extend U).Additive :=
  have := Functor.additive_of_iso (extendIso U).symm
  additive _

lemma exists_extend [U.Additive] :
    ∃ V : FKar C ⥤ D, V.Additive ∧ Nonempty (of C ⋙ V ≅ U) :=
  ⟨extend U, inferInstance, ⟨extendIso U⟩⟩

omit [Preadditive D] in
/-- Invertibility of the complement can be checked before splitting. -/
lemma extend_compl {P : FKar C} (f : P ⟶ P) (h : IsIso (U.map (𝟙 _ - f.f))) :
    IsIso ((extend U).map (𝟙 _ - f)) := by
  let g := (of C).map (𝟙 _ - f.f)
  let V := extend U
  have : IsIso ((of C ⋙ extend U).map (𝟙 _ - f.f)) := by
    rw [← Category.comp_id ((of C ⋙ extend U).map _),
      ← (extendIso U).hom_inv_id_app P.X, NatTrans.naturality_assoc]
    infer_instance
  have : IsIso (V.map g) := this
  have i : V.map (𝟙 _ - f) ≫ V.map P.ι = V.map P.ι ≫ V.map g := by
    rw [← V.map_comp, ← V.map_comp]
    congr 1
    ext
    simp [g, Preadditive.sub_comp, Preadditive.comp_sub]
  have p : V.map P.π ≫ V.map (𝟙 _ - f) = V.map g ≫ V.map P.π := by
    rw [← V.map_comp, ← V.map_comp]
    congr 1
    ext
    simp [g, Preadditive.sub_comp, Preadditive.comp_sub]
  have t : V.map P.ι ≫ V.map P.π = 𝟙 _ := by rw [← V.map_comp, ι_π, V.map_id]
  change IsIso (V.map _)
  refine ⟨V.map P.ι ≫ inv (V.map g) ≫ V.map P.π, ?_, ?_⟩
  · rw [← Category.assoc, i, Category.assoc, IsIso.hom_inv_id_assoc, t]
  · rw [Category.assoc, Category.assoc, p, IsIso.inv_hom_id_assoc, t]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FKar
