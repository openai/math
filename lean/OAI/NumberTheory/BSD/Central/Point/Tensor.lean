module

public import OAI.NumberTheory.BSD.Central.Point.Basic
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Tensors of morphisms and cylinders at a point
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Point

open ShaFiniteness Stage Obj Function

variable {A : AC} [A.Tensor]
variable (P : A.Point)
variable {B B' B'' C C' C'' : A.Bundle}

section

variable (f : P.obj B ⟶ₒ P.obj B') (g : P.obj C ⟶ₒ P.obj C')

def tensHom : P.obj (B ⊗ᵦ C) ⟶ₒ P.obj (B' ⊗ᵦ C') :=
  (P.tensIso B' C').symm.hom ∘ₒ f ⊗ₕ g ∘ₒ (P.tensIso B C).hom

theorem tensIso_tensHom :
    (P.tensIso B' C').hom ∘ₒ P.tensHom f g = f ⊗ₕ g ∘ₒ (P.tensIso B C).hom :=
  Hom.ext fun _ => Iso.apply_symm_apply ..

theorem genPoint_tensHom (f : B.fiber ⟶ₒ B'.fiber) (g : C.fiber ⟶ₒ C'.fiber) :
    A.genPoint.tensHom (B := B) (B' := B') (C := C) (C' := C') f g = f ⊗ₕ g :=
  A.genPoint.tensIso_tensHom (B := B) (B' := B') (C := C) (C' := C') f g

@[simp] theorem tensHom_id (B C : A.Bundle) :
    P.tensHom (P.obj B).id (P.obj C).id = (P.obj (B ⊗ᵦ C)).id := by
  ext
  simp [tensHom]

@[simp] theorem tensHom_comp_tensHom (f' : P.obj B' ⟶ₒ P.obj B'')
    (g' : P.obj C' ⟶ₒ P.obj C'') :
    P.tensHom f' g' ∘ₒ P.tensHom f g = P.tensHom (f' ∘ₒ f) (g' ∘ₒ g) := by
  ext
  simp [tensHom]

theorem tensHom_add_left (f' : P.obj B ⟶ₒ P.obj B') :
    P.tensHom (f + f') g = P.tensHom f g + P.tensHom f' g := by
  ext
  simp [tensHom, Hom.add_tens]

theorem tensHom_add_right (g' : P.obj C ⟶ₒ P.obj C') :
    P.tensHom f (g + g') = P.tensHom f g + P.tensHom f g' := by
  ext
  simp [tensHom, Hom.tens_add]

@[simp] theorem tensHom_zero_left :
    P.tensHom (0 : P.obj B ⟶ₒ P.obj B') g = 0 := by simp [tensHom]

@[simp] theorem tensHom_zero_right :
    P.tensHom f (0 : P.obj C ⟶ₒ P.obj C') = 0 := by simp [tensHom]

variable {f g}

theorem tensHom_surjective (hf : Surjective f) (hg : Surjective g) :
    Surjective (P.tensHom f g) :=
  (P.tensIso ..).symm.surjective.comp
    ((Hom.tens_surjective hf hg).comp (P.tensIso ..).surjective)

end

section

variable (f : P.obj B ≅ₒ P.obj B') (g : P.obj C ≅ₒ P.obj C')

def tensIsoMap : P.obj (B ⊗ᵦ C) ≅ₒ P.obj (B' ⊗ᵦ C') :=
  ((P.tensIso B C).trans (f.tens g)).trans (P.tensIso B' C').symm

@[simp] theorem tensIsoMap_hom : (P.tensIsoMap f g).hom = P.tensHom f.hom g.hom := rfl

@[simp] theorem tensIsoMap_refl (B C : A.Bundle) :
    P.tensIsoMap (.refl (P.obj B)) (.refl (P.obj C)) = .refl (P.obj (B ⊗ᵦ C)) :=
  Iso.ext_hom (P.tensHom_id B C)

@[simp] theorem tensIsoMap_trans_tensIsoMap
    (f' : P.obj B' ≅ₒ P.obj B'') (g' : P.obj C' ≅ₒ P.obj C'') :
    (P.tensIsoMap f g).trans (P.tensIsoMap f' g') =
      P.tensIsoMap (f.trans f') (g.trans g') :=
  Iso.ext_hom (P.tensHom_comp_tensHom ..)

@[simp] theorem symm_tensIsoMap :
    (P.tensIsoMap f g).symm = P.tensIsoMap f.symm g.symm := by
  simp [tensIsoMap, Iso.trans_assoc]

end

variable (B C)

/-- Cylinder from the left factor. -/
def cyl (U : (P.obj B).Cut) : (P.obj (B ⊗ᵦ C)).Cut :=
  (P.tensIso B C).hom.comap ((P.obj C).tensRight.cut U)

/-- Cylinder from the right factor. -/
def cyl' (V : (P.obj C).Cut) : (P.obj (B ⊗ᵦ C)).Cut :=
  (P.tensIso B C).hom.comap ((P.obj B).tensLeft.cut V)

theorem map_cyl (U : (P.obj B).Cut) :
    (P.tensIso B C).hom.map (P.cyl B C U) = (P.obj C).tensRight.cut U :=
  Hom.map_comap_of_surjective (P.tensIso B C).surjective _

theorem map_cyl' (V : (P.obj C).Cut) :
    (P.tensIso B C).hom.map (P.cyl' B C V) = (P.obj B).tensLeft.cut V :=
  Hom.map_comap_of_surjective (P.tensIso B C).surjective _

theorem spec_cyl (U : B.Cut) :
    P.spec (B ⊗ᵦ C) (C.fiber.tensRight.cut U) = P.cyl B C (P.spec B U) := by
  rw [cyl, ← P.map_spec_cyl,
    Hom.comap_map_of_injective (P.tensIso B C).injective]

end OAI.NumberTheory.BSD.AC.Point
