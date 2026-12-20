module

public import OAI.NumberTheory.BSD.Central.Point.Tensor
public import OAI.NumberTheory.BSD.C03.TensorMaps

/-!
# Tensor comparison isomorphism: naturality and coherence
-/

namespace OAI.NumberTheory.BSD.AC.Point

open ShaFiniteness Stage Obj Function

private theorem cube {C : Stage} {A B A' B' X Y X' Y' : C.Obj}
    {a : A ⟶ₒ B} {a' : A' ⟶ₒ B'} {b : X ⟶ₒ Y} {b' : X' ⟶ₒ Y'}
    {l : A ⟶ₒ X} {r : B ⟶ₒ Y} {l' : A' ⟶ₒ X'} {r' : B' ⟶ₒ Y'}
    {f : A ⟶ₒ A'} {g : B ⟶ₒ B'} {h : X ⟶ₒ X'} {k : Y ⟶ₒ Y'}
    (ha : Sq l r a b) (ha' : Sq l' r' a' b')
    (hl : Sq l l' f h) (hr : Sq r r' g k)
    (hb : Sq b b' h k) (hi : Injective r') :
    a' ∘ₒ f = g ∘ₒ a := by
  ext x
  apply hi
  rw [Hom.comp_apply, Hom.comp_apply, ha'.w_apply, hr.w_apply,
      ha.w_apply, hl.w_apply, hb.w_apply]

public section

variable {A : AC} [A.Tensor]
variable (P : A.Point)
variable {B B' C C' D D' : A.Bundle}

theorem map_tens (f : B ⟶ᵦ B') (g : C ⟶ᵦ C') :
    P.map (f ⊗ₕᵦ g) = P.tensHom (P.map f) (P.map g) :=
  (P.rel_map _).congr_eq
    ((P.rel_tensIso B' C').symm.hom.comp
      (((P.rel_map f).tens (P.rel_map g)).comp (P.rel_tensIso B C).hom))
    (by rw [Iso.symm_refl]; rfl)

theorem mapIso_tens (f : B ≅ᵦ B') (g : C ≅ᵦ C') :
    P.mapIso (f.tens g) = P.tensIsoMap (P.mapIso f) (P.mapIso g) :=
  Iso.ext_hom (P.map_tens f.hom g.hom)

theorem tensIso_nat (f : B ⟶ᵦ B') (g : C ⟶ᵦ C') :
    (P.tensIso B' C').hom ∘ₒ P.map (f ⊗ₕᵦ g) =
      P.map f ⊗ₕ P.map g ∘ₒ (P.tensIso B C).hom := by
  rw [map_tens, tensIso_tensHom]

variable (f : P.obj B ⟶ₒ P.obj B') (g : P.obj C ⟶ₒ P.obj C') (h : P.obj D ⟶ₒ P.obj D')

theorem tensHom_sq :
    Sq (P.tensIso B C).hom (P.tensIso B' C').hom (P.tensHom f g) (f ⊗ₕ g) :=
  ⟨P.tensIso_tensHom ..⟩

theorem tensIso_braid (B C : A.Bundle) :
    Sq (P.tensIso B C).hom (P.tensIso C B).hom
      (P.map (B.braid C).hom) (braid (P.obj B) (P.obj C)).hom :=
  ⟨((P.rel_tensIso C B).hom.comp (P.rel_map (B.braid C).hom)).congr_eq
    (((P.link B).rel_braid (P.link C)).hom.comp (P.rel_tensIso B C).hom) rfl⟩

theorem map_braid_nat :
    P.map (B'.braid C').hom ∘ₒ P.tensHom f g = P.tensHom g f ∘ₒ P.map (B.braid C).hom :=
  cube (P.tensIso_braid ..) (P.tensIso_braid ..)
    (P.tensHom_sq f g) (P.tensHom_sq g f)
    (braid_sq f g) (P.tensIso ..).injective

theorem tensIso_assoc (B C D : A.Bundle) :
    Sq ((P.tensIso B C).hom ⊗ₕ (P.obj D).id ∘ₒ (P.tensIso ..).hom)
      ((P.obj B).id ⊗ₕ (P.tensIso C D).hom ∘ₒ (P.tensIso ..).hom)
      (P.map (B.assoc C D).hom) (assoc (P.obj B) (P.obj C) (P.obj D)).hom :=
  ⟨((((P.link B).rel_id.tens (P.rel_tensIso C D).hom).comp (P.rel_tensIso ..).hom).comp
      (P.rel_map (B.assoc C D).hom)).congr_eq
    (((P.link B).rel_assoc (P.link C) (P.link D)).hom.comp
      (((P.rel_tensIso B C).hom.tens (P.link D).rel_id).comp (P.rel_tensIso ..).hom))
    (by simp only [Iso.refl_hom, id_tens_id]; rfl)⟩

theorem map_assoc_nat :
    P.map (B'.assoc C' D').hom ∘ₒ P.tensHom (P.tensHom f g) h =
      P.tensHom f (P.tensHom g h) ∘ₒ P.map (B.assoc C D).hom :=
  cube (P.tensIso_assoc ..) (P.tensIso_assoc ..)
    ((P.tensHom_sq ..).vert ((P.tensHom_sq f g).tens (.vid h)))
    ((P.tensHom_sq ..).vert ((Sq.vid f).tens (P.tensHom_sq g h)))
    (assoc_sq f g h)
    (((Iso.refl (P.obj B')).tens (P.tensIso C' D')).injective.comp (P.tensIso ..).injective)

theorem tensIso_unitLeft (B : A.Bundle) :
    P.map B.unitLeft.hom =
      (P.obj B).unitLeft.hom ∘ₒ P.unitIso.hom ⊗ₕ (P.obj B).id ∘ₒ (P.tensIso A.unit B).hom :=
  (P.rel_map B.unitLeft.hom).congr_eq
    ((P.link B).rel_unitLeft.hom.comp
      ((P.rel_unitIso.hom.tens (P.link B).rel_id).comp (P.rel_tensIso A.unit B).hom))
    (by simp only [Iso.refl_hom, id_tens_id]; rfl)

theorem map_unitLeft_nat :
    P.map B'.unitLeft.hom ∘ₒ P.tensHom (P.obj A.unit).id f =
      f ∘ₒ P.map B.unitLeft.hom :=
  cube (by exact ⟨P.tensIso_unitLeft B⟩) (by exact ⟨P.tensIso_unitLeft B'⟩)
    ((P.tensHom_sq ..).vert (Sq.tens (.hid P.unitIso.hom) (.vid f))) (.vid f)
    (unitLeft_sq f) injective_id

theorem tensIso_unitRight (B : A.Bundle) :
    P.map B.unitRight.hom =
      (P.obj B).unitRight.hom ∘ₒ (P.obj B).id ⊗ₕ P.unitIso.hom ∘ₒ (P.tensIso B A.unit).hom :=
  (P.rel_map B.unitRight.hom).congr_eq
    ((P.link B).rel_unitRight.hom.comp
      (((P.link B).rel_id.tens P.rel_unitIso.hom).comp (P.rel_tensIso B A.unit).hom))
    (by simp only [Iso.refl_hom, id_tens_id]; rfl)

theorem map_unitRight_nat :
    P.map B'.unitRight.hom ∘ₒ P.tensHom f (P.obj A.unit).id =
      f ∘ₒ P.map B.unitRight.hom :=
  cube (by exact ⟨P.tensIso_unitRight B⟩) (by exact ⟨P.tensIso_unitRight B'⟩)
    ((P.tensHom_sq ..).vert (Sq.tens (.vid f) (.hid P.unitIso.hom))) (.vid f)
    (unitRight_sq f) injective_id

end

end OAI.NumberTheory.BSD.AC.Point
