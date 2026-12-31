module

public import OAI.NumberTheory.Langlands.VerdierDef
public import OAI.NumberTheory.Langlands.IsCharge
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Descending charges through fraction categories

For an exact functor exhibiting fractions, every triangle in the target lifts
to a triangle in the source up to isomorphism. Charges vanishing on the kernel
therefore descend.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Fractions

open CategoryTheory

variable {A B : TriCat} {neg : A → Prop} {F : A ⥤ B}

theorem exists_ext (h : Fractions neg F) (e : TriCat.Exact F)
    {X Y Z} (t : B.ext X Y Z) :
    ∃ x y z, A.ext x y z ∧
      Nonempty (F.obj x ≅ X) ∧ Nonempty (F.obj y ≅ Y) ∧ Nonempty (F.obj z ≅ Z) := by
  obtain ⟨f, g, t⟩ := t
  obtain ⟨x, ⟨i⟩⟩ := h.essSurj.mem_essImage X
  obtain ⟨y, ⟨j⟩⟩ := h.essSurj.mem_essImage Y
  obtain ⟨x', s, a, hs, ha⟩ := h.roof (i.hom ≫ f ≫ j.inv)
  obtain ⟨z, b, tb⟩ := A.cone a
  let i' := asIso (F.map s) ≪≫ i
  have t' : B.tri (F.map a) (j.hom ≫ g) :=
    B.of_iso' i'.symm j.symm (.refl _) t (by simp [← ha, i']) (by simp)
  obtain ⟨k, _⟩ := (e tb).cone_iso t'
  exact ⟨x', y, z, tb.ext, ⟨i'⟩, ⟨j⟩, ⟨k⟩⟩

variable {G : Type*} [AddCommGroup G] {q : A → G} (h : Fractions neg F)
  (e : TriCat.Exact F) (hq : IsCharge q) (hn : ∀ X, neg X → q X = 0)

include h e hq hn

theorem charge_eq_map {x y} (f : x ⟶ y) (s : IsIso (F.map f)) :
    q x = q y := by
  obtain ⟨z, g, t⟩ := A.cone f
  rw [hq t.ext, hn z (h.isZero_iff.mp ((e t).iso₁_iff.mp s)), add_zero]

theorem charge_eq_iso {x y} (f : F.obj x ≅ F.obj y) :
    q x = q y := by
  obtain ⟨z, s, a, hs, ha⟩ := h.roof f.hom
  exact (h.charge_eq_map e hq hn s hs).symm.trans
    (h.charge_eq_map e hq hn a (by rw [← ha]; infer_instance))

theorem descends :
    ∃ p : B → G, IsCharge p ∧ ∀ x, p (F.obj x) = q x := by
  let := h.essSurj
  let p := q ∘ F.objPreimage
  have hp : ∀ ⦃x y⦄, (F.obj x ≅ y) → p y = q x :=
    fun _ _ i => h.charge_eq_iso e hq hn (F.objObjPreimageIso _ ≪≫ i.symm)
  refine ⟨p, ?_, fun _ => hp (.refl _)⟩
  intro X Y Z t
  obtain ⟨x, y, z, t, ⟨i⟩, ⟨j⟩, ⟨k⟩⟩ := h.exists_ext e t
  rw [hp i, hp j, hp k, hq t]

end OAI.NumberTheory.Langlands.Fractions
