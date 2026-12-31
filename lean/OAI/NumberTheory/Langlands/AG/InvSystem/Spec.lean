module

public import OAI.NumberTheory.Langlands.AG.InvSystem.Cone
public import OAI.NumberTheory.Langlands.AG.SchemeDefs

/-! # Affine limits -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.InvSystem

open CategoryTheory

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]

open Limits

/-- The system corresponding to a diagram of rings. -/
def spec (A : ι ⥤ CommAlgCat.{0} k) : InvSystem k ι where
  obj i := Spec (A.obj i)
  map h := Spec.map (A.map (homOfLE h))
  map_refl _ := by simp
  map_trans h h' := by rw [← Spec.map_comp, ← A.map_comp]; rfl

variable {A : ι ⥤ CommAlgCat.{0} k} {c : Cocone A}

lemma spec_isLimit (hc : IsColimit c) :
    (spec A).IsLimit (fun i => Spec.map (c.ι.app i)) where
  comm h := by change _ ≫ Spec.map _ = _; rw [← Spec.map_comp, c.w]
  lift {R} x hx := by
    let d : Cocone A := ⟨R, ⟨x, fun _ _ f => hx (leOfHom f)⟩⟩
    exact ⟨hc.desc d, hc.fac d⟩
  uniq _ _ h := hc.hom_ext h

variable {s t : InvSystem k ι} {X : Space k} {π : (i : ι) → X ⟶ s.obj i}

lemma IsLimit.of_iso (h : s.IsLimit π) (e : ∀ i, s.obj i ≅ t.obj i)
    (he : ∀ {i j} (a : i ≤ j), (e j).hom ≫ t.map a = s.map a ≫ (e i).hom) :
    t.IsLimit (fun i => π i ≫ (e i).hom) where
  comm a := by rw [Category.assoc, he, ← Category.assoc, h.comm]
  lift x hx := by
    have comm {i j} (a : i ≤ j) :
        (s.map a).app ((e j).inv.app (x j)) = (e i).inv.app (x i) := by
      have sq : (e j).inv ≫ s.map a = t.map a ≫ (e i).inv := by
        rw [Iso.eq_comp_inv, Category.assoc, ← he]
        simp
      rw [← Space.comp_app, sq, Space.comp_app, hx]
    obtain ⟨y, hy⟩ := h.lift _ comm
    exact ⟨y, fun i => by rw [Space.comp_app, hy, Space.hom_inv_app]⟩
  uniq x y hxy := h.uniq x y fun i => (Space.equivOfIso (e i) _).injective (hxy i)

private lemma spec_inj {R S : CommAlgCat.{0} k} {f g : R ⟶ S}
    (h : Spec.map f = Spec.map g) : f = g :=
  congrArg (·.app (𝟙 S)) h

private lemma exists_spec {R S : CommAlgCat.{0} k} (f : Spec S ⟶ Spec R) :
    ∃ g : R ⟶ S, Spec.map g = f :=
  ⟨f.app (𝟙 S), Space.ext_spec (Category.comp_id _)⟩

private lemma exists_diagram (ha : ∀ i, IsAffine (s.obj i)) :
    ∃ (A : ι ⥤ CommAlgCat.{0} k) (e : ∀ i, Spec (A.obj i) ≅ s.obj i),
      ∀ {i j} (a : i ≤ j), (e j).hom ≫ s.map a = Spec.map (A.map (homOfLE a)) ≫ (e i).hom := by
  choose R e using ha
  let E i := (e i).some
  choose m hm using fun (i j : ι) (f : i ⟶ j) => exists_spec
    ((E j).hom ≫ s.map (leOfHom f) ≫ (E i).inv)
  let A : ι ⥤ CommAlgCat.{0} k :=
    { obj := R
      map := fun f => m _ _ f
      map_id := fun _ => spec_inj (by rw [hm]; simp)
      map_comp := fun f g => spec_inj (by
        rw [Spec.map_comp, hm, hm, hm]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc (s.map _), s.map_trans]) }
  refine ⟨A, E, fun {i j} a => ?_⟩
  change _ = Spec.map (m i j _) ≫ _
  rw [hm]
  simp

lemma IsLimit.exists_model (h : s.IsLimit π) (ha : ∀ i, IsAffine (s.obj i)) :
    ∃ (A : ι ⥤ CommAlgCat.{0} k) (c : Cocone A) (_ : IsColimit c)
      (e : ∀ i, Spec (A.obj i) ≅ s.obj i) (e₀ : Spec c.pt ≅ X),
      (∀ {i j} (a : i ≤ j), (e j).hom ≫ s.map a =
        Spec.map (A.map (homOfLE a)) ≫ (e i).hom) ∧
      ∀ i, e₀.hom ≫ π i = Spec.map (c.ι.app i) ≫ (e i).hom := by
  obtain ⟨A, e, he⟩ := exists_diagram ha
  obtain ⟨e₀, he₀⟩ :=
    ((spec_isLimit (colimit.isColimit A)).of_iso (t := s) e he).exists_iso h
  exact ⟨A, _, colimit.isColimit A, e, e₀, he, he₀⟩

lemma IsLimit.isAffine (h : s.IsLimit π) (ha : ∀ i, IsAffine (s.obj i)) : IsAffine X := by
  obtain ⟨_, _, _, _, e, _⟩ := h.exists_model ha
  exact ⟨_, ⟨e⟩⟩

end OAI.NumberTheory.Langlands.AG.InvSystem
