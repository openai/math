module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Plumb.PortMap
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Regroup

/-!
# Comparing compact ports to one-step fibers

Many constructions naturally use all places together. A `Cover` stores a
joint complex and localization map into it, with decomposition by the
projections. The fiber is then naturally isomorphic to the compact port,
also over an additive change of category.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

namespace Plumb

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {ι : Type} [Finite ι] {A : Type*} [Category* A] [Abelian A]

structure Cover (X : Plumb ι A) where
  T : CochainComplex A ℤ
  b : T ⟶ X.B
  l : ∀ v, T ⟶ X.L v
  f : X.G ⟶ T
  fb : f ≫ b = X.arch
  fl (v : ι) : f ≫ l v = X.fin v
  split : IsIso (biprod.lift b (biproduct.lift l))

namespace Cover

/-- Constructor for the `split` property using any all-places product. -/
lemma isIso_split {I : Type} (e : Option ι ≃ I) {L : I → A} (T : A)
    (π : ∀ w, T ⟶ L w) (h : IsLimit (Fan.mk T π)) :
    IsIso (biprod.lift (π (e none)) (biproduct.lift (f := fun v => L (e (some v)))
      (fun v => π (e (some v))))) := by
  let P := fun v => L (e (some v))
  let X := L (e none) ⊞ ⨁ P
  let p : ∀ v, X ⟶ L (e v)
    | none => biprod.fst
    | some v => biprod.snd ≫ biproduct.π P v
  let q := Equiv.piCongrLeft (fun w => X ⟶ L w) e p
  let g : X ⟶ T := h.lift (Fan.mk X q)
  have hg (v) : g ≫ π (e v) = p v := by
    refine (h.fac (Fan.mk X q) ⟨e v⟩).trans ?_
    change q (e v) = _
    simp [q]
  refine ⟨g, ?_, ?_⟩
  · apply Fan.IsLimit.hom_ext h
    intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    change _ ≫ π (e v) = 𝟙 T ≫ π (e v)
    rw [Category.id_comp, Category.assoc, hg]
    cases v
    · exact biprod.lift_fst ..
    · dsimp only [p]
      erw [biprod.lift_snd_assoc, biproduct.lift_π]
  · apply biprod.hom_ext
    · rw [Category.id_comp, Category.assoc, biprod.lift_fst, hg]
    · apply biproduct.hom_ext; intro v
      rw [Category.id_comp, Category.assoc, Category.assoc, biprod.lift_snd_assoc,
        biproduct.lift_π, hg]

variable {X Y : Plumb ι A} (S : Cover X)

attribute [reassoc] fb fl

abbrev p : S.T ⟶ X.P := biproduct.lift S.l

@[reassoc]
lemma fp : S.f ≫ S.p = X.tot.fin := by
  apply biproduct.hom_ext; intro v
  rw [Category.assoc, biproduct.lift_π, biproduct.lift_π, fl]

abbrev regroup : mappingFiber S.f ≅ X.C :=
  have := S.split
  have := mappingFiber.isIso_regroup _ _ _ _ _ S.fb S.fp
  asIso (mappingFiber.regroup _ _ _ _ _ S.fb S.fp)

@[reassoc]
lemma natural (T : Cover Y) (u : X ⟶ Y) (a : S.T ⟶ T.T)
    (hf : u.G ≫ T.f = S.f ≫ a)
    (hb : a ≫ T.b = S.b ≫ u.B)
    (hl : ∀ v, a ≫ T.l v = S.l v ≫ u.L v) :
    mappingFiber.map S.f T.f _ _ hf ≫ T.regroup.hom = S.regroup.hom ≫ u.C := by
  refine mappingFiber.regroup_natural _ _ _ _ _ S.fb S.fp _ _ _ _ _ T.fb T.fp
    _ _ _ _ hf u.arch u.fin_tot hb ?_
  apply biproduct.hom_ext; intro v
  rw [Category.assoc, Category.assoc, biproduct.lift_π, biproduct.map_π,
    biproduct.lift_π_assoc, hl]


variable {A' : Type*} [Category* A'] [Abelian A'] {Y' : Plumb ι A'}
  (T' : Cover Y') (F : A ⥤ A') [F.Additive]

local notation "Φ" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
variable (u : (Plumb.map F).obj X ⟶ Y') (a : (Φ F).obj S.T ⟶ T'.T)
    (hf : u.G ≫ T'.f = (Φ F).map S.f ≫ a)
    (hb : a ≫ T'.b = (Φ F).map S.b ≫ u.B)
    (hl : ∀ v, a ≫ T'.l v = (Φ F).map (S.l v) ≫ u.L v)

open mappingFiber

include hl in
lemma over_p :
    a ≫ T'.p = (Φ F).map S.p ≫ over F u .P := by
  apply biproduct.hom_ext
  intro v
  change _ = ((Φ F).map S.p ≫ (commP F X).hom ≫ u.P) ≫ _
  rw [Category.assoc, biproduct.lift_π, hl, Category.assoc, Category.assoc,
    biproduct.map_π, commP_proj_assoc, ← Category.assoc, ← Functor.map_comp, biproduct.lift_π]

include hb in
lemma over_forget :
    mapOver F S.f T'.f _ _ hf ≫ forgetTo _ _ _ T'.fb =
      (Φ F).map (forgetTo _ _ _ S.fb) ≫ over F u .D := by
  change _ = (Φ F).map _ ≫ commD F X ≫ u.D
  rw [mapOver_map, mapOver_map, map_mapOver]
  simp only [Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id, hb]


include hb hl in
@[reassoc]
lemma natural_over :
    mapOver F S.f T'.f _ _ hf ≫ T'.regroup.hom =
      (Φ F).map S.regroup.hom ≫ over F u .C := by
  change _ = _ ≫ commC F X ≫ u.C
  rw [mapOver_map]
  ext i
  let j := i - 1
  have h : j + 1 = i := by dsimp [j]; omega
  simp only [regroup, asIso_hom]
  apply mappingFiber.hom_ext _ _ h
  · rw [comp_f, comp_f, Category.assoc, regroup_f_fst, ← comp_f,
      over_forget S T' F u a hf hb, comp_f,
      Category.assoc _ _ (mappingFiber.fst _ _), mapOver_f_fst,
      Functor.mapHomologicalComplex_map_f, Functor.mapHomologicalComplex_map_f,
      ← Category.assoc _ (F.map _), ← F.map_comp, regroup_f_fst]
  · rw [comp_f, comp_f, Category.assoc, regroup_f_snd, mapOver_f_snd_assoc,
      ← comp_f, over_p S T' F u a hl, comp_f,
      Category.assoc _ _ (mappingFiber.snd _ _ _ _), mapOver_f_snd,
      Functor.mapHomologicalComplex_map_f, Functor.mapHomologicalComplex_map_f,
      ← Category.assoc _ (F.map _), ← F.map_comp,
      ← Category.assoc _ (F.map _), ← F.map_comp, regroup_f_snd]


include hb hl in
/-- Transport finite-level compact comparison to the compact port. -/
lemma quasiIsoAt_C (i : ℤ)
    (h : QuasiIsoAt (mapOver F S.f T'.f _ _ hf) i) :
    QuasiIsoAt u.C i := by
  rw [show u.C = (port _ .C).map u from rfl, ← quasiIsoAt_over]
  rw [← quasiIsoAt_iff_comp_left ((Φ F).map S.regroup.hom), ← natural_over S T' F u a hf hb hl,
    quasiIsoAt_iff_comp_right]
  exact h

end Cover
end Plumb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
