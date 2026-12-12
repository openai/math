import OAI.CategoryTheory.DG.AlgebraLocalization
import OAI.CategoryTheory.DG.ModuleLocalization

/-!
Morphisms inverted by a DG algebra localization can be specified by a generating family of
homogeneous classes.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

open Limits DGLocalization

variable {A B C : Morita.DGAlgebra}

theorem familyDenoms_uniform (S : Set (Morita.AlgebraCohomology A)) :
    familyDenoms (Morita.constantFamilies S) = algDenoms S := by
  ext s
  constructor
  · rintro ⟨_, hs, ⟨⟩, _, _, rfl⟩
    exact hs
  · intro hs
    exact ⟨fun _ => s.ringElement, hs, (), s.deg, s.gr, rfl⟩

theorem grSet_of_uniform {S : Set (Morita.AlgebraCohomology A)}
    (h : Morita.OreSystem (Morita.constantFamilies S)) :
    HomogeneousSet S := by
  intro s hs
  obtain ⟨n, g⟩ := h.degree (s := fun _ => s) hs
  exact ⟨_, g ()⟩

theorem homogeneous_of_generatedFamilies {S : Set (Morita.AlgebraCohomology A)}
    (h : Morita.OreSystem (Morita.generatedFamilies S)) :
    HomogeneousSet S :=
  (grSet_of_uniform h).subset Submonoid.subset_closure

private theorem invert_closure (f : Morita.AlgebraMorphismClass A B)
    (S : Set (Morita.AlgebraCohomology A)) :
    (∀ s ∈ (Submonoid.closure S : Set (Morita.AlgebraCohomology A)), IsUnit (f.algebraMap s)) ↔
      ∀ s ∈ S, IsUnit (f.algebraMap s) := by
  refine ⟨fun h _ hs => h _ (Submonoid.subset_closure hs), fun h s hs =>
    Submonoid.closure_induction h (by rw [map_one]; exact isUnit_one) (by
      intros; rw [map_mul]; exact IsUnit.mul ‹_› ‹_›) hs⟩

private theorem post_h {A B C : Morita.DGAlgebra}
    {d : DerivedHom A B} {e : DerivedHom B C} {d' : DerivedHom A C}
    {F : Morita.AlgebraMorphism A B} {K : Morita.AlgebraMorphism B C}
      {G : Morita.AlgebraMorphism A C}
    (hd : DerivedBimodule.Represents d F) (he : DerivedBimodule.Represents e K)
      (hd' : DerivedBimodule.Represents d' G)
    (w : d ≫ e = d')
    {i j} (x : A.cohomHom i j) :
    K.mapCohomology (F.mapCohomology x) = G.mapCohomology x := by
  subst d'
  obtain ⟨⟩ := i
  obtain ⟨⟩ := j
  rw [he.hmap, hd.hmap, hd'.hmap, DerivedBimodule.quasiFunctorClass_comp,
      Morita.AlgebraMorphismClass.comp_onCohomology]

variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization]

theorem invertsAlg_generatedFamilies {S : Set (Morita.AlgebraCohomology A)}
    (ore : Morita.OreSystem (Morita.generatedFamilies S)) (d : DerivedHom A B) :
    InvertsAlg (familyDenoms (Morita.generatedFamilies S)) d ↔ InvertsAlg (algDenoms S) d := by
  rw [Morita.generatedFamilies, familyDenoms_uniform, invertsAlg_algDenoms (grSet_of_uniform ore),
    invert_closure, invertsAlg_algDenoms (homogeneous_of_generatedFamilies ore)]

variable [HasOreLocalization]

theorem localizesAlg_familyDenoms_iff {S : Set (Morita.EndFamily A)}
    (ore : Morita.OreSystem S) {d : DerivedHom A B} {F : Morita.AlgebraMorphism A B}
    (h : DerivedBimodule.Represents d F) :
    LocalizesAlg (familyDenoms S) d ↔ Morita.IsLocalization S F := by
  obtain ⟨Y, e, f, he, w⟩ := alg_strictify d
  rw [← localizesAlg_cancel_right _ d e, w, localizesAlg_ho]

  have dep := DerivedBimodule.Represents.representative e
  exact (localizes_familyDenoms_iff ore (FunctorOver.of (Morita.DGAlgebra.asCategory.map f))).trans
    (loc_comp_ff dep.qff (post_h h dep (.ho f) w)).symm

theorem localizesAlg_algDenoms_iff {S : Set (Morita.AlgebraCohomology A)}
    (ore : Morita.OreSystem (Morita.generatedFamilies S)) {d : DerivedHom A B}
      {F : Morita.AlgebraMorphism A B}
    (h : DerivedBimodule.Represents d F) :
    LocalizesAlg (algDenoms S) d ↔ Morita.IsLocalization (Morita.generatedFamilies S) F := by
  rw [← localizesAlg_familyDenoms_iff ore h, localizesAlg_iff, localizesAlg_iff]
  simp only [invertsAlg_generatedFamilies ore]

end

end OAI.CategoryTheory.DG
