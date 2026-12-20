module
public import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Flat monomorphisms and generic points

Characterization of function field presentations by a flat mono.
-/

open _root_.AlgebraicGeometry CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{0}} {K : Type} [Field K]

-- See also OAI.NumberTheory.Transcendence.Deep.TraySh.SchemeUProof (heavier import).
public lemma isIso_stalkMap_of_flat_mono (f : X ⟶ Y) [Flat f] [Mono f] (x : X) :
    IsIso (f.stalkMap x) := by
  have hm : Mono (Spec.map (f.stalkMap x)) := mono_of_mono_fac (SpecMap_stalkMap_fromSpecStalk f)
  have hh : (f.stalkMap x).hom.FaithfullyFlat := by
    let := (f.stalkMap x).hom.toAlgebra
    let : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
    let : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
      inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
    exact Module.FaithfullyFlat.of_flat_of_isLocalHom
  obtain ⟨_, _⟩ := (flat_and_surjective_SpecMap_iff _).mpr hh
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (isIso_SpecMap_iff.mp (Flat.isIso_of_surjective_of_mono _))

public lemma isDominant_of_genericPoint (f : X ⟶ Y) [IrreducibleSpace Y]
    (h : genericPoint Y ∈ Set.range f) : IsDominant f :=
  ⟨fun y => closure_mono (Set.singleton_subset_iff.mpr h) (genericPoint_specializes y).mem_closure⟩

public lemma isDominant_of_flat (f : X ⟶ Y) [Nonempty X]
    [IrreducibleSpace Y] [Flat f] : IsDominant f := by
  obtain ⟨x, _, hx⟩ := Flat.generalizingMap f (genericPoint_specializes (f (Classical.ofNonempty : X)))
  exact f.isDominant_of_genericPoint ⟨x, hx⟩

public lemma apply_genericPoint (f : X ⟶ Y) [IrreducibleSpace X] [IrreducibleSpace Y]
    [IsDominant f] : f (genericPoint X) = genericPoint Y := by
  apply IsGenericPoint.eq _ (genericPoint_spec Y)
  simpa [f.denseRange.closure_range] using (genericPoint_spec X).image f.continuous

public lemma exists_iso_fromSpecStalk_of_flat_mono (f : X ⟶ Y)
    [Flat f] [Mono f] {x : X} {y : Y} (e : f x = y) :
    ∃ i : Spec (X.presheaf.stalk x) ≅ Spec (Y.presheaf.stalk y),
      i.hom ≫ Y.fromSpecStalk y = X.fromSpecStalk x ≫ f := by
  subst y
  have := f.isIso_stalkMap_of_flat_mono x
  exact ⟨asIso (Spec.map (f.stalkMap x)), SpecMap_stalkMap_fromSpecStalk f⟩

public lemma exists_iso_generic_of_flat_mono [IrreducibleSpace X] (f : Sp K ⟶ X)
    [Flat f] [Mono f] :
    ∃ i : Sp K ≅ Spec X.functionField,
      i.hom ≫ X.fromSpecStalk (genericPoint X) = f := by
  let g := (Sp K).fromSpecStalk (genericPoint (Sp K))
  have : Surjective g := ⟨Function.surjective_to_subsingleton _⟩
  have : IsIso g := Flat.isIso_of_surjective_of_mono _
  have := f.isDominant_of_flat
  obtain ⟨i, h⟩ := f.exists_iso_fromSpecStalk_of_flat_mono f.apply_genericPoint
  exact ⟨(asIso g).symm ≪≫ i, by rw [Iso.trans_hom, Category.assoc, h]; exact IsIso.inv_hom_id_assoc g f⟩

/-- Characterization of a function field presentation by a flat mono. -/
public lemma flat_mono_iff_generic [IrreducibleSpace X] (f : Sp K ⟶ X) :
    Flat f ∧ Mono f ↔ ∃ i : Sp K ≅ Spec X.functionField,
      i.hom ≫ X.fromSpecStalk (genericPoint X) = f := by
  constructor
  · rintro ⟨_, _⟩; exact f.exists_iso_generic_of_flat_mono
  · rintro ⟨i, rfl⟩
    exact ⟨by infer_instance, by infer_instance⟩

public lemma iso_of_flats [IrreducibleSpace X] {F : Type} [Field F]
    (f : Sp K ⟶ X) [Flat f] [Mono f] (g : Sp F ⟶ X) [Flat g] [Mono g] :
    ∃ i : Sp K ≅ Sp F, i.hom ≫ g = f := by
  obtain ⟨i, hi⟩ := f.exists_iso_generic_of_flat_mono
  obtain ⟨j, hj⟩ := g.exists_iso_generic_of_flat_mono
  exact ⟨i ≪≫ j.symm, by rw [← hj, Iso.trans_hom, Category.assoc, Iso.symm_hom,
    Iso.inv_hom_id_assoc, hi]⟩

end AlgebraicGeometry.Scheme.Hom
