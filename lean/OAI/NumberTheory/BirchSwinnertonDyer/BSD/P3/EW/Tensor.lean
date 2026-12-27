module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EW.Generators
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Lifting.Left
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

/-!
# Extending on f.g. groups

For exact F : Ab → C produce an exact, colimit-preserving functor
with canonical comparison mono to F and agreeing with F on
finitely generated groups.

The extension is tensor with F(ℤ), hence preserves colimits. The comparison
is mono at f.g. groups, thus everywhere by AB5. Hence the extension
also preserves monos, so is exact.
-/

namespace BSD.P3.EW
variable {C : Type*} [Category.{0} C] [Abelian C] [HasColimits C]

namespace Tensor

abbrev hom (X : C) : C ⥤ ModuleCat ℤ := (linearCoyoneda ℤ C).obj (Opposite.op X)

local instance (X : C) : (hom X).IsRightAdjoint := by
  have : ((hom X) ⋙ forget _).IsRightAdjoint := (sigmaConstAdj X).isRightAdjoint
  refine @isRightAdjoint_triangle_lift _ _ _ _ _ _ _ _ (hom X)
    (Adjunction.ofIsRightAdjoint (forget _)) ?_ _ this
  exact fun _ => regularEpiOfEpi _

/-- Additive extension of X. -/
def of (X : C) : ModuleCat ℤ ⥤ C := (hom X).leftAdjoint

def adj (X : C) : of X ⊣ hom X := Adjunction.ofIsRightAdjoint _

instance (X : C) : (of X).IsLeftAdjoint := (adj X).isLeftAdjoint
instance (X : C) : (of X).Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (of X)
  exact Functor.additive_of_preservesBinaryBiproducts _

def unit (X : C) : (of X).obj Z ≅ X := by
  let e : coyoneda.obj (Opposite.op ((of X).obj Z)) ≅ coyoneda.obj (Opposite.op X) :=
    NatIso.ofComponents
      (fun Y => (((adj X).homEquiv Z Y).trans elt.symm.toEquiv).toIso)
      (by
        intro Y Y' g
        ext f
        change elt.symm ((adj X).homEquiv Z Y' (f ≫ g)) =
          elt.symm ((adj X).homEquiv Z Y f ≫ (hom X).map g)
        rw [Adjunction.homEquiv_naturality_right])
  exact (coyoneda.preimageIso e).unop.symm

end Tensor

variable (F : ModuleCat ℤ ⥤ C) [F.Additive]

abbrev hull : ModuleCat ℤ ⥤ C := Tensor.of (F.obj Z)

def compare : hull F ⟶ F := lift _ _ (Tensor.unit _).hom

lemma isIso_compare_Z : IsIso ((compare F).app Z) := by
  unfold compare; rw [lift_app]; infer_instance

end BSD.P3.EW

namespace BSD.P3.EW

/-- Natural iso detected at vertices for functors preserving this colimit. -/
lemma iso_colim {C D J : Type*} [Category* C] [Category* D] [Category* J]
    {F G : C ⥤ D} (τ : F ⟶ G) {d : J ⥤ C} [PreservesColimit d F]
    [PreservesColimit d G] {c : Cocone d} (hc : IsColimit c)
    (h : ∀ j, IsIso (τ.app (d.obj j))) : IsIso (τ.app c.pt) := by
  have : IsIso (Functor.whiskerLeft d τ) :=
    (NatTrans.isIso_iff_isIso_app _).mpr h
  let p := isColimitOfPreserves F hc
  let q := (IsColimit.precomposeHomEquiv
    (asIso (Functor.whiskerLeft d τ)) _).symm (isColimitOfPreserves G hc)
  have e : τ.app c.pt = (p.coconePointUniqueUpToIso q).hom := by
    refine p.hom_ext (fun j => ?_)
    exact (τ.naturality (c.ι.app j)).trans (p.comp_coconePointUniqueUpToIso_hom q j).symm
  rw [e]; infer_instance

lemma iso_fg {C : Type*} [Category* C]
    {F G : ModuleCat.{0} ℤ ⥤ C} (τ : F ⟶ G)
    [PreservesFiniteColimits F] [PreservesFiniteColimits G]
    (h : IsIso (τ.app Z)) (M : ModuleCat ℤ) [Module.Finite ℤ M] :
    IsIso (τ.app M) := by
  have free (n : ℕ) : IsIso (τ.app (ModuleCat.of ℤ (Fin n → ℤ))) := by
    let f : Fin n → ModuleCat ℤ := fun _ => Z
    let e : ⨁ f ≅ ModuleCat.of ℤ (Fin n → ℤ) := ModuleCat.biproductIsoPi _
    have : IsIso (τ.app (⨁ f)) := iso_colim τ (biproduct.isColimit f) (fun _ => h)
    rw [← isIso_comp_left_iff (F.map e.hom), τ.naturality]; infer_instance
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' ℤ M
  obtain ⟨m,g,hg⟩ := Module.Finite.exists_fin' ℤ (LinearMap.ker f)
  let g' := (LinearMap.ker f).subtype.comp g
  have ex : Function.Exact g' f := LinearMap.exact_iff.mpr (by
    simp [g', LinearMap.range_comp, LinearMap.range_eq_top.mpr hg])
  refine iso_colim τ (ModuleCat.isColimitCokernelCofork
    (ModuleCat.ofHom g') (ModuleCat.ofHom f) ex hf) ?_
  rintro (_|_) <;> exact free _

variable {C : Type*} [Category.{0} C] [Abelian C] [HasColimits C] [AB5 C]

lemma mono_of_colim {J : Type} [SmallCategory J] [IsFiltered J]
    {d : J ⥤ C} {c : Cocone d} (hc : IsColimit c)
    {X : C} (f : c.pt ⟶ X) (h : ∀ j, Mono (c.ι.app j ≫ f)) : Mono f := by
  have : ∀ j, Mono ((c.extend f).ι.app j) := h
  have := NatTrans.mono_of_mono_app (c.extend f).ι
  have := IsFiltered.isConnected J
  exact colim.map_mono' (c.extend f).ι hc (isColimitConstCocone J X) f
    (fun j => (Category.comp_id _).symm)

section Span

variable (M : ModuleCat.{0} ℤ)
attribute [local instance 10] AddCommGroup.toIntModule

abbrev spanDiagram : Finset M ⥤ ModuleCat ℤ where
  obj i := .of ℤ (Submodule.span ℤ (i : Set M))
  map f := ModuleCat.ofHom (Submodule.inclusion (Submodule.span_mono f.le))
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev spanCocone : Cocone (spanDiagram M) where
  pt := M
  ι := ⟨fun _ => ModuleCat.ofHom (Submodule.subtype _), fun _ _ _ => rfl⟩

lemma span_fg (i : Finset M) : Module.Finite ℤ ((spanDiagram M).obj i) :=
  ⟨(Submodule.fg_top _).mpr (Submodule.fg_span i.finite_toSet)⟩

lemma span_mono (i : Finset M) : Mono ((spanCocone M).ι.app i) :=
  inferInstanceAs (Mono (ModuleCat.ofHom (Submodule.span ℤ (i : Set M)).subtype))

lemma isColimit_span : Nonempty (IsColimit (spanCocone M)) := by
  classical
  rw [(colimit.isColimit _).nonempty_isColimit_iff_isIso_desc]
  change IsIso (colimit.desc _ _)

  have : Mono (colimit.desc _ (spanCocone M)) :=
    mono_of_colim (colimit.isColimit _) _ (fun i => by
      change Mono (colimit.ι _ i ≫ colimit.desc (spanDiagram M) (spanCocone M))
      rw [colimit.ι_desc]; exact span_mono M i)
  have : Epi (colimit.desc _ (spanCocone M)) := by
    rw [ModuleCat.epi_iff_surjective]
    intro x
    change M at x
    let y : (spanDiagram M).obj {x} := ⟨x, Submodule.subset_span (by simp)⟩
    refine ⟨colimit.ι (spanDiagram M) {x} y, ?_⟩
    exact ConcreteCategory.congr_hom (colimit.ι_desc (spanCocone M) {x}) y
  exact isIso_of_mono_of_epi _

/-- Canonical colimit as union of f.g. groups. -/
def spanColimit : IsColimit (spanCocone M) := (isColimit_span M).some

end Span

variable (F : ModuleCat ℤ ⥤ C) [F.Additive] [PreservesFiniteColimits F]

omit [AB5 C] in
lemma iso_compare_fg (M : ModuleCat ℤ) [Module.Finite ℤ M] : IsIso ((compare F).app M) :=
  iso_fg _ (isIso_compare_Z F) M

variable [PreservesFiniteLimits F]

instance mono_compare (M) : Mono ((compare F).app M) := by
  classical
  refine mono_of_colim (isColimitOfPreserves (hull F) (spanColimit M)) _ (fun i => ?_)
  change Mono ((hull F).map ((spanCocone M).ι.app i) ≫ _)
  erw [(compare F).naturality ((spanCocone M).ι.app i)]
  have := span_fg M i
  have := iso_compare_fg F ((spanDiagram M).obj i)
  let u : (spanDiagram M).obj i ⟶ M := (spanCocone M).ι.app i
  have : Mono u := span_mono M i
  exact inferInstanceAs (Mono ((compare F).app _ ≫ F.map u))

lemma exact_hull : PreservesFiniteLimits (hull F) := by
  have : (hull F).PreservesMonomorphisms := by
    constructor
    intro X Y f _
    have : Mono ((hull F).map f ≫ (compare F).app Y) := by rw [(compare F).naturality]; infer_instance
    exact mono_of_mono _ ((compare F).app Y)
  have := (hull F).preservesHomology_of_preservesMonos_and_cokernels
  exact (hull F).preservesFiniteLimits_of_preservesHomology

end BSD.P3.EW

end OAI.NumberTheory.BirchSwinnertonDyer
