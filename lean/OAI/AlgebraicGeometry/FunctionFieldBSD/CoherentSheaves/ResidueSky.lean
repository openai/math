module
public import Mathlib.AlgebraicGeometry.Noetherian

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
public import Mathlib.AlgebraicGeometry.ResidueField
public import OAI.NumberTheory.Transcendence.Geo.QC.Defs
public import Mathlib.RingTheory.Length
import OAI.NumberTheory.Transcendence.Geo.QC.Push
import OAI.NumberTheory.Transcendence.Geo.ModSh.PushTop
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-!
# Residue skyscrapers

Direct image from a residue-field point. The object is quasi-coherent,
has simple stalk at that point, and writing a morphism there is equivalent
to writing at the sole stalk.
-/

noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace IsLocalRing

/-- A nonzero finite module over a local ring surjects onto
any given simple module. -/
public lemma exists_surjection_simple (R : Type*) [CommRing R] [IsLocalRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
    (N : Type*) [AddCommGroup N] [Module R N] [IsSimpleModule R N] :
    ∃ f : M →ₗ[R] N, Function.Surjective f := by
  obtain ⟨S, h⟩ : ∃ S : Submodule R M, IsCoatom S := IsCoatomic.exists_coatom _
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (isSimpleModule_iff_isCoatom.mpr h)
  obtain ⟨J, hJ, ⟨d⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule R N)
  obtain rfl : I = J := (eq_maximalIdeal hI).trans (eq_maximalIdeal hJ).symm
  let t := e.trans d.symm
  exact ⟨t.toLinearMap.comp S.mkQ, t.surjective.comp S.mkQ_surjective⟩

end IsLocalRing

private lemma length_transport {R S M : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] (σ : R →+* S) (e : M →ₛₗ[σ] S)
    (hσ : Function.Surjective σ) (he : Function.Bijective e) (field : IsField S) :
    Module.length R M = 1 := by
  let := σ.toAlgebra
  let t : M ≃ₗ[R] S := LinearEquiv.ofBijective
    ({ toFun := e
       map_add' := map_add e
       map_smul' := fun a m => e.map_smulₛₗ a m } : M →ₗ[R] S)
    he
  rw [t.length_eq, Module.length_eq_of_surjective (show Function.Surjective (algebraMap R S) from hσ)]
  let := field.toField
  exact Module.length_eq_one_iff.mpr inferInstance

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{0}} (x : X)

private lemma all_reg [Subsingleton Y] (N : Y.Mod) (z : Y) (s : ∀ z : Y, N z) :
    N.sheets.RegAt z s := by
  obtain ⟨t, ht, e⟩ := N.exists_regAt (s z)
  have : t = s := funext fun y => Subsingleton.elim z y ▸ e
  exact this ▸ ht

private lemma hom_at_point [Subsingleton Y] (f : Y ⟶ X) (y : Y)
    (M : X.Mod) (N : Y.Mod)
    (φ : M (f y) →ₗ[X.𝒪 (f y)] N.fwd f (f y)) :
    ∃ u : M.Hom (N.fwd f), u (f y) = φ := by
  let v' (y' : Y) : M (f y') →ₛₗ[f.map𝒪 y'] N y' :=
    Subsingleton.elim y y' ▸ (N.counit f y).comp φ
  let v : ModSh.Map f.map𝒪 M N := ⟨v', by
    apply Sheets.map_iff_regAt.mpr
    intro z s _
    exact all_reg N _ _⟩
  refine ⟨v.transpose, LinearMap.ext fun m => ?_⟩
  have hf : Topology.IsInducing f := .of_subsingleton _
  apply ((N.isPush_counit f).bijective_of_isInducing hf y).injective
  exact v.counitMod_transpose y m

/-- The skyscraper direct image of the residue field at a point. -/
@[expose] public def residueSky (X : Scheme.{0}) (x : X) : X.Mod :=
  (Spec (X.residueField x)).𝒪.self.fwd (X.fromSpecResidueField x)

public lemma residueSky_hom (M : X.Mod) (φ : M x →ₗ[X.𝒪 x] X.residueSky x x) :
    ∃ u : M.Hom (X.residueSky x), u x = φ := by
  revert φ
  have h : ∀ (φ : M (X.fromSpecResidueField x default) →ₗ[_] X.residueSky x _),
      ∃ u : M.Hom (X.residueSky x), u (X.fromSpecResidueField x default) = φ :=
    hom_at_point (X.fromSpecResidueField x) default M _
  rwa [fromSpecResidueField_apply] at h

public lemma residueSky_subsingleton {y : X} (h : ¬ y ≤ x) :
    Subsingleton (X.residueSky x y) :=
  ((Spec _).𝒪.self.isPush_counit (X.fromSpecResidueField x)).subsingleton
    (by rw [range_fromSpecResidueField]; exact fun w => h (specializes_iff_mem_closure.mpr w))

public lemma residueSky_length : Module.length (X.𝒪 x) (X.residueSky x x) = 1 := by
  let Y := Spec (X.residueField x)
  let f : Y ⟶ X := X.fromSpecResidueField x
  let y : Y := default
  have hf : Topology.IsInducing f := .of_subsingleton _
  have h : Module.length (X.𝒪 (f y)) (X.residueSky x (f y)) = 1 :=
    length_transport (f.map𝒪 y) (Y.𝒪.self.counit f y)
      (f.stalkMap_surjective y)
      ((Y.𝒪.self.isPush_counit f).bijective_of_isInducing hf y)
      (isField_stalk_of_closure_mem_irreducibleComponents Y y (by
        simp [show ({y} : Set Y) = Set.univ from Set.eq_univ_of_forall (fun _ => Subsingleton.elim _ _), irreducibleComponents_eq_singleton]))
  rwa [show f y = x from fromSpecResidueField_apply ..] at h

public lemma residueSky_qc : (X.residueSky x).QC :=
  ((Spec _).𝒪.self.isPush_counit (X.fromSpecResidueField x)).qc (Spec _).𝒪.vb_self.fp.qc

public lemma residueSky_fp [IsLocallyNoetherian X] (hx : IsClosed ({x} : Set X)) :
    (X.residueSky x).FP :=
  haveI := isClosed_singleton_iff_isClosedImmersion.mp hx
  ((Spec _).𝒪.self.isPush_counit (X.fromSpecResidueField x)).fp (Spec _).𝒪.vb_self.fp

public lemma surject_residueSky {M : X.Mod} (hm : M.FP) [Nontrivial (M x)] :
    ∃ u : M.Hom (X.residueSky x), Function.Surjective (u x) := by
  have := (hm.ft x).finite
  have := Module.length_eq_one_iff.mp (residueSky_length x)
  let : IsLocalRing (X.𝒪 x) := inferInstanceAs (IsLocalRing (X.presheaf.stalk x))
  obtain ⟨φ, hφ⟩ := IsLocalRing.exists_surjection_simple (X.𝒪 x) (M x) (X.residueSky x x)
  obtain ⟨u, e⟩ := residueSky_hom x M φ
  exact ⟨u, e.symm ▸ hφ⟩

end AlgebraicGeometry.Scheme
