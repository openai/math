module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandSections
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.Etale.Field

/-!
# Finite Galois covers and geometric points
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Moon.Tsen

open Land

variable {K L M : Type} [Field K] [Countable K]
  [Field L] [Countable L] [Field M] [Countable M]

section

variable [Algebra K L]

abbrev projection (K L : Type) [Field K] [Countable K] [Field L] [Countable L]
    [Algebra K L] : spec L ⟶ spec K := specMap (algebraMap K L)

def flip (g : Gal(L/K)) : spec L ⟶ spec L := specMap (g : L →+* L)

omit [Countable K] in
theorem flip_ring (g : Gal(L/K)) (x : L) : (flip g).ring x = g x := by
  rw [flip, specMap_ring]; rfl

theorem flip_w (g : Gal(L/K)) : flip g ≫ projection K L = projection K L := by
  apply ext_ring
  ext x
  rw [comp_ring_apply, flip_ring, projection, specMap_ring, g.commutes]

omit [Countable K] in
theorem flip_mul (g h : Gal(L/K)) : flip g ≫ flip h = flip (g*h) := by
  apply ext_ring
  ext x
  rw [comp_ring_apply, flip_ring, flip_ring, flip_ring]
  rfl

variable [IsGalois K L]

theorem turn (v w : spec M ⟶ spec L)
    (h : v ≫ projection K L = w ≫ projection K L) :
    ∃! g : Gal(L/K), v ≫ flip g = w := by
  let := v.ring.toAlgebra
  let := (v ≫ projection K L).ring.toAlgebra
  have : IsScalarTower K L M := .of_algebraMap_eq fun x => by
    change (v ≫ projection K L).ring x = v.ring _
    rw [comp_ring_apply, projection, specMap_ring]
  let f : L →ₐ[K] M :=
    ⟨w.ring, fun x => by
      change w.ring _ = (v ≫ projection K L).ring x
      rw [h, comp_ring_apply, projection, specMap_ring]⟩
  have e : v ≫ flip (f.restrictNormal' L) = w := by
    apply ext_ring
    ext x
    rw [comp_ring_apply, flip_ring]
    exact f.restrictNormal_commutes L x
  refine ⟨_, e, fun g hg => ?_⟩
  ext x
  apply v.ring.injective
  rw [← flip_ring, ← comp_ring_apply, hg, ← flip_ring (f.restrictNormal' L),
    ← comp_ring_apply, e]

theorem orbit (x y : (spec L).Pt)
    (h : projection K L x = projection K L y) :
    ∃! g : Gal(L/K), flip g x = y := by
  rcases x with ⟨c, x⟩
  rcases y with ⟨d, y⟩
  change Pt.mk c (x ≫ _) = Pt.mk d (y ≫ _) at h
  injection h with h hxy
  subst d
  obtain ⟨g, e, u⟩ := turn x y (K := K) (eq_of_heq hxy)
  exact ⟨g, congrArg (Pt.mk c) e, fun i (h : Pt.mk c _ = _) => u i (by injection h)⟩

variable (K L) [FiniteDimensional K L]

theorem et : Et (projection K L) := by
  rw [Et, projection, specMap_scm, HasRingHomProperty.Spec_iff (P := @Etale)]
  refine RingHom.etale_algebraMap.mpr ?_
  have := Algebra.FormallyEtale.of_isSeparable K L
  have : Algebra.FinitePresentation K L :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact {}

theorem onto : Function.Surjective (projection K L) := by
  intro x
  exact ((et K L).ft.mem_range x).mpr
    ⟨IsLocalRing.closedPoint L, Subsingleton.elim (α := PrimeSpectrum K) _ _⟩

end

private theorem galois_over [Algebra K M]
    [FiniteDimensional K M] [Algebra.IsSeparable K M] :
    ∃ (L : Type) (_ : Field L) (_ : Countable L) (_ : Algebra K L),
      FiniteDimensional K L ∧ IsGalois K L ∧
      ∃ f : spec L ⟶ spec M, f ≫ projection K M = projection K L := by
  let L := IntermediateField.normalClosure K M (AlgebraicClosure K)
  have : FiniteDimensional K L := normalClosure.is_finiteDimensional _ _ _
  have h : L ≤ separableClosure K (AlgebraicClosure K) := by
    refine normalClosure_le_iff.mpr fun f _ => ?_
    rintro ⟨x, rfl⟩
    exact IsSeparable.map f f.injective (Algebra.IsSeparable.isSeparable _ _)
  have : Algebra.IsSeparable K L :=
    ⟨fun x => IsSeparable.of_algHom K L.val (h x.prop)⟩
  let f : M →ₐ[K] L := (normalClosure.algHomEquiv K M _).symm IsAlgClosed.lift
  have : Countable L := (Module.finBasis K L).equivFun.injective.countable
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, {}, specMap f, ?_⟩
  apply ext_ring
  ext1 x
  simp only [projection, comp_ring_apply, specMap_ring]
  exact f.commutes _

/-- A finite Galois extension refining a given étale cover. -/
theorem refine_cover {X : Land} (p : X ⟶ spec K)
    (hp : Et p) (onto : Function.Surjective p) :
    ∃ (L : Type) (_ : Field L) (_ : Countable L) (_ : Algebra K L),
      FiniteDimensional K L ∧ IsGalois K L ∧
      ∃ f : spec L ⟶ X, f ≫ p = projection K L := by
  obtain ⟨x, -⟩ := surjective_scm onto (IsLocalRing.closedPoint K)
  obtain ⟨y, -, hy⟩ := isClosed_univ.exists_closed_singleton ⟨x, trivial⟩
  let M := X.scm.residueField y
  let q : spec M ⟶ X := arrow (X.scm.fromSpecResidueField y)
  have hq : Cl q := by
    unfold Cl q
    rw [arrow_scm]
    exact isClosed_singleton_iff_isClosedImmersion.mp hy
  let := (q ≫ p).ring.toAlgebra
  have e : q ≫ p = projection K M := (specMap_of_ring _).symm
  have : Algebra.FiniteType K M := by
    have h := hq.ft.comp hp.ft
    rw [e, projection, Ft, specMap_scm,
      HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h
    exact RingHom.finiteType_algebraMap.mp h
  have : Algebra.FormallyUnramified K M := by
    have h : FormallyUnramified (q ≫ p).scm := by
      rw [comp_scm]
      exact MorphismProperty.comp_mem (@FormallyUnramified) _ _
        (by infer_instance) (by infer_instance)
    rw [e, projection, specMap_scm,
      HasRingHomProperty.Spec_iff (P := @FormallyUnramified)] at h
    exact RingHom.formallyUnramified_algebraMap.mp h
  have := Algebra.FormallyUnramified.isSeparable K M
  have : FiniteDimensional K M := Algebra.IsIntegral.finite
  obtain ⟨L, _, _, _, _, _, f, hf⟩ := galois_over (K := K) (M := M)
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    f ≫ q, by rw [Category.assoc, e, hf]⟩

end BSD.Moon.Tsen

end OAI.NumberTheory.BirchSwinnertonDyer
