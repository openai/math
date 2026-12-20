module

public import OAI.AlgebraicGeometry.Resolution.Atlas.CoxSystem
import OAI.AlgebraicGeometry.Blowup.LocalRings
import OAI.RingTheory.CommonField.Map
import OAI.RingTheory.CommonField.RationalExtension
import OAI.RingTheory.LocalAlgebra.MonomialIdeal
import OAI.RingTheory.LocalAlgebra.RegularSmooth

/-!
# Local comparison in the total-coordinate construction

We compare the proposed blowup (center `I`) of the `i`-th affine chart
with the given blowup (center `H`) of the graded affine envelope.
Our comparison takes place where

* we are over the affine chart,
* each fractional ideal `M j`, multiplied by its variable `t j`, generates
  the unit ideal, and
* this chart's diagonal variable is invertible.

There, we are automatically over the envelope, the boundary ideals agree,
and principality of the two centers is equivalent by the formula comparing them.

For a local ring `R` downstairs where all the `M j` are principal, we can
always find a point upstairs for this comparison. Namely, choose generators
`g j ∈ M j` over `R`, then adjoin independent variables
`z j = g j * t j` to `R` and localize at 1 on the closed fiber.
When `R` is on the downstairs blowup all the `M j` are principal, and we
show (using minimality) that the extension lives on the envelope blowup.
Smoothness and monomiality pull back down to `R` since `R` is even
a local retract. We also use such local comparisons to check support.
-/

open OAI.RingTheory.CommonField OAI.AlgebraicGeometry.Blowup

open OAI.RingTheory.LocalAlgebra

universe u

namespace OAI.AlgebraicGeometry.Resolution.Atlas

open Graded

variable {k K L ι J : Type u} [Field k] [Field K] [Algebra k K]
  [Field L] [Algebra k L] [Fintype J]

/-- The conditions allowing local comparison over a given affine chart. -/
structure CenterComparison (A : ι → Subalgebra k K) (M : ι → J → Submodule k K)
    (δ : ι → J) (β : RationalExtension k K J L) (i : ι) (S : Subalgebra k L) : Prop where
  contains_chart : (A i).map β.ι ≤ S
  variableMultiple_unit (j) : UnitSpan S (variableMultiple β (M i j) j)
  diagonal_unit : UnitIn S (β.t (δ i))

variable {A : ι → Subalgebra k K} {a I : ι → Submodule k K} {M : ι → J → Submodule k K}
  {δ : ι → J} {β : RationalExtension k K J L} {B : Subalgebra k L} {b H : Submodule k L}
  {i : ι} {S T : Subalgebra k L}

namespace CenterComparison

lemma prod_ne (hM : CoxSystem A a M δ) (i : ι) : (∏ j, M i j) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ hM.ne_zero i j

section
variable (patch : CenterComparison A M δ β i S) (hB : CoxEnvelope A a M δ β B b)
include patch hB

lemma contains_envelope : B ≤ S :=
  hB.le_of_contains_chart i S patch.contains_chart fun j ↦ (patch.variableMultiple_unit j).le

lemma marking : extendSpan S b = extendSpan S ((a i).map β.ι.toLinearMap) :=
  (hB.restrict_chart i S (patch.contains_envelope hB) patch.diagonal_unit.inv_mem).2.2

variable [IsLocalRing S]

/-- Any ring dominated by `S` and containing `B` also lies in the comparison patch. -/
lemma of_dom (h : DominatedBy T S) (hle : B ≤ T) : CenterComparison A M δ β i T := by
  have hu := h.reflects_units _ (hle (hB.var_mem i)) patch.diagonal_unit
  obtain ⟨h₁, h₂, -⟩ := hB.restrict_chart i T hle hu.inv_mem
  exact ⟨h₁, fun j ↦ h.of_unitSpan (h₂ j) (patch.variableMultiple_unit j), hu⟩

lemma principal_iff (hM : CoxSystem A a M δ) (hI : CoxCenter A a M β B H I) :
    Principal (S.comap β.ι) (I i) ↔ Principal S H := by
  have hp : Principal S ((∏ j, M i j).map β.ι.toLinearMap) := by
    rw [map_prodSubmodule]
    apply Principal.prod
    intro j _
    have hj := patch.variableMultiple_unit j
    exact hj.principal.of_dvd (dvd_mul_right _ _) hj.ne_zero
  obtain ⟨n, hn⟩ := hI.extension_eq i S patch.contains_chart (patch.contains_envelope hB) patch.variableMultiple_unit
  rw [principal_comap_iff, principal_congr hn]
  exact (hp.pow n).mul_iff (pow_ne_zero n (map_ne_zeroSubmodule.mpr (prod_ne hM i)))

lemma unitSpan_center (hM : CoxSystem A a M δ) (hres : Resolves B b H)
    (hI : CoxCenter A a M β B H I) (ha : UnitSpan (S.comap β.ι) (a i)) :
    UnitSpan (S.comap β.ι) (I i) := by
  have := isLocalRing_comap β.ι S
  have hp := hM.prod_unit i _ (Subalgebra.map_le.mp patch.contains_chart) ha
  obtain ⟨n, hn⟩ := hI.extension_eq i S patch.contains_chart (patch.contains_envelope hB) patch.variableMultiple_unit
  rw [unitSpan_comap_iff] at hp ha ⊢
  rw [UnitSpan, hn, (hp.pow n).extendSpan_mul_cancel_left]
  exact (hres.support S (patch.contains_envelope hB)).mp ((patch.marking hB).trans ha.eq)

end

/-- Lift any `R` principalizing the product. We ask for minimality within
the patch over `R`, and for `R` to be a retract of the lift. -/
lemma exists_patch (hA : IsBirational A) (hM : CoxSystem A a M δ) (β : RationalExtension k K J L)
    {R : Subalgebra k K} [IsLocalRing R] (hle : A i ≤ R) (hp : Principal R (∏ j, M i j)) :
    ∃ (S : Subalgebra k L) (_ : IsLocalRing S),
      CenterComparison A M δ β i S ∧ S.comap β.ι = R ∧
      (∀ T, DominatedBy T S → CenterComparison A M δ β i T → R ≤ T.comap β.ι → S ≤ T) ∧
      ∃ (f : R →ₐ[k] S) (φ : S →ₐ[k] R),
        (∀ x, (f x : L) = β.ι x) ∧ IsLocalHom φ ∧ Function.LeftInverse φ f := by
  have hgen (j) : ∃ g ∈ M i j, extendSpan R (M i j) = principalSpan R g ∧ (j = δ i → g = 1) := by
    by_cases h : j = δ i
    · subst j
      rw [hM.diagonal, extendSpan_toSubmodule hle]
      exact ⟨1, (A i).one_mem, (principalSpan_one R).symm, fun _ ↦ rfl⟩
    · have hj := hp.of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) (prod_ne hM i)
      obtain ⟨g, hg, hgen⟩ := hj.exists_mem
      exact ⟨g, hg, hgen, fun e ↦ (h e).elim⟩
  choose g hg hgen hdiag using hgen
  have hg0 (j) : g j ≠ 0 := generator_ne_zero (hgen j) (hM.ne_zero i j)
  have : IsFractionRing R K := by
    have := hA.fractionRing i
    refine IsFractionRing.of_field _ _ fun x ↦ ?_
    obtain ⟨a, b, -, he⟩ := IsFractionRing.div_surjective (A i) x
    exact ⟨Subalgebra.inclusion hle a, Subalgebra.inclusion hle b, he.symm⟩
  obtain ⟨S, _, hloc, he, hz, hret⟩ := β.exists_localizationOf_scaledPolynomialRing R hg0
  refine ⟨S, inferInstance, ⟨?_, ?_, ?_⟩, he, ?_, hret⟩
  · rwa [Subalgebra.map_le, he]
  · intro j
    refine unitSpan_of_mem_unitIn (variableMultiple_le.mpr ?_) (mul_mem_variableMultiple (hg j)) (hz j)
    intro c hc
    obtain ⟨r, hr, rfl⟩ := mem_principalSpan.mp ((extendSpan_eq_principalSpan.mp (hgen j)).2 hc)
    rw [map_mul, mul_assoc]
    exact S.mul_mem (he.ge hr) (hz j).mem
  · simpa only [hdiag _ rfl, map_one, one_mul] using hz (δ i)
  · intro T hTS patch hRT
    have hpoly := β.scaledPolynomialRing_le (Subalgebra.map_le.mpr hRT)
      (fun j ↦ (patch.variableMultiple_unit j).le (mul_mem_variableMultiple (hg j)))
    exact hloc.minimal hpoly hTS

end CenterComparison

open CenterComparison

/-- Resolution descends from the graded affine envelope to each of the
original affine charts. -/
public theorem CoxCenter.resolves [PerfectField k] (hA : IsBirational A) (ha : IsMarking A a)
    (hM : CoxSystem A a M δ) (hB : CoxEnvelope A a M δ β B b)
    (hHh : FiniteHomogeneousSpan B (β.homogeneousPart B) H) (hH0 : H ≠ 0) (hres : Resolves B b H)
    (hI : CoxCenter A a M β B H I) (i : ι) :
    Resolves (A i) (a i) (I i) := by
  constructor
  · intro R _ hle
    constructor
    · intro hu
      obtain ⟨S, _, patch, he, -⟩ := exists_patch hA hM β hle (hM.prod_unit i R hle hu).principal
      rw [← he] at hu ⊢
      exact patch.unitSpan_center hB hM hres hI hu
    · exact fun hu ↦ hu.mono (hI.le_marking i) (fun _ hx ↦ hle (ha.le i hx))
  · intro R _ pt
    obtain ⟨S, _, patch, he, hmin, f, φ, hf, _, hinv⟩ :=
      exists_patch hA hM β pt.le (pt.principal.of_dvd (hI.prod_dvd i) pt.ne_zero)
    -- Our lift is on the envelope blowup.
    have pt' : IsPoint B H S := by
      refine ⟨patch.contains_envelope hB, hH0, (patch.principal_iff hB hM hI).mp ?_, ?_⟩
      · rw [he]
        exact pt.principal
      · intro T _ hBT hTH hTS
        have patchT := patch.of_dom hB hTS hBT
        have := isLocalRing_comap β.ι T
        exact hmin T hTS patchT
          (pt.minimal _ (Subalgebra.map_le.mp patchT.contains_chart)
            ((patchT.principal_iff hB hM hI).mpr hTH)
            (he ▸ hTS.comap β.ι))
    obtain ⟨hs, hm⟩ := hres.smooth_monomial S pt'
    constructor
    · exact Algebra.FormallySmooth.of_split φ ((Ideal.Quotient.mkₐ _ _).comp f) (AlgHom.ext hinv)
    · have := hB.finiteType
      have hfin : FinitelyGenerated B H := by
        obtain ⟨s, -, he⟩ := hHh
        exact ⟨s, s.finite_toSet, by rw [he]; exact stable_ringSpan _ _⟩
      have := pt'.essFiniteType hfin
      have := (regular_iff_formallySmooth k S).mpr hs
      have hle : a i ≤ R.toSubmodule := fun _ hx ↦ pt.le (ha.le i hx)
      have hmap : (ideal R (a i)).map f = ideal S b :=
        (map_ideal_of_embedding f β.ι hf hle).trans (ideal_congr (patch.marking hB).symm)
      exact IsMonomial.of_retract f.toRingHom φ.toRingHom hinv (hmap.symm ▸ hm)

end OAI.AlgebraicGeometry.Resolution.Atlas
