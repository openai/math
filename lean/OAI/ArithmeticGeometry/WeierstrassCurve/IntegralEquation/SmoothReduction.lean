module

public import OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation.LocalFactors
public import OAI.AlgebraicGeometry.EllipticCurve.HomogeneousCoordinates
public import OAI.AlgebraicGeometry.EllipticCurve.Projective.SmoothSolution
import OAI.LinearAlgebra.Unimodular.Proportionality
import OAI.RingTheory.Valuation.IntegralCoordinates

/-!
# Testing nonsingular reduction in homogeneous coordinates

The usual affine test for nonsingular reduction excludes a finite point only
when both coordinates are integral and reduce to a singular point. We show it
agrees with testing the residue of any unimodular integral representative.
This criterion holds over every local domain embedded in a field.

Over the fraction field of a valuation ring, we also give unconditional
existence of an integral representative with a coordinate equal to one.
-/

namespace OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation

public section

open IsLocalRing WeierstrassCurve.Projective OAI.AlgebraicGeometry.EllipticCurve
open OAI.LinearAlgebra.Unimodular OAI.AlgebraicGeometry.AffineHypersurface

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {M : WeierstrassCurve R}
  {P : (M.baseChange K).toAffine.Point} {v : Fin 3 → R}

theorem equation_of_generic_coordinates (hf : Function.Injective (algebraMap R K))
    (he : algebraMap R K ∘ v ≈ homogeneousCoordinates P) : M.toProjective.Equation v :=
  (map_equation _ hf _).mp <|
    (equation_of_equiv he).mpr (nonsingular_homogeneousCoordinates P).1

section Local

variable [IsLocalRing R] (hf : Function.Injective (algebraMap R K))
  (hv : Ideal.span (Set.range v) = ⊤) (he : algebraMap R K ∘ v ≈ homogeneousCoordinates P)

include hf hv he

theorem residue_nonsingular_iff :
    (M.map (residue R)).toProjective.Nonsingular (residue R ∘ v) ↔
      HasNonsingularReduction M K P := by
  have compare (w : Fin 3 → R) (i : Fin 3) (hi : w i = 1)
      (e : algebraMap R K ∘ w = homogeneousCoordinates P) :
      (M.map (residue R)).toProjective.Nonsingular (residue R ∘ v) ↔
        (M.map (residue R)).toProjective.Nonsingular (residue R ∘ w) := by
    have hw : Ideal.span (Set.range w) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_range_self : w i ∈ _) (hi.symm ▸ isUnit_one)
    apply nonsingular_of_equiv
    exact exists_unit_smul_map (residue R) ((exists_unit_smul_map_iff hw hv hf).mp (e.symm ▸ he))
  have eqn := (equation_of_generic_coordinates hf he).map (residue R)
  cases P with
  | zero =>
    rw [compare ![0, 1, 0] 1 rfl (by simp [comp_fin3, homogeneousCoordinates])]
    simp [comp_fin3, nonsingular_zero, HasNonsingularReduction]
  | some x y =>
    have test (X Y : R) (hx : algebraMap R K X = x) (hy : algebraMap R K Y = y) :
        (M.map (residue R)).toProjective.Nonsingular (residue R ∘ v) ↔
          (M.map (residue R)).toAffine.Nonsingular (residue R X) (residue R Y) := by
      rw [compare ![X, Y, 1] 2 rfl (by simp [comp_fin3, hx, hy]), comp_fin3,
        map_one, nonsingular_some]
    refine ⟨fun h X Y hx hy => (test X Y hx hy).mp h, fun h => ?_⟩
    by_cases hz : IsUnit (v 2)
    · obtain ⟨z, e⟩ := (exists_lift_iff_isUnit hf hv (y := ![x, y, 1]) (i := 2) rfl he).mpr hz
      exact (test (z 0) (z 1) (congrFun e 0) (congrFun e 1)).mpr
        (h (z 0) (z 1) (congrFun e 0) (congrFun e 1))
    · exact Projective.nonsingular_of_equation_of_Z_eq_zero _ eqn
        (ne_zero (span_range_comp_eq_top hv _)) (by simpa using hz)

theorem isSmoothSolution_iff_hasNonsingularReduction :
    IsSmoothSolution M.toProjective.polynomial v ↔ HasNonsingularReduction M K P :=
  (Projective.isSmoothSolution_iff_residue_nonsingular _
    (equation_of_generic_coordinates hf he)).trans (residue_nonsingular_iff hf hv he)

end Local

variable [IsDomain R] [ValuationRing R] [IsFractionRing R K]

theorem exists_coordinates (P : (M.baseChange K).toAffine.Point) :
    ∃ v : Fin 3 → R, algebraMap R K ∘ v ≈ homogeneousCoordinates P ∧ ∃ i, v i = 1 := by
  obtain ⟨i, hi⟩ := exists_normalizing_coordinate P
  have hn : homogeneousCoordinates P ≠ 0 := fun e =>
    one_ne_zero ((hi P Iff.rfl).symm.trans (congrFun e i))
  obtain ⟨u, v, hv, i, hi⟩ :=
    RingTheory.Valuation.exists_integral_coordinates_of_isFractionRing R hn
  exact ⟨v, ⟨u, hv.symm⟩, i, hi⟩

theorem exists_isSmoothSolution_iff (P : (M.baseChange K).toAffine.Point) :
    (∃ v, algebraMap R K ∘ v ≈ homogeneousCoordinates P ∧
      IsSmoothSolution M.toProjective.polynomial v) ↔ HasNonsingularReduction M K P := by
  constructor
  · rintro ⟨v, he, hv⟩
    have h := hv.span_range_eq_top (Projective.polynomial_isHomogeneous _) (by decide)
    exact (isSmoothSolution_iff_hasNonsingularReduction
      (IsFractionRing.injective R K) h he).mp hv
  · intro hp
    obtain ⟨v, he, i, hi⟩ := exists_coordinates P
    have h : Ideal.span (Set.range v) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_range_self : v i ∈ _) (hi.symm ▸ isUnit_one)
    exact ⟨v, he, (isSmoothSolution_iff_hasNonsingularReduction
      (IsFractionRing.injective R K) h he).mpr hp⟩

end

end OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation
