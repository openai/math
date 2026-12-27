module

public import OAI.AlgebraicGeometry.AffineHypersurface.Integral
public import OAI.AlgebraicGeometry.AffineHypersurface.SmoothSolution
public import OAI.AlgebraicGeometry.EllipticCurve.Projective.Polynomial

/-!
# Smooth sections of a Weierstrass cubic

On the affine cone, the Jacobian criterion at a vector over a field agrees with
Mathlib's projective nonsingularity test. For sections over a general ring we use
the condition that the three partial derivatives generate the unit ideal.

A principal open of the cone containing a section has integral fibers over all fields.
This holds even in characteristics dividing the discriminant.
-/

namespace OAI.AlgebraicGeometry.EllipticCurve.Projective

public section

open WeierstrassCurve MvPolynomial AffineHypersurface
open scoped TensorProduct

variable {R S : Type*} [CommRing R] (W : WeierstrassCurve.Projective R)

theorem equation_map_iff [CommRing S] [Algebra R S] (v : Fin 3 → S) :
    (W.map (algebraMap R S)).Equation v ↔ aeval v W.polynomial = 0 := by
  rw [Projective.Equation, Projective.map_polynomial, eval_map, aeval_def]

theorem isSmoothSolution_iff_nonsingular [Field S] [Algebra R S] (v : Fin 3 → S) :
    IsSmoothSolution W.polynomial v ↔ (W.map (algebraMap R S)).Nonsingular v := by
  rw [isSmoothSolution_iff_of_isLocalRing, Projective.Nonsingular, equation_map_iff]
  simp [Projective.polynomialX, Projective.polynomialY, Projective.polynomialZ,
    Projective.map_polynomial, pderiv_map, aeval_def, eval_map, Fin.exists_fin_succ]

theorem isSmoothSolution_infinity :
    IsSmoothSolution W.polynomial ![(0 : R), 1, 0] :=
  isSmoothSolution_of_isUnit (by simp [aeval_polynomial_of_Z_eq_zero])
    (Algebra.MvPolynomial.pderiv_mem_gradientIdeal _ 2)
    (by change IsUnit (MvPolynomial.eval ![0, 1, 0] W.polynomialZ); simp)

variable (S) in
/-- A section on the open ensures that every geometric fiber is nonempty. -/
theorem isDomain_coneOpen_baseChange [Field S] [Algebra R S] {g : MvPolynomial (Fin 3) R}
    {v : Fin 3 → R} (h : W.Equation v) (u : IsUnit (MvPolynomial.eval v g)) :
    IsDomain (S ⊗[R] BasicOpenRing W.polynomial g) := by
  have hp := (irreducible_polynomial (W.map (algebraMap R S))).prime
  rw [Projective.map_polynomial] at hp
  apply isDomain_baseChange S hp (x := algebraMap R S ∘ v)
  · rw [aeval_def, ← eval₂_comp, show MvPolynomial.eval v W.polynomial = 0 from h,
      map_zero]
  · rw [aeval_def, ← eval₂_comp]
    exact (u.map (algebraMap R S)).ne_zero

open IsLocalRing in
/-- For an integral solution, the smoothness test takes place entirely in the residue field. -/
theorem isSmoothSolution_iff_residue_nonsingular [IsLocalRing R] {v : Fin 3 → R}
    (h : W.Equation v) :
    IsSmoothSolution W.polynomial v ↔ (W.map (residue R)).Nonsingular (residue R ∘ v) := by
  let f := Algebra.ofId R (ResidueField R)
  have : IsLocalHom f := ⟨fun x => (isUnit_map_iff (residue R) x).mp⟩
  change _ ↔ (W.map (algebraMap R (ResidueField R))).Nonsingular (f ∘ v)
  rw [← isSmoothSolution_iff_nonsingular]
  exact ⟨fun h' => h'.map f, fun h' => h'.of_isLocalHom h⟩

end

end OAI.AlgebraicGeometry.EllipticCurve.Projective
