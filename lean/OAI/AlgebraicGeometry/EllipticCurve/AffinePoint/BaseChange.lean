module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Field isomorphisms and groups of Weierstrass points

An isomorphism of extension fields induces an additive equivalence on
the nonsingular affine points, including the point at infinity. In
particular the field automorphisms act additively on the points.

We also compare a Weierstrass curve over a field with the curve obtained
by applying a field isomorphism to its coefficients. No nonvanishing
condition on the discriminant is needed.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.EllipticCurve.AffinePoint

open WeierstrassCurve WeierstrassCurve.Affine

variable {R F L : Type*} [CommRing R] [Field F] [Field L] [DecidableEq F] [DecidableEq L]
  [Algebra R F] [Algebra R L]

/-- Transport nonsingular points by an isomorphism of extension fields. -/
@[expose] def baseChangeAddEquiv (W : Affine R) (e : F ≃ₐ[R] L) :
    (W⁄F).Point ≃+ (W⁄L).Point where
  toFun := Point.map e.toAlgHom
  invFun := Point.map e.symm.toAlgHom
  left_inv P := by
    rw [Point.map_map, AlgEquiv.symm_comp]
    exact Point.map_id P
  right_inv P := by
    rw [Point.map_map, AlgEquiv.comp_symm]
    exact Point.map_id P
  map_add' := map_add (Point.map e.toAlgHom)

@[simp]
theorem baseChangeAddEquiv_apply (W : Affine R) (e : F ≃ₐ[R] L) (P : (W⁄F).Point) :
    baseChangeAddEquiv W e P = Point.map e.toAlgHom P := rfl

/-- The action on points induced by the automorphisms of the extension field. -/
instance instDistribMulAction (W : Affine R) : DistribMulAction (F ≃ₐ[R] F) (W⁄F).Point where
  smul := fun g => baseChangeAddEquiv W g
  one_smul := Point.map_id
  mul_smul g h P := (Point.map_map h.toAlgHom g.toAlgHom P).symm
  smul_zero g := map_zero (baseChangeAddEquiv W g)
  smul_add g := map_add (baseChangeAddEquiv W g)

theorem smul_def (W : Affine R) (g : F ≃ₐ[R] F) (P : (W⁄F).Point) :
    g • P = Point.map g.toAlgHom P := rfl

/-- Compare a curve to the one obtained by mapping its coefficients along
a field isomorphism. -/
@[expose] def mapRingEquiv (W : Affine F) (e : F ≃+* L) :
    W.Point ≃+ (W.map e.toRingHom).Point :=
  letI := e.toRingHom.toAlgebra
  baseChangeAddEquiv W (AlgEquiv.ofRingEquiv (f := e) fun _ => rfl)

@[simp]
theorem mapRingEquiv_some (W : Affine F) (e : F ≃+* L) {x y : F}
    (h : W.Nonsingular x y) :
    mapRingEquiv W e (.some x y h) =
      .some (e x) (e y) ((W.map_nonsingular (f := e.toRingHom) e.injective x y).mpr h) :=
  rfl

end OAI.AlgebraicGeometry.EllipticCurve.AffinePoint

end
