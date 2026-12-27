module

public import OAI.AlgebraicGeometry.AffineHypersurface.CoordinateRing

/-!
# Points of a basic open on an affine hypersurface

For any algebra `S`, a point of the hypersurface `q = 0` where `g` is invertible
is an algebra homomorphism `BasicOpenRing q g →ₐ[R] S`. The equivalence below
gives its coordinates in both directions.
-/

namespace OAI.AlgebraicGeometry.AffineHypersurface

@[expose] public noncomputable section

open _root_.MvPolynomial

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] (q g : MvPolynomial ι R)

/-- Evaluation on the hypersurface. -/
def eval {x : ι → S} (hx : aeval x q = 0) : CoordinateRing q →ₐ[R] S :=
  Ideal.Quotient.liftₐ (Ideal.span {q}) (aeval x) (by
    change Ideal.span {q} ≤ RingHom.ker (aeval x)
    refine Ideal.span_le.mpr ?_
    rintro _ rfl
    exact hx)

@[simp]
theorem eval_mk {x : ι → S} (hx : aeval x q = 0) (p : MvPolynomial ι R) :
    eval q hx (Ideal.Quotient.mk (Ideal.span {q}) p) = aeval x p := rfl

/-- Restrict a polynomial to the basic open. -/
def restrict : MvPolynomial ι R →ₐ[R] BasicOpenRing q g :=
  (IsScalarTower.toAlgHom R (CoordinateRing q) _).comp (Ideal.Quotient.mkₐ R _)

@[simp]
theorem restrict_self : restrict q g q = 0 :=
  congrArg (algebraMap (CoordinateRing q) (BasicOpenRing q g))
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self q)) |>.trans (map_zero _)

theorem isUnit_restrict : IsUnit (restrict q g g) :=
  IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk (Ideal.span {q}) g)

/-- Universal coordinates on the basic open. -/
def coordinates : ι → BasicOpenRing q g :=
  restrict q g ∘ X

@[simp]
theorem aeval_coordinates (p : MvPolynomial ι R) :
    aeval (coordinates q g) p = restrict q g p :=
  DFunLike.congr_fun (aeval_unique (restrict q g)).symm p

/-- Evaluate on the basic open at coordinates `x`. -/
def specialize {x : ι → S} (hx : aeval x q = 0) (hu : IsUnit (aeval x g)) :
    BasicOpenRing q g →ₐ[R] S :=
  IsLocalization.Away.liftAlgHom (f := eval q hx)
    (Ideal.Quotient.mk (Ideal.span {q}) g) (by rwa [eval_mk])

@[simp]
theorem specialize_restrict {x : ι → S} (hx : aeval x q = 0) (hu : IsUnit (aeval x g))
    (p : MvPolynomial ι R) :
    specialize q g hx hu (restrict q g p) = aeval x p := by
  change specialize q g hx hu (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {q}) p)) = _
  rw [specialize, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  exact eval_mk _ _ _

@[simp]
theorem specialize_coordinates {x : ι → S} (hx : aeval x q = 0) (hu : IsUnit (aeval x g)) :
    specialize q g hx hu ∘ coordinates q g = x :=
  funext fun i => (specialize_restrict q g hx hu (X i)).trans (aeval_X x i)

theorem hom_restrict (f : BasicOpenRing q g →ₐ[R] S) (p : MvPolynomial ι R) :
    f (restrict q g p) = aeval (f ∘ coordinates q g) p := by
  rw [← aeval_coordinates]
  exact comp_aeval_apply _ _ _

theorem hom_ext {f f' : BasicOpenRing q g →ₐ[R] S}
    (h : f ∘ coordinates q g = f' ∘ coordinates q g) : f = f' := by
  apply IsLocalization.algHom_ext (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {q}) g))
  ext p
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  change f (restrict q g p) = f' (restrict q g p)
  rw [hom_restrict, hom_restrict, h]

/-- Algebra homomorphisms are precisely solutions on which `g` takes a unit value. -/
def pointsEquiv :
    (BasicOpenRing q g →ₐ[R] S) ≃ {x : ι → S // aeval x q = 0 ∧ IsUnit (aeval x g)} where
  toFun f := ⟨f ∘ coordinates q g, by
    rw [← hom_restrict, ← hom_restrict, restrict_self, map_zero]
    exact ⟨rfl, (isUnit_restrict q g).map f⟩⟩
  invFun x := specialize q g x.property.1 x.property.2
  left_inv f := hom_ext q g (specialize_coordinates ..)
  right_inv x := Subtype.ext (specialize_coordinates ..)

end

end OAI.AlgebraicGeometry.AffineHypersurface
