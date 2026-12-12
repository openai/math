module

public import OAI.AlgebraicGeometry.ZilberPink.Tangent.Pullback
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PrincipalOpen
import Mathlib.RingTheory.PolynomialAlgebra

/-!
The ambient boundary-pair geometry.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport
open Tangent
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

def splice {ι α : Type} (b : ι → α) (w : α) : Option ι → α
  | none => w
  | some i => b i

structure BoundaryPair (E : IntermediateField ℚ ℂ) (ι : Type) extends Plain E (Option ι) where
  zero_ne :
    MvPolynomial.aeval (splice (MvPolynomial.X (R := E) (σ := ι)) 0) poly ≠ 0

variable {E : IntermediateField ℚ ℂ} {ι : Type}

namespace BoundaryPair
variable (B : BoundaryPair E ι)

def face : Plain E ι := ⟨_,B.zero_ne⟩

def «open» : Plain E (Option ι) :=
  ⟨B.poly * MvPolynomial.X none, mul_ne_zero B.ne (MvPolynomial.X_ne_zero _)⟩

lemma eval_open (x : Option ι → ℂ) :
    B.open.eval x = B.eval x * x none := by
  change MvPolynomial.aeval _ (_ * _) = _
  rw [map_mul,MvPolynomial.aeval_X]; rfl

lemma good_open (x : Option ι → ℂ) :
    x ∈ B.open.good ↔ x ∈ B.good ∧ x none ≠ 0 := by
  change B.open.eval x ≠ 0 ↔ _
  rw [eval_open,mul_ne_zero_iff]; rfl

lemma eval_face (x : ι → ℂ) : B.face.eval x = B.eval (splice x 0) := by
  change MvPolynomial.aeval _ (MvPolynomial.aeval (splice MvPolynomial.X 0) B.poly) =
    MvPolynomial.aeval _ _
  rw [MvPolynomial.comp_aeval_apply]
  have e : (fun i => MvPolynomial.aeval (R := E) x (splice MvPolynomial.X 0 i)) =
      splice x 0 := by
    funext i; cases i
    · exact map_zero _
    · exact MvPolynomial.aeval_X ..
  rw [e]

lemma good_face (x : ι → ℂ) :
    x ∈ B.face.good ↔ splice x 0 ∈ B.good := by
  change B.face.eval x ≠ 0 ↔ _
  rw [eval_face]; rfl

variable [FiniteDimensional ℚ E] [Finite ι]

abbrev D := B.face.H
abbrev U := B.open.H

def loc : Hom B.U B.H :=
  B.liftHom B.U le_rfl B.open.X <|
    (B.defined_iff ..).mpr fun s =>
      ((B.good_open _).mp (B.open.good_coord s)).1

def base : Hom B.D B.H :=
  B.liftHom B.D le_rfl (splice B.face.X 0) <|
    (B.defined_iff ..).mpr fun s => by
      rw [show s ∘ (splice B.face.X 0) = splice (B.face.coord s) 0 from
        funext (by rintro (_|_); exact map_zero _; rfl)]
      exact (B.good_face _).mp (B.face.good_coord s)

lemma loc_X (i) : B.loc.ψ (B.X i) = B.open.X i :=
  B.liftHom_X ..
lemma base_X (i) : B.base.ψ (B.X i) = splice B.face.X 0 i :=
  B.liftHom_X ..

lemma coord_loc (x) : B.coord (B.loc.pt x) = B.open.coord x := by
  funext i; change x _ = _; rw [loc_X]; rfl

lemma coord_base (x) :
    B.coord (B.base.pt x) = splice (B.face.coord x) 0 := by
  funext i; change x _ = _; rw [base_X]
  cases i
  · exact map_zero _
  · rfl

omit [FiniteDimensional ℚ E] [Finite ι] in
lemma away_aux {R : Type} (S T : Type) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (x y : R) [IsLocalization.Away x S] [IsLocalization.Away (x*y) T] :
    IsLocalization.Away (algebraMap R S y) T :=
  IsLocalization.isLocalization_of_algEquiv _
    ((IsLocalization.algEquiv (Submonoid.powers (x*y))
      (Localization.Away (algebraMap R S y)) T).extendScalarsOfIsLocalization
        S (Submonoid.powers x))

lemma loc_alg (p) : B.loc.ψ (B.alg p) = B.open.alg p := by
  let f : B.A →ₐ[E] B.open.A := { B.loc.ψ with commutes' := B.loc.comm }
  change f _ = _
  rw [B.alg_apply,MvPolynomial.comp_aeval_apply,B.open.alg_apply]
  rw [show (fun i => f (B.X i)) = _ from funext B.loc_X]

lemma loc_away :
    letI := B.loc.ψ.toAlgebra
    IsLocalization.Away (B.X none) B.open.A := by
  let := B.loc.ψ.toAlgebra
  have : IsLocalization.Away (B.poly * MvPolynomial.X none) B.open.A :=
    inferInstanceAs (IsLocalization.Away B.open.poly _)
  have : IsScalarTower (MvPolynomial (Option ι) E) B.A B.open.A :=
    .of_algebraMap_eq fun p => (B.loc_alg p).symm
  exact away_aux B.A B.open.A B.poly (MvPolynomial.X none)

section
attribute [local instance] Polynomial.algebra
open Polynomial in
lemma smooth_X (P : Plain E (Option ι)) :
    (eval₂RingHom (algebraMap ℚ P.A) (P.X none)).Smooth := by
  have : Algebra.FormallyEtale ℚ E := .of_isSeparable ..
  have : Algebra.FinitePresentation ℚ E :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale ℚ E := .mk
  let M := MvPolynomial ι E
  have : Algebra.Smooth E M := .mk
  let f := algebraMap ℚ[X] M[X]
  have sf := RingHom.Smooth.isStableUnderBaseChange ℚ M ℚ[X] M[X]
    (RingHom.smooth_algebraMap.mpr (.comp ℚ E M))
  let g := (MvPolynomial.optionEquivLeft E ι).symm
  have sg := RingHom.Smooth.of_bijective
    (R := M[X]) (S := MvPolynomial (Option ι) E)
    (f := g.toAlgHom.toRingHom) g.bijective
  let h := algebraMap (MvPolynomial (Option ι) E) P.A
  have sh : h.Smooth :=
    RingHom.smooth_algebraMap.mpr (.of_isLocalization_Away P.poly)
  suffices eval₂RingHom (algebraMap ℚ P.A) (P.X none) =
      h.comp (g.toAlgHom.toRingHom.comp f) by
    rw [this]; exact (sf.comp sg).comp sh
  apply ringHom_ext' (Subsingleton.elim ..)
  rw [coe_eval₂RingHom, eval₂_X]
  have gx : g X = MvPolynomial.X none :=
    (g.symm_apply_eq.mp (MvPolynomial.optionEquivLeft_X_none ..)).symm
  change h _ = h (g (X.map (algebraMap ℚ M)))
  rw [map_X,gx]
end

abbrev edge : Edge B.D.A B.U.A where
  A := B.A
  t := B.X none
  base := B.base.ψ
  loc := B.loc.ψ
  smooth := smooth_X _
  zero := B.base_X none
  away := B.loc_away
  conn := inferInstance

end BoundaryPair

end OAI.AlgebraicGeometry.ZilberPink.Transport
