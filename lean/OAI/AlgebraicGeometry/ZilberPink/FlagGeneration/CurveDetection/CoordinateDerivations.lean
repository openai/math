module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PrincipalOpen
public import Mathlib.RingTheory.Kaehler.Basic
import OAI.NumberTheory.Transcendence.LinearAlgebra.SpanMap
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Unramified.Field

/-!
# Coordinates

Adapts `OAI.NumberTheory.Transcendence.IteratedPeriods.Bundle` and
`OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Coordinates` (`sameOmega`),
including code.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Plain

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {E : IntermediateField ℚ ℂ} {ι : Type}
  [FiniteDimensional ℚ E]

open KaehlerDifferential Module

variable (P : Plain E ι)

/-- Rational vs number field base. -/
lemma omega_equiv (R : Type) [CommRing R] [Algebra ℚ R] [Algebra E R]
    [IsScalarTower ℚ E R] :
    Function.Bijective (KaehlerDifferential.map ℚ E R R) := by
  have : Algebra.FormallyUnramified ℚ E := .of_isSeparable _ _
  refine ⟨LinearMap.ker_eq_bot.mp ?_, KaehlerDifferential.map_surjective _ _ _⟩
  rw [← range_mapBaseChange]
  apply le_bot_iff.mp
  rintro _ ⟨x,rfl⟩
  rw [Subsingleton.elim x 0, map_zero]
  exact Submodule.zero_mem _

lemma exists_dx : ∃ b : Basis ι P.A Ω[P.A⁄ℚ], ∀ i, b i = D ℚ P.A (P.X i) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := P.A) (Submonoid.powers P.poly)
  have bc := (isBaseChange_of_formallyEtale E (MvPolynomial ι E) P.A).isBC
  let e := LinearEquiv.ofBijective _ (omega_equiv (E := E) P.A)
  refine ⟨(bc.basis (mvPolynomialBasis E ι)).map e.symm, fun i => ?_⟩
  rw [Basis.map_apply, IsBC.basis_apply, mvPolynomialBasis_apply, map_D, e.symm_apply_eq]
  change _ = KaehlerDifferential.map ℚ E P.A P.A _
  rw [map_D]
  rfl

/-- The basis of differentials. -/
def dx : Basis ι P.A Ω[P.A⁄ℚ] := P.exists_dx.choose

theorem dx_apply (i : ι) : P.dx i = D ℚ P.A (P.X i) :=
  P.exists_dx.choose_spec i

/-- Partial derivative. -/
def partialD (i : ι) : Derivation ℚ P.A P.A := (P.dx.coord i).compDer (D ℚ P.A)

lemma partialD_X [DecidableEq ι] (i j : ι) :
    P.partialD i (P.X j) = if j = i then 1 else 0 := by
  change P.dx.repr (D ℚ P.A _) i = _
  rw [← dx_apply, Basis.repr_self, Finsupp.single_apply]
