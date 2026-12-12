module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoordinateDerivations
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingCriterion
public import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Etale.Field
import OAI.NumberTheory.Transcendence.Geo.Ideal.Smooth

/-!
# Smooth scalar coordinates

Uses/adapts `Geo.Smooth.RingCriterion` and `Geo.Ideal.Smooth`;
also adapts BoundaryPair.smooth_X including code.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Polynomial KaehlerDifferential

theorem smooth_coord {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Finite ι] (P : Plain E ι) (x : P.A)
    (i : ι) (h : IsUnit (P.partialD i x)) :
    (eval₂RingHom (algebraMap ℚ P.A) x).Smooth := by
  have : Algebra.FormallyEtale ℚ E := .of_isSeparable ..
  have : Algebra.FinitePresentation ℚ E :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale ℚ E := .mk
  have : Algebra.Smooth ℚ P.A :=
    .comp ℚ E P.A
  let v (_ : Unit) := x
  have c : (algebraMap ℚ P.A).FormalCoord v := by
    rw [RingHom.formalCoord_iff]
    refine ⟨inferInstance, Finsupp.lsingle () ∘ₗ (h.unit⁻¹.val • P.dx.coord i), fun | () => ?_⟩
    exact congrArg (Finsupp.single ()) (Units.inv_mul h.unit)
  let f := MvPolynomial.eval₂Hom (algebraMap ℚ P.A) v
  let g := (MvPolynomial.uniqueAlgEquiv ℚ Unit).symm
  have e : eval₂RingHom (algebraMap ℚ P.A) x = f.comp g.toAlgHom.toRingHom := by
    apply ringHom_ext' (Subsingleton.elim ..)
    have gx : g X = MvPolynomial.X () := by apply g.eq_symm_apply.mp; simp [g]
    rw [coe_eval₂RingHom,eval₂_X]
    change _ = f (g X)
    rw [gx]
    exact (MvPolynomial.eval₂Hom_X' _ v ()).symm
  rw [e]
  apply (RingHom.Smooth.of_bijective (f := g.toAlgHom.toRingHom) g.bijective).comp
  exact c.smooth_eval₂ (RingHom.finitePresentation_algebraMap.mpr inferInstance)
