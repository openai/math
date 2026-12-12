module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsFactors
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsNormalParameter
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Specialization
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ScalarQuotient
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.HorizontalComparison

/-!
# A limit quotient for the central coefficient
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CoefficientConstruction

open Transport Coefficients

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {Y : BoundaryPair E ι}

variable {P : Plain E (Option (J ι))} {b c : ℚ}

variable {D : MobiusBoundary P} {H : SeparatedDivisors Y P b c}

variable {A : EvaluationMaps D H} {n : Type} [DecidableEq n] [Fintype n] {N : ℕ}

open Tangent Filter _root_.Topology

variable {S : Hall} {k : Type} [DecidableEq k] [Fintype k]

lemma CoefficientFactors.center_link [Current] (C : CoefficientFactors A n N) (V : Panel 2 S k)
    (j : Hom S P.H) (f : Link Y.edge C.home (A.bay.comp j) V) :
    Nonempty (Link D.edge C.center j V) := by
  suffices t : Nonempty (ScalarLimit D.coast.edge j C.second) from
    t.elim fun T => ⟨(A.arrow.link j f).pre (T.pulse C.first)⟩
  let L : OrdinarySpecialization D.coast (Clean.line E c).H :=
    ⟨A.pure,pass A.pureOut,rfl⟩
  have h {p} (a : D.coast.Wave p) : Clean.coord (L.home a) = b := by
    change (Clean.line E c).H.loc _ _ = _
    rw [← L.home_loc]
    change p ((A.pure.comp D.origin).ψ _) = _
    rw [A.fresh_base,cast_q]
  obtain ⟨Q⟩ := C.clean.quotientAt
  let φ := j.ψ.comp (algebraMap E P.A)
  refine ⟨{
    dR := Q.dR.map φ
    filt := ?_
    β := fun _ a => Q.β _ (h a)
    nonzero := fun _ _ => Q.nonzero _ _
    ar := ?_
    cmp := ?_
    turn := ?_ }⟩
  · intro y hy
    change 0 < C.neat.grade y at hy
    rw [C.clean.grade] at hy
    exact (lt_irrefl _ hy).elim
  · intro s t a b' r
    change (_ : Matrix Unit _ _) * ((C.neat.toArithmeticSystem.pull L.out).tr _ _ _).val = _
    rw [L.up]
    exact Q.ar _ _ _ _ _ L.base A.fresh_base _ _ _ _ _
  · intro s a
    have e : (Q.dR.map φ).map (S.eval s) = Q.dR.map (algebraMap E ℂ) := by
      ext i r
      exact (j.pt (S.loc s)).commutes _
    rw [e, ← Q.cmp _ (h a)]
    exact converges_mul tendsto_const_nhds
      (((Units.continuous_val.comp C.clean.good.cont).tendsto _).comp (L.limit a))
  · intro s a
    change (_ : Matrix Unit _ _) * ((C.neat.toArithmeticSystem.pull L.out).tr _ _ _).val = _
    rw [L.inertia,Units.val_one,Matrix.mul_one]
