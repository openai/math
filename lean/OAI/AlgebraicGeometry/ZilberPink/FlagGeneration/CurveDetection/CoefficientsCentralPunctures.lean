module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsExtraPuncture
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LineLimits
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsNormalParameter
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Meridian
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsVerticalLoops

/-!
# Puncture tests for central coefficient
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

open LogLattice Polynomial Groups Filter

lemma CoefficientFactors.center_test (C : CoefficientFactors A n N) (p : P.H.Pt) :
    Test D.out C.center D.full.poly 0 p where
  clean _ r _ _ := C.puncture r
  other z hz ho a M m e := by
    change ev p z D.out.poly = 0 at hz
    change ev p z D.full.poly ≠ 0 at ho
    rw [D.poly,map_mul,ev_X,mul_eq_zero,or_iff_left ho] at hz
    simp only [hz,zero_add] at e
    obtain ⟨_,_,_,h,_⟩ :=
      meridian_split (V := C.first.toArithmeticSystem) (W := C.second.toArithmeticSystem) m
    exact polylog_tensor
      (D.polylog (L := C.first) (A.arrow.gentle C.gentle) e m.cont)
      (ordinary_pass (pass A.pureOut) C.clean.good h
        ((A.pure.pt.continuous.tendsto _).comp (D.over_zero e))).2
  infinity a M m e := by
    obtain ⟨_,_,g,h,rfl⟩ :=
      meridian_split (V := C.first.toArithmeticSystem) (W := C.second.toArithmeticSystem) m
    obtain ⟨rfl,t⟩ := ordinary_pass (pass A.main) C.good g
      ((A.main_far p).comp (D.over_infty e))
    obtain ⟨rfl,s⟩ := ordinary_pass (pass A.pureOut) C.clean.good h
      ((A.pure_far p).comp (D.over_infty e))
    refine ⟨map_one glTens,(polylog_tensor t s).congr (.of_forall fun z => ?_)⟩
    have i : gradeUnit (0 : n × Fin N → ℤ) (qUnit z)⁻¹ = 1 := by
      apply Units.ext
      rw [gradeUnit_val,Units.val_one]
      simp
    dsimp only
    rw [i,mul_one]; rfl
