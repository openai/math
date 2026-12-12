module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsProduct
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MarkedMap
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.BasisChange
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Pullback
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Tensor

/-!
# Three coefficient factors on a punctured line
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

open Tangent

structure CoefficientFactors (A : EvaluationMaps D H) (n : Type) [DecidableEq n] [Fintype n] (N : ℕ) where
  home : Coeff Y.U n
  neat : Coeff (Clean.line E c).H (Fin N)
  bolt : Coeff (LegendreFamily.line E).H (Fin 2)
  good : home.Good
  gentle : Gentle Y.D Y.U Y.edge home
  rich : Rich home.toArithmeticSystem
  wt : home.w = 0
  clean : Clean.Spec neat b
  aux : LegendreFamily.Spec bolt
  large : Fintype.card n < N
  two : ∃ r : ℕ, N = 2^r

def EvaluationMaps.yUnit (_ : EvaluationMaps D H) : D.out.total.Aˣ :=
  ((Plain.unit_hall D.out.total.H (1 + D.out.z)).mpr fun t => by
    rw [map_add,map_one]; exact D.denout_pt t).unit ^ 2

lemma EvaluationMaps.yUnit_val (A : EvaluationMaps D H) : A.yUnit.val = (1 + D.out.z)^2 := by
  rw [yUnit,Units.val_pow_eq_pow_val]; rfl

namespace CoefficientFactors
variable (C : CoefficientFactors A n N)

def first := C.home.pull (pass A.main)
def second := C.neat.pull (pass A.pureOut)
def center := C.first.tensor C.second

def wing (i : Bool) := C.bolt.pull (pass (A.sideOut i))

def side (i : Bool) := (C.wing i).basisChange (LegendreFamily.gauge A.yUnit)

lemma first_good : C.first.Good := C.good.pull _
lemma second_good : C.second.Good := C.clean.good.pull _
lemma center_good : C.center.Good := C.first_good.tensor C.second_good

lemma center_wt : C.center.w = 0 :=
  show C.home.w + C.neat.w = 0 by rw [C.wt,C.clean.weight]; rfl

lemma wing_good (i) : (C.wing i).Good := C.aux.good.pull _

lemma side_good (i) : (C.side i).Good := by
  apply (C.wing_good i).basisChange
  rw [LegendreFamily.gauge,gradeUnit_val]
  exact (ShiftHomog.diagonal ..).ge

lemma side_wt (i) : (C.side i).w = 1 := C.aux.weight
lemma side_grade (i) : (C.side i).grade = ![1,0] := C.aux.grade

end CoefficientFactors

lemma gauge_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Rˣ) :
    GeneralLinearGroup.map f (LegendreFamily.gauge x) = LegendreFamily.gauge (Units.map f x) := by
  apply Units.ext
  change (gradeUnit _ _).val.map f = (gradeUnit _ _).val
  rw [gradeUnit_val,gradeUnit_val,diagonal_map (map_zero _)]
  simp only [← map_zpow]; rfl

def EvaluationMaps.yVal (A : EvaluationMaps D H) (t : D.out.total.H.Mark) : ℂˣ := Units.map (D.out.total.H.eval t) A.yUnit

lemma EvaluationMaps.yVal_val (A : EvaluationMaps D H) (t) :
    (A.yVal t).val = (1 + D.out.total.H.eval t D.out.z)^2 := by
  change (D.out.total.H.eval t) _ = _
  rw [A.yUnit_val,map_pow,map_add,map_one]

lemma CoefficientFactors.side_P (C : CoefficientFactors A n N) (i t) :
    (C.side i).P t = (C.wing i).P t * LegendreFamily.gauge (A.yVal t) := by
  rw [EvaluationMaps.yVal,← gauge_map]
  rfl
