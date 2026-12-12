module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ChainRule
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PolynomialDerivation
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PuncturedLine

/-!
# Derivations on a punctured line
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Plain

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems KaehlerDifferential Module
open scoped Polynomial

variable {E : IntermediateField ℚ ℂ} {ι : Type} [FiniteDimensional ℚ E] (P : Plain E ι)

def lineD : Option ι → Derivation ℚ P.A[X] P.A[X]
  | none => Polynomial.derivative'.restrictScalars ℚ
  | some i => polyD (P.partialD i)

theorem lineD_none (p) : P.lineD none p = Polynomial.derivative p := rfl

theorem lineD_some (i) : P.lineD (some i) = polyD (P.partialD i) := rfl

theorem lineD_X [DecidableEq ι] (a) :
    P.lineD a .X = if none = a then 1 else 0 := by
  cases a <;> simp [lineD_none,lineD_some,polyD_X]

variable [Finite ι]

theorem lineD_comm (a b) (p) :
    P.lineD a (P.lineD b p) = P.lineD b (P.lineD a p) := by
  cases a <;> cases b <;> simp [lineD_none,lineD_some,derivative_polyD]
  ext
  simp only [coeff_polyD]
  exact P.partialD_comm ..

variable {P}

lemma Shrinks.lineD_map {Q : Plain E ι} (h : Q.Shrinks P) (a) (p : P.A[X]) :
    Q.lineD a (p.map h.incl.ψ) = (P.lineD a p).map h.incl.ψ := by
  cases a
  · exact Polynomial.derivative_map ..
  · exact polyD_map _ _ (h.partial_incl _) _

namespace Strip

variable (B : Strip P)

theorem partialD_z [DecidableEq ι] (a) :
    B.total.partialD a B.z = if none = a then 1 else 0 :=
  B.total.partialD_X a _

theorem none_base_forms (w) : B.total.dx.coord none (forms B.base.ψ w) = 0 := by
  classical
  let := Fintype.ofFinite ι
  rw [P.pull_form]
  simp_rw [B.base_X,← dx_apply,coord_dx]
  simp

theorem some_base_forms (i w) : B.total.dx.coord (some i) (forms B.base.ψ w) = B.base.ψ (P.dx.coord i w) := by
  classical
  let := Fintype.ofFinite ι
  rw [P.pull_form]
  simp_rw [B.base_X,← dx_apply,coord_dx]
  simp

theorem none_base (x) : B.total.partialD none (B.base.ψ x) = 0 := by
  rw [← coord_D,← forms_D,none_base_forms]

theorem some_base (i x) : B.total.partialD (some i) (B.base.ψ x) = B.base.ψ (P.partialD i x) := by
  rw [← coord_D,← forms_D,some_base_forms,coord_D]

theorem partial_ringMap (a) (p : P.A[X]) :
    B.total.partialD a (B.ringMap p) = B.ringMap (P.lineD a p) := by
  classical
  have xeq : B.total.partialD a (B.ringMap .X) = B.ringMap (P.lineD a .X) := by
    rw [ringMap_X,lineD_X,partialD_z]
    split <;> simp
  induction p using Polynomial.induction_on with
  | C x =>
    rw [ringMap_C]
    cases a <;> simp [lineD_none,lineD_some,polyD_C,ringMap_C]
    · exact B.none_base _
    · exact B.some_base ..
  | add p q ip iq => simp only [map_add,ip,iq]
  | monomial n x ih =>
    rw [pow_succ,← mul_assoc,map_mul,Derivation.leibniz,Derivation.leibniz]
    rw [ih,xeq]
    simp only [map_add,smul_eq_mul,map_mul B.ringMap]
