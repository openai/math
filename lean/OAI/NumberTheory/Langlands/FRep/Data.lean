module

public import OAI.NumberTheory.Langlands.LFuncBasic
public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.WD.WDArtinDefs
public import OAI.NumberTheory.Langlands.LocalWeil.UpperRam
public import OAI.NumberTheory.Langlands.FRep.Geometry
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# The pure L-function

P8 Hasse–Weil formula, also used for P9.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open _root_.NumberField

variable [PeriodRings] [LocalWDData]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  (X : FRep (QpBar p) (AbsGal F))
  (ι : QpBar p ≃+* ℂ)

/-- Log global conductor (discriminant factor and finite local Artin factors,
assumed finitely supported). -/
def logConductor : ℝ :=
  X.dim * Real.log |(discr F : ℝ)| + ∑ᶠ v, (X.wd v).artin * v.logNorm

/-- Euler data prescribed by Hodge numbers, real-place signs, weight,
actual Euler factors and conductors from WD at each prime. Use for
geometric pure representations of weight w at ι. -/
def pureData (w : ℤ) : EulerData F where
  roots v := (X.wd v).eulerRoots.map ι
  arch v := (X.hodgeShifts ι w v).map Int.cast
  conductor := Real.exp X.logConductor
  conductor_pos := Real.exp_pos _

theorem pureData_roots (w : ℤ) (v : FinPlace F) :
    (X.pureData ι w).roots v = (X.wd v).eulerRoots.map ι := rfl

theorem pureData_arch (w : ℤ) (v : InfinitePlace F) :
    (X.pureData ι w).arch v = (X.hodgeShifts ι w v).map Int.cast := rfl

theorem log_pureData_conductor (w : ℤ) :
    Real.log (X.pureData ι w).conductor = X.logConductor := Real.log_exp _

end OAI.NumberTheory.Langlands.FRep
