module

public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Group.Measure

/-!
# The generalized Hessian

Applies to germs on the Hermitian matrices which are C¹ with Lipschitz
gradient near zero. Take an ultralimit of the second derivative along
a generic filter approaching zero through the PD cone. Average over
relabelings for naturality.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Hess
open Set Topology Filter MeasureTheory
open scoped Classical

variable {D : Type} [Finite D]

/-- C¹ with Lipschitz gradient near zero. -/
structure Reg (f : HMat D → ℝ) : Prop where
  diff : ∀ᶠ Z in 𝓝 0, DifferentiableAt ℝ f Z
  lip : ∃ s ∈ 𝓝 0, ∃ C, LipschitzOnWith C (fderiv ℝ f) s

structure Generic (U : Ultrafilter (HMat D)) : Prop where
  near : (U : Filter (HMat D)) ≤ 𝓝 0
  pd : ∀ᶠ Z in (U : Filter (HMat D)), Z.PosDef
  haar [MeasurableSpace (HMat D)] [BorelSpace (HMat D)]
    (μ : Measure (HMat D)) [μ.IsAddHaarMeasure] : (U : Filter (HMat D)) ≤ ae μ

def choice (D : Type) : Ultrafilter (HMat D) :=
  if h : ∃ U : Ultrafilter (HMat D), Generic U then h.choose else pure 0

def along (f : HMat D → ℝ) (U : Ultrafilter (HMat D)) :
    HMat D →L[ℝ] HMat D →L[ℝ] ℝ :=
  limUnder (U : Filter (HMat D)) (fderiv ℝ (fderiv ℝ f))


def reindex (n : ℕ) (e : D ≃ Fin n) : Ultrafilter (HMat D) :=
  (choice (Fin n)).map (fun Z => Z.select e)

def mean (f : HMat D → ℝ) (n : ℕ) : HMat D →L[ℝ] HMat D →L[ℝ] ℝ :=
  (Nat.card (D ≃ Fin n) : ℝ)⁻¹ • ∑ᶠ e, along f (reindex n e)

/-- The generalized Hessian, at zero. -/
def atZero (f : HMat D → ℝ) : HMat D →L[ℝ] HMat D →L[ℝ] ℝ :=
  mean f (Nat.card D)

end OAI.NumberTheory.BSD.RADCOM.C10.Hess
