module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.IsState.StateDisp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Evaluated displacement laws and simplex API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

open _root_.MeasureTheory

namespace Place

variable {v : R.Place}

def IsState.Tensorizes {f : R.C → ℝ} (hf : v.IsState f) : Prop :=
  ∀ {A B} (x y : v.Lat A) (p q : v.Lat B),
    hf.disp (x.tensor p) (y.tensor q) = (hf.disp x y).conv (hf.disp p q)

end Place

/-- Evaluations are extreme. Extreme states characterized by displacement convolution.
Uniqueness among extreme decompositions. -/
class EvalSimplex : Prop extends EvalExtreme where
  extreme_iff {R : Arith} {v : R.Place} {f : R.C → ℝ} (hf : v.IsState f) :
    v.IsExtremeState f ↔ hf.Tensorizes
  unique {R : Arith} (v : R.Place) {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [T2Space Ω] [CompactSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [μ.Regular] [μ.IsOpenPosMeasure]
    (f : Ω → R.C → ℝ) (cts : Continuous f)
    (extreme : ∀ e, v.IsExtremeState (f e))
    (bary : ∀ X, v.IsLocal X → (∫ e, f e X ∂μ) = v.len X) :
    ∃ g : Ω → v.Eval, Continuous g ∧ MeasurePreserving g μ v.law ∧ ∀ e, (g e).len = f e

namespace Place.Eval

open Probability.Langlands

variable {v : R.Place} (e : v.Eval) {A B : R.Bundle} (x y : v.Lat A)

theorem tensorizes [EvalSimplex] : e.isState.Tensorizes :=
  (EvalSimplex.extreme_iff e.isState).mp (EvalExtreme.isExtreme e)

/-- Displacement measure of y from x at an evaluation (total units). -/
def disp := e.isState.disp x y

instance : IsFiniteMeasure (e.disp x y) := by unfold disp; infer_instance

@[simp] theorem disp_univ : (e.disp x y).real Set.univ = A.rank :=
  e.isState.disp_univ ..

theorem memLp_disp : MemLp id 2 (e.disp x y) := e.isState.memLp_disp ..

theorem integrable_disp : Integrable id (e.disp x y) := e.isState.integrable_disp ..

theorem integral_disp : (∫ t, t ∂(e.disp x y)) = e.value y - e.value x :=
  e.isState.integral_disp ..

theorem call_disp (t : ℝ) :
    callPayoff (e.disp x y) t = e.value y - e.value (BT.shift x t ⊓ y) :=
  e.isState.call_disp ..

theorem disp_eq {μ : Measure ℝ} [IsFiniteMeasure μ] (hi : Integrable id μ)
    (h : ∀ t, callPayoff μ t = e.value y - e.value (BT.shift x t ⊓ y)) :
    e.disp x y = μ :=
  e.isState.disp_eq x y hi h

theorem map_neg_disp : (e.disp x y).map Neg.neg = e.disp y x :=
  e.isState.map_neg_disp ..

theorem ae_disp_le {t : ℝ} (h : y ≤ BT.shift x t) : ∀ᵐ r ∂(e.disp x y), r ≤ t :=
  e.isState.ae_disp_le x y h

theorem le_ae_disp {t : ℝ} (h : BT.shift x t ≤ y) : ∀ᵐ r ∂(e.disp x y), t ≤ r :=
  e.isState.le_ae_disp x y h

theorem ae_disp_nonneg (h : x ≤ y) : ∀ᵐ r ∂(e.disp x y), 0 ≤ r :=
  e.isState.ae_disp_nonneg x y h

theorem continuous_call_disp (t : ℝ) :
    Continuous fun e : v.Eval => callPayoff (e.disp x y) t := by
  simp_rw [call_disp]
  exact (continuous_value y).sub (continuous_value _)

theorem integral_call_disp (t : ℝ) :
    (∫ e : v.Eval, callPayoff (e.disp x y) t ∂v.law) =
      Ranked.rk y - Ranked.rk (BT.shift x t ⊓ y) := by
  simp_rw [call_disp]
  rw [integral_sub (integrable_value y) (integrable_value _), integral_value, integral_value]

theorem disp_tensor [EvalSimplex] (p q : v.Lat B) :
    e.disp (x.tensor p) (y.tensor q) = (e.disp x y).conv (e.disp p q) :=
  e.tensorizes ..

end Place.Eval

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
