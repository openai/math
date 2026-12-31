module

public import OAI.NumberTheory.Langlands.LMS.Defs
public import OAI.Probability.Langlands.DyadicConv
import Mathlib.Tactic.LinearCombination

/-!
# Extremal principle for dyadic law sequences

A linear inequality on moments of dyadic convolution powers of bounded
laws also holds for the dyadic displacement sequence of any two points in
any system (at most quadratic growth tests). A variant of the KM/evaluation
arguments, enough for e.g. tightness and exponential truncation.

See Paper 1 and Paper 7 wave-gaussian G7.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C]

def Row.dyadic (A : Row C) : ℕ → Row C
  | 0 => A
  | k+1 => A.dyadic k * A.dyadic k

namespace LMS

open Probability.Langlands

variable {t : Bool} (S : LMS C t) {A : Row C}

def dyadic (x : S A) : (k : ℕ) → S (A.dyadic k)
  | 0 => x
  | k+1 => S.mul (dyadic x k) (dyadic x k)

def dyadicDisp (x y : S A) (k : ℕ) : Measure ℝ :=
  displacement (S.dyadic x k) (S.dyadic y k)

@[simp] theorem dyadicDisp_zero (x y : S A) : S.dyadicDisp x y 0 = displacement x y := rfl

theorem dyadicDisp_one (x y : S A) :
    S.dyadicDisp x y 1 = displacement (S.mul x x) (S.mul y y) := rfl


/-- An affine expression in moments of a law sequence. -/
inductive MomentExpr : ((ℕ → Measure ℝ) → ℝ) → Prop where
  | integral (k : ℕ) (f : ℝ → ℝ) (hf : Continuous f)
      (hg : ∃ c : ℝ, ∀ x, |f x| ≤ c * (1 + x ^ 2)) :
      MomentExpr (fun m => ∫ x, f x ∂(m k))
  | const (a : ℝ) : MomentExpr (fun _ => a)
  | add {F G} : MomentExpr F → MomentExpr G → MomentExpr (fun m => F m + G m)
  | sub {F G} : MomentExpr F → MomentExpr G → MomentExpr (fun m => F m - G m)
  | mul (a : ℝ) {F} : MomentExpr F → MomentExpr (fun m => a * F m)

class DyadicKMAPI : Prop where
  dyadic_km {C : Ac.{u}} [Tensor C] [Rows C] (S : LMS C) {A} (x y : S A)
      {F : (ℕ → Measure ℝ) → ℝ} {b : ℝ} (hF : MomentExpr F)
      (h : ∀ μ : Measure ℝ, IsProbabilityMeasure μ → (∃ r, ∀ᵐ x ∂μ, |x| ≤ r) →
        F (dyadicConv μ) ≤ b) :
    F (S.dyadicDisp x y) ≤ b

variable [DyadicKMAPI.{u}] (S : LMS C)

theorem dyadic_km_le (x y : S A)
    {F G : (ℕ → Measure ℝ) → ℝ} (hF : MomentExpr F) (hG : MomentExpr G)
    (h : ∀ μ : Measure ℝ, IsProbabilityMeasure μ → (∃ r, ∀ᵐ x ∂μ, |x| ≤ r) →
      F (dyadicConv μ) ≤ G (dyadicConv μ)) :
    F (S.dyadicDisp x y) ≤ G (S.dyadicDisp x y) :=
  sub_nonpos.mp <| DyadicKMAPI.dyadic_km S x y (hF.sub hG)
    (fun μ hp hb => sub_nonpos.mpr (h μ hp hb))

theorem dyadic_km_sq (x y : S A)
    {F G : (ℕ → Measure ℝ) → ℝ} (hF : MomentExpr F) (hG : MomentExpr G)
    (h : ∀ μ : Measure ℝ, IsProbabilityMeasure μ → (∃ r, ∀ᵐ x ∂μ, |x| ≤ r) →
      F (dyadicConv μ) ^ 2 ≤ G (dyadicConv μ)) :
    F (S.dyadicDisp x y) ^ 2 ≤ G (S.dyadicDisp x y) := by
  let a := F (S.dyadicDisp x y)
  have h' := S.dyadic_km_le x y (hF.mul (2*a)) (hG.add (.const (a^2)))
    (fun μ hp hb => by linear_combination h μ hp hb + sq_nonneg (F (dyadicConv μ) - a))
  unfold a at h'
  linear_combination h'

end LMS
end OAI.NumberTheory.Langlands
