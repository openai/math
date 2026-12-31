module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Twisted scalar ODE lemmas

Used by FrameHigh for strong alignment (`periodic_real`, `homog.zero_real`)
and Resonance for frame steering (including `resonant`, allowing constant
forcing of our choice in the periodic case).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Twist

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped ContDiff
open Real (exp)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L a : ℝ} {x y f : ℝ → E}

def solves (a : ℝ) (f x : ℝ → E) := ∀ t, HasDerivAt x (a • x t + f t) t

def homog (a : ℝ) (x : ℝ → E) := ∀ t, HasDerivAt x (a • x t) t

theorem sub (hx : solves a f x) (hy : solves a f y) :
    homog a (fun t => x t - y t) := by
  intro t; simpa [smul_sub] using! (hx t).sub (hy t)

theorem homog.eq (h : homog a x) (t : ℝ) : x t = exp (a*t) • x 0 := by
  have hd (u : ℝ) : HasDerivAt (fun s => exp (-(a*s)) • x s) 0 u := by
    have he := (((hasDerivAt_id' u).const_mul a).neg.exp).smul (h u)
    simpa [smul_smul] using! he
  have e := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t 0
  simpa [smul_smul, ← Real.exp_add] using congrArg (fun y => exp (a*t) • y) e

theorem solves.shift (hx : solves a f x) (T : E →L[ℝ] E) (hf : ∀ t, f (t+L) = T (f t))
    (hl : x L = T (x 0)) (t : ℝ) : x (t+L) = T (x t) := by
  have h₁ : solves a (fun t => f (t+L)) (fun t => x (t+L)) := fun t => by
    exact (hx _).comp_add_const t L
  have h₂ : solves a (fun t => f (t+L)) (fun t => T (x t)) := fun t => by
    have he := T.hasFDerivAt.comp_hasDerivAt t (hx t)
    rw [map_add, map_smul, ← hf] at he; exact he
  simpa [hl, sub_eq_zero] using (sub h₁ h₂).eq t

theorem ivp [CompleteSpace E] (hf : Continuous f) (a : ℝ) :
    ∃ x, solves a f x ∧ x 0 = 0 := by
  let g r := exp (-(a*r)) • f r
  have hg : Continuous g := (((continuous_const.mul continuous_id').neg).rexp).smul hf
  refine ⟨fun t => exp (a*t) • ∫ r in 0..t, g r, fun t => ?_, by simp⟩
  have hd := ((hasDerivAt_id' t).const_mul a).exp.smul
    (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  rw [show exp (a*t) • g t = f t by simp [g, smul_smul, ← Real.exp_add], mul_one,
    mul_comm (exp _) a, add_comm, ← smul_smul] at hd
  exact hd

theorem twist [CompleteSpace E] (hf : Continuous f) (T : E →L[ℝ] E)
    (hs : ∀ t, f (t+L) = T (f t))
    (hp : ∀ b, ∃ c, b + exp (a*L) • c = T c) :
    ∃ x, solves a f x ∧ ∀ t, x (t+L) = T (x t) := by
  obtain ⟨y, hy, h0⟩ := ivp hf a
  obtain ⟨c, hc⟩ := hp (y L)
  let x t := y t + exp (a*t) • c
  have hx : solves a f x := by
    intro t
    have hd := (hy t).add (((hasDerivAt_id' t).const_mul a).exp.smul_const c)
    unfold x
    rw [smul_add, smul_smul, mul_comm a (exp _), add_right_comm]
    simpa only [mul_one] using! hd
  exact ⟨_, hx, hx.shift T hs (by simpa [x, h0] using hc)⟩

theorem solves.smooth (hx : solves a f x) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ x := by
  have hd : Differentiable ℝ x := fun t => (hx t).differentiableAt
  rw [contDiff_infty] at hf ⊢
  intro n
  induction n with
  | zero => simpa using hd.continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨hd, by simp, ?_⟩
    rw [funext (fun t => (hx t).deriv)]
    exact (contDiff_const.smul ih).add (hf n)

theorem periodic_real {f : ℝ → ℝ} (hf : Continuous f) (hs : Function.Periodic f L)
    (hl : L ≠ 0) (ha : a ≠ 0) :
    ∃ x, solves a f x ∧ Function.Periodic x L := by
  refine twist hf (ContinuousLinearMap.id ℝ ℝ) hs (fun b => ?_)
  have he : 1-exp (a*L) ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm ((Real.exp_eq_one_iff _).not.mpr (mul_ne_zero ha hl)))
  refine ⟨b / (1-exp (a*L)), ?_⟩
  rw [smul_eq_mul, ContinuousLinearMap.id_apply, ← eq_sub_iff_add_eq, ← one_sub_mul,
    mul_div_cancel₀ _ he]

theorem homog.zero_real {x : ℝ → ℝ} (hx : homog a x) (hs : x L = x 0)
    (hl : L ≠ 0) (ha : a ≠ 0) (t : ℝ) : x t = 0 := by
  rw [hx.eq L, smul_eq_mul] at hs
  have hz : x 0 = 0 := by
    by_contra h
    have he : exp (a*L) = 1 := mul_right_cancel₀ h (by rwa [one_mul])
    exact mul_ne_zero ha hl ((Real.exp_eq_one_iff _).mp he)
  rw [hx.eq t, hz, smul_zero]

open Steer (SmoothTw)
variable {z : ℂ} {f : ℝ → ℂ}

theorem nonres (hf : SmoothTw L z f) (hne : (exp (a*L) : ℂ) ≠ z) :
    ∃ x, SmoothTw L z x ∧ solves a f x := by
  let T := z • ContinuousLinearMap.id ℝ ℂ
  have hp (b : ℂ) : ∃ c, b + exp (a*L) • c = T c := by
    have he : z - exp (a*L) ≠ 0 := sub_ne_zero.mpr hne.symm
    refine ⟨b / (z-exp (a*L)), ?_⟩
    rw [Complex.real_smul]
    change _ = z * (b / (z-exp (a*L)))
    rw [← eq_sub_iff_add_eq, ← sub_mul, mul_div_cancel₀ _ he]
  obtain ⟨x, hx, hs⟩ := twist hf.cd.continuous T hf.shift hp
  exact ⟨x, ⟨hx.smooth hf.cd, hs⟩, hx⟩

theorem homog.zero {x : ℝ → ℂ} (hx : homog a x) (hs : SmoothTw L z x)
    (hne : (exp (a*L) : ℂ) ≠ z) (t : ℝ) : x t = 0 := by
  have hz : x 0 = 0 := by
    by_contra h
    have he := hs.shift 0
    rw [zero_add, hx.eq L, Complex.real_smul] at he
    exact hne (mul_right_cancel₀ h he)
  rw [hx.eq t, hz, smul_zero]

theorem resonant (hf : SmoothTw L 1 f) (hl : L ≠ 0) :
    ∃ b x, SmoothTw L 1 x ∧ ∀ t, HasDerivAt x (f t + b) t := by
  obtain ⟨y, hy, h0⟩ := ivp hf.cd.continuous 0
  let b := -(L⁻¹ • y L)
  let x t := y t + t • b
  have hd : solves 0 (fun t => f t + b) x := by
    intro t
    simpa using! (hy t).add ((hasDerivAt_id' t).smul_const b)
  have he := hd.shift (L := L) (ContinuousLinearMap.id ℝ ℂ) (by simp [hf.shift])
    (by simp [x, h0, b, hl])
  refine ⟨b, x, ⟨hd.smooth (hf.cd.add contDiff_const), by simpa using he⟩,
    fun t => by simpa using hd t⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Twist
