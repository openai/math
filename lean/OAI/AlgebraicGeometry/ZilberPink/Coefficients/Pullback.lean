module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Basic

/-!
# Pulling coefficients

Uses/adapts `PeriodBounds.MarkedSystems.Panel`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

variable {H K : Hall} {n : Type} [DecidableEq n] [Fintype n]

lemma Moderate.pull {P : K.Mark → GL n ℂ} (h : Moderate P) (f : Pass H K) :
    Moderate (P ∘ f.lift) := by
  intro X _ _ _ x hc ha g hm
  refine h (f.lift ∘ x) (f.lift.continuous.comp hc) ?_ g ?_
  · intro a
    simp only [Function.comp_apply, f.eval_lift, RingHom.comp_apply]
    exact ha _
  · intro a
    simp only [Function.comp_apply, f.eval_lift, RingHom.comp_apply]
    exact hm _

namespace Coeff

variable (V : Coeff K n)

def pull (f : Pass H K) : Coeff H n where
  toArithmeticSystem := V.toArithmeticSystem.pull f
  w := V.w
  grade := V.grade
  P := V.P ∘ f.lift
  B := V.B
  J := GeneralLinearGroup.map f.ψ V.J
  c := V.c
  omega := V.omega.map (forms f.ψ)

section

variable (f : Pass H K)

lemma pull_toArithmeticSystem : (V.pull f).toArithmeticSystem = V.toArithmeticSystem.pull f := rfl
lemma pull_w : (V.pull f).w = V.w := rfl
lemma pull_grade : (V.pull f).grade = V.grade := rfl
lemma pull_P (s) : (V.pull f).P s = V.P (f.lift s) := rfl
lemma pull_B : (V.pull f).B = V.B := rfl
lemma pull_J : (V.pull f).J = GeneralLinearGroup.map f.ψ V.J := rfl
lemma pull_c : (V.pull f).c = V.c := rfl
lemma pull_omega : (V.pull f).omega = V.omega.map (forms f.ψ) := rfl
lemma pull_flag (s) : (V.pull f).flag s = V.flag (f.lift s) := rfl

end

variable {V}

lemma Good.pull (h : V.Good) (f : Pass H K) : (V.pull f).Good where
  P_eq s t e := h.P_eq _ _ (f.overlaps e)
  anti _ := h.anti _
  sign := h.sign
  pol s := by
    show _ = _ • ((V.J.val.map f.ψ).map _)
    rw [f.eval_matrix]
    exact h.pol _
  integral := h.integral.pull f
  bettiIntegral := h.bettiIntegral.pull f
  fits g i j := by
    have e : (V.pull f).omega.map g.hit = V.omega.map (f.plot g).hit := by
      ext; exact f.hit g _
    rw [e]
    exact h.fits (f.plot g) i j
  griff i j hij := by
    rw [pull_omega, map_apply, h.griff i j hij, map_zero]
  moderate := Moderate.pull h.moderate f

end Coeff
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
