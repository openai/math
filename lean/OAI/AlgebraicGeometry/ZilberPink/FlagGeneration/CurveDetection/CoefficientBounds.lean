module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.GrowthBounds
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Pullback
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.SignTwist
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.TateTwist

/-!
# Bounds for a sequence of coefficient systems

The growth claims on placement pull and root are as Moderate.pull
and the end of Good.twist (Coefficients; adapting proof snippets from each).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Coefficients GrowthBounds Groups

variable {H K : Hall}
  {n : ℕ → FI} {V : ∀ m, Coeff H (n m)}

lemma CoefficientBounds.pull (h : CoefficientBounds n V) (f : Pass K H) :
    CoefficientBounds n (fun m => (V m).pull f) where
  card := h.card
  grade := h.grade
  tariff x y e := h.tariff _ _ (f.overlaps e)
  upper p g hg := by
    let q : HodgeMetric.Placement H :=
      { X := p.X
        f := f.lift ∘ p.f
        cont := f.lift.continuous.comp p.cont
        sa := by
          intro a
          simp only [Function.comp_apply,f.eval_lift,RingHom.comp_apply]
          exact p.sa _ }
    exact h.upper q g (by
      intro a
      simp only [q,Function.comp_apply,f.eval_lift,RingHom.comp_apply]
      exact hg _)

lemma CoefficientBounds.plus (h : CoefficientBounds n V) : CoefficientBounds n (fun m => (V m).plus) where
  card := h.card
  tariff := h.tariff
  grade := by
    start_ticket
    intro m
    exact ((h.grade.pay m).fst.sub .fixed).pair (.pi fun i => ((h.grade.pay m).snd.ap i).sub .fixed)
  upper p g hg := by
    start_ticket
    intro m x
    have k := (h.upper p g hg).pay m x
    apply WithinBound.unit
    · apply WithinBound.mat; intro i j
      exact WithinBound.fixed.mul (k.val.entry i j)
    · apply WithinBound.mat; intro i j
      exact WithinBound.fixed.mul (k.unitInv.val.entry i j)

open Sign

lemma CoefficientBounds.twist (h : CoefficientBounds n V) (a : H.Aˣ) :
    CoefficientBounds n (fun m => (V m).twist a) where
  card := h.card
  grade := h.grade
  tariff x y e := by
    start_ticket
    intro m
    rw [Coeff.twist_shift]
    apply WithinBound.mat
    intro i j
    rw [Matrix.smul_apply,zsmul_eq_mul]
    exact WithinBound.fixed.mul (((h.tariff x y e).pay m).entry i j)
  upper p g hg := by
    have r : g.Bound (fun x => root a (p.f x)) :=
      .of_sq ((hg a.val).congr (fun _ => (root_sq ..).symm))
    have ir : g.Bound (fun x => (root a (p.f x))⁻¹) := by
      apply Growth.Bound.of_sq
      refine (hg (a⁻¹).val).congr (fun x => ?_)
      rw [inv_pow, root_sq]
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, Units.inv_mul, map_one]
    start_ticket
    intro m x
    have k := (h.upper p g hg).pay m x
    apply WithinBound.unit
    · apply WithinBound.mat; intro i j
      exact ((bound_paid r).pay m x).mul (k.val.entry i j)
    · apply WithinBound.mat; intro i j
      exact ((bound_paid ir).pay m x).mul (k.unitInv.val.entry i j)
