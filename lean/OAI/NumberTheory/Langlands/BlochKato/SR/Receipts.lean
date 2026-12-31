module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Shot.Drops
import OAI.NumberTheory.Langlands.Concave.Moreau
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Interpreting the shots

Surplus, axis values, trace. See also Drops (`doubling_eq` etc.).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

section joint
variable (D : Deck) {t : ℝ}

@[expose] public def Deck.total : Concave D.X :=
  D.d.h.add D.d.v D.d.nonempty

lemma rescale (ht : 0 < t) (x : D.X) :
    (D.d.mix t t).M 1 x = t * D.total.M t x ∧
    (D.d.mix t t).prox 1 x = D.total.prox t x := by
  have key (y) :
      D.d.mix t t y - dist x y ^ 2 / (2*1) =
      t * (D.total y - dist x y ^ 2 / (2*t)) := by
    rw [D.d.mix_apply ht ht]
    change _ = t * (D.d.h y + D.d.v y - _)
    field_simp
  have roof : (D.d.mix t t).M 1 x ≤ t * D.total.M t x := by
    apply Concave.M_le
    intro y hy
    rw [key]
    exact mul_le_mul_of_nonneg_left (D.total.le_M ht x hy) ht.le
  rw [D.total.M_eq ht, ← key] at roof ⊢
  exact ⟨roof.antisymm ((D.d.mix t t).le_M zero_lt_one x (D.total.prox_mem ht x)),
    (D.d.mix t t).prox_eq zero_lt_one x (D.total.prox_mem ht x) roof⟩

public theorem Deck.surplus_formula (ht : 0 < t) (x : D.X) :
    D.S t t x = (D.total.M t x - D.d.h.M t x - D.d.v.M t x) / t := by
  rw [Deck.S, DegreePair.surplus,(rescale D ht x).1]
  field_simp

end joint

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι} {K : ℝ}

public theorem Shot.joint_prox (z : Shot R K) (x : z.p.D.X) :
    (z.st x).z = z.p.D.total.prox z.t x :=
  (rescale _ z.ht x).2

open _root_.MeasureTheory Set

@[expose] public def GoodAlong (B : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ᵐ x : ℝ, x ∈ Icc (-B) 0 → DifferentiableAt ℝ f x) ∧
    IntervalIntegrable (fun x => θ x * deriv f x) volume (-B) 0

lemma ac {f : ℝ → ℝ} (hf : LocallyLipschitz f) {a b : ℝ} :
    AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨_,h⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc (a := a) (b := b))
  exact h.absolutelyContinuousOnInterval

lemma bill {B : ℝ} (hB : 1 ≤ B) {f : ℝ → ℝ}
    (h : ConvexOn ℝ univ f) (hz : f (-B) = 0) :
    GoodAlong B f ∧ arθ B (deriv f) = tip f := by
  have acf := fun (a b : ℝ) => ac (a:=a) (b:=b) h.locallyLipschitz
  have hi (a b) : IntervalIntegrable (fun x => θ x * deriv f x) volume a b :=
    (acf ..).intervalIntegrable_deriv.continuousOn_mul continuous_θ.continuousOn
  refine ⟨⟨?_,hi ..⟩,?_⟩
  · simpa only [uIcc_of_le (show -B ≤ 0 by linarith)] using (acf (-B) 0).ae_differentiableAt
  have l : (∫ x in -B..(-1), θ x * deriv f x) = f (-1) := by
    calc
      _ = ∫ x in -B..(-1), deriv f x := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (neg_le_neg hB)]
        intro x hx
        simp [θ_left hx.2]
      _ = _ := by rw [(acf ..).integral_deriv_eq_sub,hz,sub_zero]
  have r : (∫ x in (-1:ℝ)..0, θ x * deriv f x) =
      ∫ x in (-1:ℝ)..0, x^8 * deriv f x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)]
    intro x hx
    simp [θ_right hx]
  have g : AbsolutelyContinuousOnInterval (fun x : ℝ => x^8) (-1) 0 :=
    ac (ContDiff.locallyLipschitz (𝕂 := ℝ) (by fun_prop))
  rw [arθ, ← intervalIntegral.integral_add_adjacent_intervals (hi (-B) (-1)) (hi (-1) 0),
    l,r, g.integral_mul_deriv_eq_deriv_mul (acf ..), tip]
  norm_num [deriv_pow_field,neg_mul,intervalIntegral.integral_neg]
  ring

public theorem Shot.trace_formula [Nonempty ι] (z : Shot R K) :
    GoodAlong z.B z.H ∧ GoodAlong z.B z.V ∧
    z.trace = 2 * (arθ z.B (deriv z.H) + arθ z.B (deriv z.V)) := by
  have v : ConvexOn ℝ univ z.V := z.V_eq.symm ▸ z.flip.convex_H
  obtain ⟨a,b⟩ := bill z.one_le z.convex_H z.H_left
  obtain ⟨c,d⟩ := bill z.one_le v z.V_left
  exact ⟨a,c,by rw [b,d,z.trace_eq]⟩

end OAI.NumberTheory.Langlands.BlochKato.SR
