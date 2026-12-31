module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Packet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.MarketPrices
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-!
# Steering certify Link

A steering budget condition: compare two template cuts after negative
score increments offsetting the levy. Use this for a Link under a bound
on one amplified score price (a single test in the Δ-subgradient
condition).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison

open PF Meters Filter
open scoped RealInnerProductSpace ENNReal Topology
open Real (exp log)


variable {N X Y : Type} [Finite X] [Finite Y] {B : Samples N}

/-- The score levy on observable `π` is R*y for purposes of comparison. -/
structure Steer (M : PF.Market B) (R : ℝ) (P Q : ℝ → B.Pack X)
    (π : X → Y) (y : Y → ℝ) (c : ℝ) : Prop where
  left : M.Dil P
  right : M.Dil Q
  base (t) : P t * B.record 0 π = P t
  compare (E : Finset Nat.Primes) (γ : Nat.Primes → ℝ) : E.Nonempty →
    (∀ p ∈ E, 0 ≤ γ p) → ∑ p ∈ E, γ p = R →
      M.Compare E
        (fun δ => P (R / E.card) * B.score 0 π (fun w => -δ * (R * y w)))
        (B.mix fun p => Q (γ p)) c

namespace Steer
open PF.Market

variable [VerticalSystem] [Nontrivial N] {M : PF.Market B} [M.Law]
  {P Q : ℝ → B.Pack X} {π : X → Y} {y : Y → ℝ} {R c : ℝ}

lemma attach {Z : Type} [Finite Z] {P' Q' : ℝ → B.Pack Z}
    (h : Steer M R P Q π y c) (f : Z → X) (hc : M.Compatible R P' Q') :
    Steer M R (fun t => P' t * B.pull f (P t)) (fun t => Q' t * B.pull f (Q t))
      (π ∘ f) y c where
  left := hc.left.mul (h.left.pull f)
  right := hc.right.mul (h.right.pull f)
  base t := by
    rw [mul_assoc]
    simpa [Samples.record, Function.comp_def] using congrArg
      (fun x => P' t * B.pull f x) (h.base t)
  compare E γ he hg hs := by
    simpa [mul_assoc, Function.comp_def] using!
      (hc.compare E γ he hg hs).mul ((h.compare E γ he hg hs).pull f)

variable {g : Show}

lemma boost_dil (M : PF.Market B) [M.Law] (a : Apt N) (π : X → Y) (y : Y → ℝ) :
    M.Dil (fun t => B.score 0 π (t • y)) := by
  simpa using! M.dil_score a 0 π y

omit [VerticalSystem] [Nontrivial N] in
private lemma stats {m b R A U Δ d : ℝ} (hm : 0 ≤ m) (hmb : m * b = R)
    {x y : EReal} (hs : (b : EReal) * x + (b*d : ℝ) ≤ (b : EReal) * y + (b*Δ : ℝ))
    (hl : (A : EReal) ≤ (R : EReal) * x)
    (hu : (R : EReal) * y ≤ (U : EReal)) :
    A + R*d ≤ U + R*Δ := by
  have hm' := EReal.coe_nonneg.mpr hm
  replace hs := mul_le_mul_of_nonneg_left hs hm'
  simp only [EReal.coe_mul, EReal.left_distrib_of_nonneg_of_ne_top hm' (EReal.coe_ne_top _),
    ← mul_assoc] at hs
  rw [← EReal.coe_mul, hmb] at hs
  rw [← EReal.coe_le_coe_iff]
  push_cast
  exact (add_le_add_left hl _).trans (hs.trans (add_le_add_left hu _))

/-- Test the statistical budget with amplified scores. -/
lemma link (h : Steer M g.R P Q π y c) (a : Apt N)
    {R' : ℝ → B.Pack X} (hr : M.Dil R') (Δ : ℝ)
    {u : Y → ℝ} {θ : ℝ} (hθ : 0 ≤ θ) (hy : θ • u = y)
    {A U : ℝ} (hl : (A : EReal) ≤ (g.R : EReal) * B.price (P 1 * R' 1))
    (hu : (g.R : EReal) * B.price (P 1 * B.score 0 π u * R' 1) ≤ (U : EReal)) :
    M.Link g.E P Q R' Δ (c + θ * (U - A + g.R * Δ)) where
  left := h.left
  right := h.right
  certified E he hee := by
    let b := g.R / E.card
    have ne : (0:ℝ) < E.card := Nat.cast_pos.mpr (Finset.card_pos.mpr (he.mono hee))
    have hb : 0 < b := div_pos g.R_pos ne
    have reg v : M.Regular (P b * B.score 0 π v) := by
      simpa using (h.left.regular hb.le).mul (M.regular_score a 0 π v)
    refine ⟨Y → ℝ, inferInstance, inferInstance, fun v => P b * B.score 0 π v,
      h.base b, ?_, fun _ => .of_forall fun _ => reg _, ?_⟩
    · intro w v
      simpa using (B.blend_const w (P b)).mul
        (B.blend_score w a π (v := fun _ => 0) (v' := 0) (s := v) ((w.bary_const _).symm) rfl)
    intro _ l hs ε hε
    have stat := hs.stat (b • u) (reg _)
    rw [← Show.R, show P b * B.score 0 π 0 = P b from h.base b,
      (h.left.mul hr).homogeneous hb,
      ((h.left.mul (boost_dil M a π u)).mul hr).homogeneous hb,
      one_smul, l.map_smul, smul_eq_mul] at stat
    have bound := stats ne.le (mul_div_cancel₀ g.R ne.ne') stat hl hu
    refine ⟨(-g.R) • y, ?_⟩
    apply (h.compare E (flag g.E) (he.mono hee)
      (fun _ _ => flag_nn ..) (sum_flag hee)).mono _ (fun _ _ => le_rfl)
    · rw [← hy, l.map_smul, l.map_smul]
      simp only [smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left bound hθ]
    · refine .of_forall fun δ => ?_
      exact congrArg (fun f => P b * B.score 0 π f) (by funext w; simp)
end Steer

end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
