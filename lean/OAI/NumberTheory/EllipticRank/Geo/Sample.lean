module

public import OAI.NumberTheory.EllipticRank.Geo.Retention
public import OAI.NumberTheory.EllipticRank.Geo.Fraction
public import OAI.NumberTheory.EllipticRank.XTR.Empirical

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

namespace Rise
open scoped Stage Shape Classical
variable {p : Stage} (r : Rise p)

open Finset Apex

variable {n : ℕ}

structure Atlas (p : Stage) (n : ℕ) : Prop where
  fine : Fine p n
  cap : (n : ℝ) ≤ 1/p.e.s^10000

open Real in
private theorem log_card (h : Atlas p n) :
    log (Nat.card (r.Pass × Pad p.e.d n)) ≤ (p.A:ℝ)^47 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,card_pad,
    Nat.cast_mul,Nat.cast_pow]
  rcases Nat.eq_zero_or_pos r.bypass with e|pos
  · simp [e]
  apply (log_le_log (by have := h.fine.pos; positivity)
    (mul_le_mul r.bypass_rule (pow_le_pow_left₀ (by positivity) h.cap _) (by positivity)
      (by grows))).trans
  rw [log_mul (by grows) (by grows), log_pow, Shape.lanes, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  rw [p.s_exp, exp_neg, one_div, inv_pow,inv_inv,log_pow,log_exp]
  have b : r.src.bits ≤ p.e.d :=
    (Nat.sub_le _ _).trans (by unfold Hue.sum; grows)
  norm_num only [Nat.cast_ofNat]
  grows [b,show |log 2| ≤ 3 by grows]

abbrev Suite (p : Stage) := Fin p.tests → Design p

/-- A short list approximating retention probability on the grid, for all bypasses. -/
def Regular (n : ℕ) (S : Suite p) :=
  ∀ (a : r.Pass) (g : Pad p.e.d n),
    |freq (fun t => r.keepX (S t) a (knots 1 g)) -
      freq (fun σ => r.keepX σ a (knots 1 g))| ≤ 1/(p.A:ℝ)^47

open OAI.NumberTheory.RankCircuits.NSA in
/-- Existence by empirical method. -/
theorem regular (h : Atlas p n) : ∃ S, r.Regular n S := by
  let f (v : r.Pass × Pad p.e.d n) σ := yn (r.keepX σ v.1 (knots 1 v.2))
  obtain ⟨S,_,hs⟩ := (FProb.uniform univ univ_nonempty).empirical (n := p.tests) f (by grows)
    (fun i j _ => (abs_of_nonneg (yn_nonneg _)).trans_le ((yn_le_one _).trans (by grows)))
    (r.log_card h) (by grows)
  refine ⟨S,fun a g => ?_⟩
  simpa only [FProb.eval_uniform,freq,expect_eq_sum_div_card,card_univ,Fintype.card_fin]
    using hs (a,g)

def Covered (S : Suite p) (a : r.Pass) (x) :=
  r.beta ≤ freq (fun t => r.keepX (S t) a x)

open scoped BigOperators

/-- Coverage at rate β except for a small fraction. Key: the two
retention bounds leave little room even relative to the gap α-β. -/
theorem uncovered (h : Fine p n) {S} (hs : r.Regular n S) (a) :
    freq (fun g : Pad p.e.d n => ¬ r.Covered S a (knots 1 g)) ≤ 1/(p.A:ℝ)^130 := by
  let : NeZero n := ⟨h.pos.ne'⟩
  let v (g : Pad p.e.d n) := freq (fun σ => r.keepX σ a (knots 1 g))
  have e : r.alpha - 1/(p.A:ℝ)^185 ≤ 𝔼 g, v g := by
    unfold v freq
    rw [expect_comm]
    exact le_expect univ_nonempty fun σ _ => r.x_retention_ge h σ a
  have pos (g) : v g ≤ r.alpha + 1/(p.A:ℝ)^185 := r.shift_retention_le _ _
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1/(p.A:ℝ)^44 by grows)
  rw [freq,mul_expect]
  calc
    _ ≤ 𝔼 g, (r.alpha + 1/(p.A:ℝ)^185 - v g) := by
      apply expect_le_expect
      intro g _
      by_cases c : r.Covered S a (knots 1 g)
      · rw [yn_eq_zero (not_not.mpr c),mul_zero]
        exact sub_nonneg.mpr (pos g)
      rw [yn_eq_one c,mul_one]
      have b : 1/(p.A:ℝ)^44 + 1/(p.A:ℝ)^47 ≤ 1/(p.A:ℝ)^40 := by grows
      cash only [hs a g,c,b,show 0 ≤ 1/(p.A:ℝ)^185 by grows]
        unfold [Covered,beta,v]
    _ ≤ 2*(1/(p.A:ℝ)^185) := by
      rw [expect_sub_distrib,Fintype.expect_const]
      cash only [e]
    _ ≤ _ := by grows

end Rise
end OAI.NumberTheory.EllipticRank.Geo
