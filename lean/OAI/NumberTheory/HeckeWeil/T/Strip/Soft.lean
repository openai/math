module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Broadcast

/-!
# Conditional direct sum
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft scaleBot)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X I : Type} [Finite X] [Fintype I]
variable {V : View E X} {s : X → ℝ} {u z : Finset E} {a : E} {f : X → I}

/-- A dimension boost attaining equality in soft subadditivity. -/
private lemma boost {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (g : I → WithBot ℝ) :
    ∃ p, soft y p ≤ 0 ∧ soft (x + y) (fun i => g i + p i) = soft x g := by
  cases h : soft x g with
  | bot =>
    exact ⟨fun _ => ⊥, by simp, by simp⟩
  | coe r =>
    let p i := scaleBot x⁻¹ (g i + ↑(-r))
    have norm (w : ℝ) (hw : 0 < w) : soft w (fun i => scaleBot w (p i)) = 0 := by
      apply le_antisymm
      all_goals
        rw [← OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_le_scaleBot (inv_pos.mpr hw), ← OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_le_expBot, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_zero,
          OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_soft hw.ne']
        simp only [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot, inv_mul_cancel₀ hw.ne', OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_one]
        unfold p
        rw [← OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_soft hx.ne', OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const, h, ← WithBot.coe_add]
        simp
    refine ⟨_, (norm y hy).le, ?_⟩
    rw [show (r : WithBot ℝ) = soft (x + y) (fun i => scaleBot (x + y) (p i)) + ↑r
      by rw [norm _ (add_pos hx hy), zero_add], ← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
    refine soft_congr fun i => ?_
    rw [scale_add, add_right_comm (scaleBot x _)]
    unfold p
    rw [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot x, mul_inv_cancel₀ hx.ne', OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_one,
      add_assoc (g i) (↑(-r)), ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero, add_zero]

/-- A tag distinguished on part of a configuration earns the width *difference*. -/
lemma lots_conditional (hs : V.Score s) (supp : V.supp ⊆ u)
    (sub : z ⊆ u) (ha : a ∈ z) (kn : V.Has a f)
    (out : ∀ b ∈ u, b ∉ z → V.Has b f)
    {w : ℝ} (hw : 0 < w) (hz : 0 < width z + C.c) (h : w + width z ≤ width u)
    (T : X → K) :
    soft w (P.lots V s T f) ≤ P.score V s T := by
  obtain ⟨p, hp, eq⟩ := boost hw hz (P.lots V s T f)
  choose B t et using show ∀ i, ∃ b : K, ∃ t : ℝ, C.scalar b + ↑t = p i from by
    intro i
    cases p i with
    | bot => exact ⟨0, 0, by simp⟩
    | coe r => exact ⟨1, r, by simp⟩
  let W := ghzView z I
  have ht : W.Score t := .site a (fun _ _ r => congrArg t (r ha))
  have val : P.score W t B ≤ 0 := by
    rwa [P.ghz_score ⟨a, ha⟩, soft_congr et]
  have hb : Box (V.prod W) {q | f q.1 = q.2} := by
    intro x hx
    obtain ⟨y, e, r⟩ := hx a
    exact (kn r.1).trans (e.trans (r.2 ha).symm)
  refine le_trans ?_ (add_le_of_nonpos_right val)
  rw [← eq, ← P.sc_prod hs ht]
  refine (soft_mono_width (add_pos hw hz).le (show _ ≤ width u + C.c by linarith) _).trans
    (le_trans ?_ (P.sc_box hb _ _))
  rw [P.lots_direct ⟨_, sub ha⟩ _ (hs.prod ht) (f := Prod.snd)]
  · refine le_of_eq (soft_congr fun i => ?_)
    rw [← et i, ← P.sc_single W, lots, ← P.sc_prod hs ht, lots]
    congr 1
    ext ⟨x, j⟩
    by_cases e : j = i <;> simp [e, Set.indicator]
  · intro b hbu x y hx hy r
    by_cases hzb : b ∈ z
    · exact r.2 hzb
    replace hx : f x.1 = x.2 ∧ _ := (without_expected_type mem_of_indicator_ne hx)
    replace hy : f y.1 = y.2 ∧ _ := (without_expected_type mem_of_indicator_ne hy)
    exact hx.1.symm.trans ((out _ hbu hzb r.1).trans hy.1)
  · exact (View.supp_prod ..).trans (Set.union_subset supp
      (fun _ h => sub (View.supp_copies _ _ h)))

end Price

namespace Gibbs

/-- Blend with weights a/d and b/d. -/
def blend (a b d x y : ℝ) := a / d * x + b / d * y

variable {a b d w c : ℝ}

private lemma prob_two (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d) (e : a + b = d) :
    Prob (fun i : Bool => (if i then a else b) / d) := by
  constructor
  · rintro (_ | _)
    · exact div_nonneg hb hd.le
    · exact div_nonneg ha hd.le
  · simp [← add_div, e, hd.ne']

/-- Binary rent lower bound. -/
lemma blend_le_soft (hw : 0 < w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d) (e : a + b = d)
    {x y : ℝ} {f : Bool → WithBot ℝ}
    (left : 0 < a → ↑(c + x + w * (Real.log a - Real.log d)) ≤ f true)
    (right : 0 < b → ↑(c + y + w * (Real.log b - Real.log d)) ≤ f false) :
    ↑(c + blend a b d x y) ≤ soft w f := by
  have norm : a / d + b / d = 1 := by rw [← add_div, e, div_self hd.ne']
  refine le_trans ?_ ((prob_two ha hb hd e).gibbs hw
    (fun i => c + (if i then x else y) + w * Real.log ((if i then a else b) / d)) f ?_)
  · rw [WithBot.coe_le_coe]
    suffices c + blend a b d x y ≤ a / d * (c + x) + b / d * (c + y) by simpa
    unfold blend
    exact le_of_eq (by linear_combination -c * norm)
  · rintro (_ | _) h <;> simp only [ite_true, Bool.false_eq_true, ite_false] at *
    · rw [Real.log_div (div_ne_zero_iff.mp h).1 hd.ne']
      exact right (lt_of_le_of_ne hb (div_ne_zero_iff.mp h).1.symm)
    · rw [Real.log_div (div_ne_zero_iff.mp h).1 hd.ne']
      exact left (lt_of_le_of_ne ha (div_ne_zero_iff.mp h).1.symm)

/-- Binary rent payout with equal surplus. -/
lemma payout (hw : 0 < w) (ha : 0 < a) (hb : 0 < b) (e : a + b = d)
    (f : Bool → WithBot ℝ)
    (left : f true = ↑(c + w * Real.log a))
    (right : f false = ↑(c + w * Real.log b)) :
    soft w f = ↑(c + w * Real.log d) := by
  have sd : 0 < d := e ▸ add_pos ha hb
  have eq : soft w (fun i : Bool => bias w ((if i then a else b) / d)) = 0 := by
    simpa [mix, ← add_div, e, sd.ne'] using (prob_two ha.le hb.le sd e).soft_bias hw (fun _ => 0)
  rw [← zero_add (↑(c + w * Real.log d) : WithBot ℝ), ← eq, ← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  apply soft_congr
  rintro (_ | _) <;>
    simp [left, right, bias, ha.ne', hb.ne', sd.ne', Real.log_div ha.ne' sd.ne',
      Real.log_div hb.ne' sd.ne',
      -WithBot.coe_mul, ← WithBot.coe_add] <;> ring

end Gibbs

end OAI.NumberTheory.HeckeWeil.T
