module
public import OAI.NumberTheory.HeckeWeil.T.Norm.Mass

/-!
# Log weights, subadditivity and mixed norms

A useful duality: soft-max at width s ≤ c iff the entries
are bounded by c + s log pᵢ for some subprobability weights p.
Includes s = 0 with conventions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.ExtendedRiemannHypothesis (soft expBot scaleBot)
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y] {s t : ℝ}

lemma scale_add (s t : ℝ) (x : WithBot ℝ) :
    scaleBot (s + t) x = scaleBot s x + scaleBot t x := by
  induction x <;> simp [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, add_mul]

/-- Log subprobability. -/
def Budget (p : X → WithBot ℝ) : Prop := ∑ x, expBot (p x) ≤ 1

lemma Budget.nonpos {p : X → WithBot ℝ} (h : Budget p) (x) : p x ≤ 0 := by
  rw [← OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_le_expBot, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_zero]
  exact le_trans (Finset.single_le_sum (f := fun x => expBot (p x))
    (fun _ _ => OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg _) (Finset.mem_univ x)) h

lemma budget_uniform : Budget (fun _ : X => ↑(- Real.log (Fintype.card X))) := by
  rcases isEmpty_or_nonempty X with h | h
  · simp [Budget]
  unfold Budget
  have hc : (0 : ℝ) < Fintype.card X := by positivity
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_coe, Real.exp_neg,
    Real.exp_log hc, mul_inv_cancel₀ hc.ne']

lemma Budget.cost {p : X → WithBot ℝ} (hp : Budget p) (hs : 0 ≤ s) :
    soft s (fun x => scaleBot s (p x)) ≤ 0 := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
    exact Finset.sup_le fun x _ =>
      (OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_mono le_rfl (hp.nonpos x)).trans (OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_zero _).le
  rw [← OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_le_scaleBot (inv_pos.mpr hs), OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_zero,
    ← OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_le_expBot, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_soft hs.ne', OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_zero]
  simpa only [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot, inv_mul_cancel₀ hs.ne', OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_one]

lemma soft_budget (hs : 0 ≤ s) (f : X → WithBot ℝ) :
    ∃ p, Budget p ∧ ∀ x, f x ≤ soft s f + scaleBot s (p x) := by
  rcases hs.eq_or_lt with rfl | hs
  · refine ⟨_, budget_uniform, fun x => ?_⟩
    rw [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, zero_mul, WithBot.coe_zero, add_zero]
    exact OAI.NumberTheory.ExtendedRiemannHypothesis.le_soft le_rfl _ _
  cases h : soft s f with
  | bot =>
    exact ⟨_, budget_uniform, fun x => by rw [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_eq_bot.mp h x]; exact bot_le⟩
  | coe a =>
    refine ⟨fun x => scaleBot s⁻¹ (f x + ↑(-a)), ?_, fun x => ?_⟩
    · unfold Budget
      rw [← OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_soft hs.ne', OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const, h, ← WithBot.coe_add,
        add_neg_cancel, WithBot.coe_zero, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_zero, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_zero]
    · rw [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot, mul_inv_cancel₀ hs.ne', OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_one, add_comm,
        add_assoc, ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero, add_zero]

lemma Budget.bound {p f : X → WithBot ℝ} (hp : Budget p) (hs : 0 ≤ s) {c}
    (h : ∀ x, f x ≤ c + scaleBot s (p x)) :
    soft s f ≤ c := by
  refine (OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono hs h).trans ?_
  rw [soft_const_add]
  exact add_le_of_nonpos_right (hp.cost hs)

lemma scale_antitone {x : WithBot ℝ} (hx : x ≤ 0) (h : s ≤ t) :
    scaleBot t x ≤ scaleBot s x := by
  induction x with
  | bot => exact le_rfl
  | coe x => exact WithBot.coe_le_coe.mpr (mul_le_mul_of_nonpos_right h (WithBot.coe_le_coe.mp hx))

lemma soft_mono_width (hs : 0 ≤ s) (h : s ≤ t) (f : X → WithBot ℝ) :
    soft s f ≤ soft t f := by
  obtain ⟨p, hp, hf⟩ := soft_budget (hs.trans h) f
  exact hp.bound hs fun x =>
    (hf x).trans (by gcongr; exact scale_antitone (hp.nonpos x) h)

lemma expBot_combo (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s + t = 1) (x y : WithBot ℝ) :
    expBot (scaleBot s x + scaleBot t y) ≤ s * expBot x + t * expBot y := by
  have hn := add_nonneg (mul_nonneg hs (OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg x)) (mul_nonneg ht (OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg y))
  cases x with
  | bot => rw [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_bot, WithBot.bot_add]; exact hn
  | coe x =>
    cases y with
    | bot => rw [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_bot, WithBot.add_bot]; exact hn
    | coe y => exact convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) hs ht h

lemma Budget.combo {p q : X → WithBot ℝ} (hp : Budget p) (hq : Budget q)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s + t = 1) :
    Budget (fun x => scaleBot s (p x) + scaleBot t (q x)) := by
  unfold Budget
  refine (Finset.sum_le_sum fun x _ => expBot_combo hs ht h (p x) (q x)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact (add_le_add (mul_le_of_le_one_right hs hp) (mul_le_of_le_one_right ht hq)).trans h.le

lemma soft_subadditive (hs : 0 ≤ s) (ht : 0 ≤ t) (f g : X → WithBot ℝ) :
    soft (s + t) (fun x => f x + g x) ≤ soft s f + soft t g := by
  have h := add_nonneg hs ht
  rcases h.eq_or_lt with hz | hpos
  · rw [← hz, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
    exact Finset.sup_le fun x _ => add_le_add (OAI.NumberTheory.ExtendedRiemannHypothesis.le_soft hs _ _) (OAI.NumberTheory.ExtendedRiemannHypothesis.le_soft ht _ _)
  obtain ⟨p, hp, hf⟩ := soft_budget hs f
  obtain ⟨q, hq, hg⟩ := soft_budget ht g
  apply (hp.combo hq (div_nonneg hs h) (div_nonneg ht h)
    (by rw [← add_div, div_self hpos.ne'])).bound h
  intro x
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot,
    mul_div_cancel₀ s hpos.ne', mul_div_cancel₀ t hpos.ne', add_add_add_comm]
  exact add_le_add (hf x) (hg x)

lemma soft_mix (hs : 0 ≤ s) (hle : s ≤ t) (f : X → Y → WithBot ℝ) :
    soft s (fun x => soft t (f x)) ≤ soft t (fun y => soft s (fun x => f x y)) := by
  obtain ⟨u, hu, rfl⟩ := exists_nonneg_add_of_le hle
  let c := soft (s + u) (fun y => soft s (fun x => f x y))
  obtain ⟨p, hp, hf⟩ := soft_budget (hs.trans hle) (fun y => soft s (fun x => f x y))
  choose q hq hg using fun y => soft_budget hs (fun x => f x y)
  let a x y := c + scaleBot s (p y) + scaleBot s (q y x)
  calc
    _ ≤ soft s (fun x => soft s (a x)) := by
      refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono hs fun x => ?_
      have h (y) : f x y ≤ a x y + scaleBot u (p y) := by
        dsimp only [a]
        rw [add_right_comm, add_assoc c, ← scale_add]
        exact (hg y x).trans (add_le_add (hf y) le_rfl)
      exact (OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono (hs.trans hle) h).trans ((soft_subadditive hs hu _ _).trans
        (add_le_of_nonpos_right (hp.cost hu)))
    _ ≤ c := by
      rw [soft_comm]
      exact hp.bound hs fun y => (hq y).bound hs fun _ => le_rfl

end OAI.NumberTheory.HeckeWeil.T
