module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.BaseRules.Pack
import OAI.NumberTheory.Langlands.Tensor.Scale

/-!
# Witnessed rates in the directed price envelope

Follows the approach of `Tensor.Price.ScoreProof.Rate` for scalars; analogous
supremum arguments adapted from there.
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac IsoA
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C]

open Envelope

variable {H : Type} [Zero H] {p : Price C H} {good : C → Prop}
  {A B X Y : Ports C} {x : Job H A B} {y : Job H X Y}


namespace Price.Raw

variable (hp : p.Raw good)
include hp

lemma reaches_bound (hx : x.Ok good) {c : ℝ} (hc : ∀ i, x.s i ≤ c)
    {b} (hb : x.Reaches p.stripped b) :
    b ≤ x.val p.stripped + ↑c := by
  obtain ⟨P, t, hP, ht, hb⟩ := hb
  refine hb.trans ?_
  by_cases h : ∃ i ∈ P, x.f i ≠ 0
  · obtain ⟨i, hi, h⟩ := h
    exact add_le_add (hp.base.indicator hx hP)
      (WithBot.coe_le_coe.mpr ((ht i hi h).trans (hc i)))
  push Not at h
  have hz : P.indicator x.f = 0 := by
    funext i
    by_cases hi : i ∈ P <;> simp [hi, h]
  simp [Job.mask, Job.val, hz, hp.zero hx.source hx.target]

lemma rate_bound (hx : x.Ok good) {c : ℝ} (hc : ∀ i, x.s i ≤ c) :
    x.val p.stripped + ↑c ∈ upperBounds (x.rates p) := by
  intro b hb
  obtain ⟨r, h, hb⟩ := (x.rates_iff b).mp hb
  apply (cancel_n (Nat.card_pos (α := r.pos))).mp
  rw [smul_add, ← WithBot.coe_nsmul, ← hp.base.pow_val hx r]
  refine hp.reaches_bound (hp.base.pow_ok hx r) ?_ hb
  intro j
  simpa [Job.pow, Job.pack, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc (j i))

lemma upper (hx : x.Ok good) {c : ℝ} (hc : ∀ i, x.s i ≤ c) :
    x.val p.score ≤ x.val p.stripped + ↑c :=
  csSup_le' (hp.rate_bound hx hc)

lemma bdd (hx : x.Ok good) : BddAbove (x.rates p) := by
  obtain ⟨_, h⟩ := (Set.finite_range x.s).bddAbove
  exact ⟨_, hp.rate_bound hx fun i => h (Set.mem_range_self i)⟩

lemma le_score (hx : x.Ok good) {b} (hb : b ∈ x.rates p) : b ≤ x.val p.score :=
  le_csSup (hp.bdd hx) hb

lemma lower (hx : x.Ok good) {r : Shape} [Nonempty r.pos] {b}
    (hb : (x.pow r).Reaches p.stripped b) :
    b ≤ Nat.card r.pos • x.val p.score := by
  let c := (↑((Nat.card r.pos : ℝ)⁻¹) : WithBot ℝ) * b
  have e : Nat.card r.pos • c = b := by
    rw [← Tensor.nat_mul_price, ← WithBot.coe_natCast]
    exact Tensor.mul_inv_price (by exact_mod_cast (Nat.card_pos (α := r.pos)).ne') _
  rw [← e, cancel_n Nat.card_pos]
  exact hp.le_score hx ((x.rates_iff c).mpr ⟨r, inferInstance, by rwa [e]⟩)

lemma score_le_iff (hx : x.Ok good) {c} :
    x.val p.score ≤ c ↔
      ∀ {r : Shape} [Nonempty r.pos] {b}, (x.pow r).Reaches p.stripped b →
        b ≤ Nat.card r.pos • c := by
  constructor
  · intro h r _ b hb
    exact (hp.lower hx hb).trans ((cancel_n Nat.card_pos).mpr h)
  · intro h
    refine csSup_le' (s := x.rates p) ?_
    intro b hb
    obtain ⟨r, hne, hb⟩ := (x.rates_iff b).mp hb
    exact (cancel_n Nat.card_pos).mp (h hb)

lemma lower_base (hx : x.Ok good) {b} (hb : x.Reaches p.stripped b) :
    b ≤ x.val p.score := by
  have m := hp.base.mirror_leaf (x := fun _ => x) hx
  simpa [Shape.pos] using hp.lower hx (r := .leaf) (m.symm.pull hb)

lemma constant (hx : x.Ok good) {c : ℝ} (h : ∀ i, x.s i = c) :
    x.val p.score = x.val p.stripped + ↑c := by
  refine le_antisymm (hp.upper hx fun i => (h i).le) (hp.lower_base hx ?_)
  exact ⟨Set.univ, c, .univ _, fun i _ _ => (h i).ge, by simp [Job.val, Job.mask]⟩

variable {L : Type} [Finite L] {F : Format (H × ℝ) L}

lemma score_unscored {f} (h : Allowed good A B F 0 f) :
    p.score.val A B F 0 f = p.val A B F 0 f :=
  (hp.constant (x := ⟨L,F,0,f⟩) (c := 0) h (fun _ => rfl)).trans (add_zero _)

lemma score_zero (a : A.Good good) (b : B.Good good) {s} (hs : F.LocalSum s) :
    p.score.val A B F s 0 = ⊥ := by
  obtain ⟨c, h⟩ := (Set.finite_range s).bddAbove
  refine le_bot_iff.mp ((hp.upper (x := ⟨L,F,s,0⟩)
    ⟨a,b,hs,fun _ => .zero ..⟩ (fun i => h (Set.mem_range_self i))).trans ?_)
  simp [Job.val, hp.zero a b]

/-- Rates witnessable on arbitrarily large powers, in fact on all multiples. -/
lemma amplify (hx : x.Ok good) {b} (hb : b ∈ x.rates p) :
    ∃ n : ℕ, 0 < n ∧ ∀ k : ℕ, 0 < k → ∃ r : Shape,
      Nat.card r.pos = k * n ∧ (x.pow r).Reaches p.stripped (Nat.card r.pos • b) := by
  obtain ⟨s, h, hs⟩ := (x.rates_iff b).mp hb
  refine ⟨Nat.card s.pos, Nat.card_pos, fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => exact ⟨s, (one_mul _).symm, hs⟩
  | succ k _ ih =>
    obtain ⟨t, ht, ht'⟩ := ih
    have e : Nat.card (t.pair s).pos = Nat.card t.pos + Nat.card s.pos := Nat.card_sum
    refine ⟨t.pair s, by rw [e, ht, Nat.succ_mul], ?_⟩
    rw [e, add_smul]
    have m := hp.base.mirror_pair hx.source hx.target (s := t) (t := s)
      (x := fun _ => x) (fun _ => hx)
    exact m.symm.pull
      (hp.base.tensor_reaches (hp.base.pow_ok hx _) (hp.base.pow_ok hx _) ht' hs)

omit hp [Zero H] in
private lemma upper_add (c : WithBot ℝ) {d : WithBot ℝ}
    (h : ∀ b ∈ x.rates p, b + c ≤ d) :
    x.val p.score + c ≤ d := by
  cases c with
  | bot => simp
  | coe c =>
    have g (z : WithBot ℝ) : z + ↑c ≤ d ↔ z ≤ d + ↑(-c) := by
      rw [← WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := c)) (x := z),
        add_assoc, ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero, add_zero]
    exact (g _).mpr (csSup_le' fun _ hb => (g _).mp (h _ hb))

lemma tensor_lower (hx : x.Ok good) (hy : y.Ok good) :
    x.val p.score + y.val p.score ≤ (x.tensor y).val p.score := by
  refine upper_add _ (fun b hb => ?_)
  rw [add_comm]
  refine upper_add _ (fun c hc => ?_)
  rw [add_comm]
  obtain ⟨m, hm, h⟩ := hp.amplify hx hb
  obtain ⟨n, hn, g⟩ := hp.amplify hy hc
  obtain ⟨r, er, hr⟩ := h n hn
  obtain ⟨s, es, hs⟩ := g m hm
  have hpos : 0 < Nat.card r.pos := er.symm ▸ Nat.mul_pos hn hm
  have : Nonempty r.pos := Nat.card_pos_iff.mp hpos |>.1
  have eq : Nat.card s.pos = Nat.card r.pos := by rw [es, er, mul_comm]
  obtain ⟨e⟩ := Finite.card_eq.mp eq
  refine (cancel_n hpos).mp (hp.lower (x := x.tensor y) (hx.tensor hy) (r := r) ?_)
  rw [smul_add]
  rw [eq] at hs
  exact (hp.base.mirror_tensor hx hy r).symm.pull
    (hp.base.tensor_reaches (hp.base.pow_ok hx _) (hp.base.pow_ok hy _) hr
      ((hp.base.mirror_permute hy e).pull hs))

end Price.Raw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
