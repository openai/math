module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Board.Sash
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Mileage
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Peg

/-! Paying with a delay gain. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open CMP Studio Real Filter

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

variable (K) in
def coin (x : ℕ) (v : VPlace) (t : ℝ) : Paint K :=
  drip K x (Finsupp.single v t)

/-- Forward estimate. At this layer Credit is just a submonoid. -/
def Can (C : AddSubmonoid (Paint K)) (x y : ℕ) (v : VPlace) (a : ℝ) : Prop :=
  ∃ L, ∀ t, ∀ s, 0 ≤ s → a*t+L ≤ s →
    coin K y v s - coin K x v t ∈ C

lemma Can.deep {C : AddSubmonoid (Paint K)} {x y v a} (h : Can C x y v a)
    {r} (ha : 0 ≤ a) (hr : a*r < 1) (m : ℝ) :
    ∀ᶠ s in atTop, ∀ t, t ≤ r*s → coin K y v s - coin K x v (t+m) ∈ C := by
  obtain ⟨L,b⟩ := h
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop ((a*m+L)/(1-a*r))]
    with s s0 hs
  intro t ht
  apply b _ _ s0
  have := (div_le_iff₀ (sub_pos.mpr hr)).mp hs
  linarith [mul_le_mul_of_nonneg_left ht ha]


lemma coin_add (x : ℕ) (v : VPlace) (t u) :
    coin K x v (t+u) = coin K x v t + coin K x v u := by simp [coin]

lemma coin_neg (x : ℕ) (v : VPlace) (t) :
    coin K x v (-t) = -coin K x v t := by simp [coin]

lemma Can.cheap {C : AddSubmonoid (Paint K)} {x y v a} (h : Can C y x v a)
    (s m : ℝ) :
    ∀ᶠ t in atBot, coin K y v s - coin K x v (t+m) ∈ C := by
  obtain ⟨L,b⟩ := h
  filter_upwards [eventually_le_atBot (-m),eventually_le_atBot (-(a*(-s)+L)-m)]
    with t ht ht'
  have := b (-s) (-(t+m)) (by linarith) (by linarith)
  rwa [coin_neg,coin_neg,neg_sub_neg] at this

lemma tickets_pay (C : AddSubmonoid (Paint K)) {x y} {a r : ℝ} {S}
    (fore : ∀ v ∈ S, Can C x y v a) (back : ∀ v ∈ S, ∃ b, Can C y x v b)
    (ha : 0 ≤ a) (hr : a*r < 1) {m} (hm : Here S m) :
    Tickets S (fun d e =>
      -drip K x e - -drip K y d - drip K x m ∈ C) r := by
  refine ⟨fun v s t => coin K y v s - coin K x v (t+m v) ∈ C, ?_,
    fun v hv => (fore v hv).deep ha hr _,
    fun v hv s => (back v hv).choose_spec.cheap s _⟩
  intro d e hd he h
  rw [neg_sub_neg,sub_sub,←here_sum hd,←here_sum he,←here_sum hm,map_sum,map_sum,map_sum,
    ←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply sum_mem
  intro v hv
  specialize h v hv
  rw [coin_add] at h
  exact h

def rush (b : Board) := 10 * exp (-b.lag)

lemma quick (p : ℕ) : ∀ᶠ b in boards, rush b * (4*p) < 1 := by
  filter_upwards [boards_L (10*(4*p) + 1)] with b h
  unfold rush
  rw [exp_neg,mul_comm (10 : ℝ) _,mul_assoc,inv_mul_lt_iff₀ (exp_pos _)]
  linarith [add_one_le_exp b.lag,show b.lag = b.L-1 from rfl]


lemma can_of_pos {C : AddSubmonoid (Paint K)} {x y v} {a b L : ℝ}
    (ab : a ≤ b)
    (cost : ∀ t s, 0 ≤ t → 0 ≤ s → a*t+L ≤ s →
      coin K y v s - coin K x v t ∈ C)
    (pos : ∀ z t, (z=x ∨ z=y) → 0 ≤ t → coin K z v t ∈ C) : Can C x y v b := by
  refine ⟨L,fun t s hs k => ?_⟩
  rcases le_total 0 t with h|h
  · exact cost t s h hs ((add_le_add (mul_le_mul_of_nonneg_right ab h) le_rfl).trans k)
  · rw [sub_eq_add_neg,←coin_neg]
    exact C.add_mem (pos y s (.inr rfl) hs) (pos x _ (.inl rfl) (neg_nonneg.mpr h))


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
