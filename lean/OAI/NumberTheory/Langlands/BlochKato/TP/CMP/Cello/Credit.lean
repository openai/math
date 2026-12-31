module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Query

/-!
# The strict transport inequalities

A reference-time drop produces room both to admit sending tests
and to redistribute the shared edge. This file proves the numerical
heart of II `TR:strict-cell`. Changes: use chain points indexed
by **positive** layers k+1; get exact sending saturation in a
neighborhood via odd-center pins. The shift inequality thus works
pointwise everywhere on a tiny test. The cost for each leaf is a
uniform cap for its deficit beyond the shifted free profile.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello

variable {D : Deck} {A B C : Pack D} {d e : Dial D} {I J : Finset ℕ} {t : Times}
variable {i : ℕ}

/-! ## Saturation at safe points -/

def Pack.pin (C : Pack D) (I : Finset ℕ) (t : Times) (k : ℕ → ℕ) : Query C I :=
  Vec.of _ (fun i => Node.pin D (C.lag t i) (k i))

lemma Pack.pin_apply (t : Times) (k : ℕ → ℕ) (hi : i ∈ C.leaves I) :
    C.pin I t k i = Node.pin D (C.lag t i) (k i) :=
  Vec.of_apply hi _

def Pack.bill (C : Pack D) (I : Finset ℕ) (k : ℕ → ℕ) : ℝ :=
  ∑ i ∈ C.leaves I, D.σ * (k i + 1)

lemma Pack.fee_pin (C : Pack D) (I : Finset ℕ) (t : Times) (k : ℕ → ℕ) :
    (C.pin I t k).fee = C.bill I k :=
  Finset.sum_congr rfl (fun i hi => by rw [pin_apply _ _ hi, Node.fee, Node.pin_s]; push_cast; rfl)

lemma Pack.bill_mono {k l : ℕ → ℕ} (h : ∀ i ∈ C.leaves I, k i ≤ l i) :
    C.bill I k ≤ C.bill I l :=
  Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
    (add_le_add (Nat.cast_le.mpr (h i hi)) le_rfl) D.σ_pos.le)

structure Dial.Safe (e : Dial D) (C : Pack D) (I : Finset ℕ) (t : Times) : Prop where
  score : C.Score I t (e.low + D.η)
  cap : ∀ i ∈ I, C.lag t i + D.η ≤ e.cap i

lemma Dial.Safe.of_drop (hscore : C.Score I t (e.low + D.η))
    {q : Query A J} (hq : d.X q) (ht : q.Hit t)
    (hij : I ⊆ J) (hd : D.δ / 2 ≤ C.refTime t - A.refTime t)
    (hc : ∀ i, d.cap i ≤ e.cap i + D.η) : e.Safe C I t := by
  refine ⟨hscore, fun i hi => ?_⟩
  have h := (hq.allows ht (hij hi)).2
  unfold Pack.lag at *
  linarith [hc i, D.scales]

namespace Dial.Safe

variable (h : e.Safe C I t)
include h

lemma possible : C.Possible I t :=
  h.score.weaken (by linarith [e.low_lb, D.η_pos])

lemma pin_allows (hi : i ∈ I) (k : ℕ) {x : ℝ}
    (hx : x ∈ (Node.pin D (C.lag t i) k).hull) : e.Allows C i x := by
  obtain ⟨hu,hl⟩ := Node.hull_near Node.pin_close hx
  refine ⟨?_, by linarith [h.cap i hi, D.scales]⟩
  rcases hl with hn|hf
  · exact (h.score.band hi).stable (by rw [abs_le]; constructor <;> linarith [D.scales])
  · refine Pack.band_outside (fun hpack => ?_) hf e.low_le
    linarith [(h.possible.band hi).small le_rfl hpack, D.scales]

lemma pin {k : ℕ → ℕ} (hk : C.bill I k ≤ e.budget) : e.X (C.pin I t k) := by
  refine ⟨h.score.sub, ?_, fun i hi => ?_, by rwa [Pack.fee_pin]⟩
  · have hc := h.cap _ h.score.root
    rw [Pack.lag_root] at hc
    linarith [D.η_pos]
  · rw [Pack.pin_apply _ _ hi]
    exact fun _ hx => h.pin_allows (C.leaves_sub I hi) _ hx

lemma pin_trigger (hb : B < C) (hs : B.Score I t (e.trig + D.η))
    (k : ℕ → ℕ) : e.Trigger B (C.pin I t k) := by
  refine ⟨hb, fun t' ht' => ?_⟩
  have hs' := (h.possible.earlier hb (by linarith [e.trig_lb, D.η_pos])).mpr hs
  refine hs'.perturb (C:=C) (ε:=3*D.σ) (by linarith [D.scales]) (fun i hi => ?_)
  by_cases he : i = C.r
  · rw [he, Pack.lag_root, Pack.lag_root, sub_self, abs_zero]
    linarith [D.σ_pos]
  · have hlag := (h.possible.band (h.score.sub hi)).small le_rfl hi
    have ht := ht' i (Pack.mem_leaves.mpr ⟨he,hi⟩)
    rw [Pack.pin_apply _ _ (Pack.mem_leaves.mpr ⟨he,h.score.sub hi⟩)] at ht
    exact Node.hull_packed Node.pin_close hlag ht

end Dial.Safe

/-! ## Redistribution of credit -/

/-- Allocation for individual deficits, with total leaving slack. -/
structure Dial.Funds (e : Dial D) (I : Finset ℕ) (c : ℕ → ℝ) : Prop where
  small : I ⊆ D.base
  nonneg : ∀ i, 0 ≤ c i
  total : (∑ i ∈ I, c i) + D.n * D.σ ≤ e.budget

namespace Dial.Funds

variable {c : ℕ → ℝ} (h : e.Funds I c)
include h

lemma pair {j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) :
    c i + c j ≤ D.σ * e.level := by
  calc
    _ = ∑ k ∈ ({i,j} : Finset ℕ), c k := (Finset.sum_pair hne).symm
    _ ≤ ∑ k ∈ I, c k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)) (fun k _ _ => h.nonneg k)
    _ ≤ _ := by
      have hn : 1 ≤ (D.n : ℝ) := by linarith [D.many']
      linarith [h.total, e.level_fee_gt, mul_le_mul_of_nonneg_right hn D.σ_pos.le]

/-- If a corner exceeds the budget, split the common edge amongst
directions with enough slack at their immediately preceding layers.
Every positive share corresponds to a noninitial index k i. -/
lemma split (hr : C.r ∈ I) {k : ℕ → ℕ} (hk : e.budget < C.bill I k) :
    ∃ g : ℕ → ℝ, (∀ i, 0 ≤ g i) ∧
      (∑ i ∈ C.leaves I, g i) = 1 ∧
      ∀ i, 0 < g i → 0 < k i ∧ c i + g i * c C.r ≤ D.σ * k i := by
  let u (i : ℕ) := max (D.σ * k i - c i) 0
  let S := ∑ i ∈ C.leaves I, u i
  have hs : c C.r < S := by
    have hu : C.bill I k - ∑ i ∈ C.leaves I, (c i + D.σ) ≤ S := by
      rw [Pack.bill, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum (fun i _ => le_max_of_le_left (by linarith))
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hu
    have hc : ((C.leaves I).card : ℝ) ≤ D.n := by
      exact_mod_cast Finset.card_le_card ((C.leaves_sub _).trans h.small)
    have ht := h.total
    rw [← Finset.add_sum_erase _ _ hr] at ht
    change c C.r + (∑ i ∈ C.leaves I, c i) + _ ≤ _ at ht
    linarith [mul_le_mul_of_nonneg_right hc D.σ_pos.le]
  have hpos : 0 < S := (h.nonneg _).trans_lt hs
  have hn (i : ℕ) : 0 ≤ u i / S := div_nonneg (le_max_right _ _) hpos.le
  refine ⟨fun i => u i / S, hn, ?_, fun i hi => ?_⟩
  · rw [← Finset.sum_div]
    exact div_self hpos.ne'
  have ui : 0 < u i := (div_pos_iff_of_pos_right hpos).mp hi
  have up : 0 < D.σ * k i - c i := (lt_max_iff.mp ui).resolve_right (lt_irrefl _)
  have he : u i / S * c C.r ≤ D.σ * k i - c i := by
    calc
      _ ≤ u i / S * S := mul_le_mul_of_nonneg_left hs.le (hn i)
      _ = _ := by rw [div_mul_cancel₀ _ hpos.ne']; exact max_eq_left up.le
  refine ⟨?_, by linarith⟩
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, mul_zero] at up
  linarith [h.nonneg i]

end Dial.Funds

lemma Query.fee_all {q : Query A J} (hr : A.r ∈ J) :
    (∑ i ∈ J, (q i).fee) = q.fee := by
  have he : q A.r = Node.freeEnd D :=
    q.outside (fun h => (Pack.mem_leaves.mp h).1 rfl)
  rw [← Finset.add_sum_erase _ _ hr, he, Node.fee_free Node.freeEnd_s, zero_add]
  rfl

/-! ## Strict gain -/

private lemma gain (D : Deck) {b : ℝ} (hb : D.δ / 2 ≤ b) :
    ∃ z : ℝ, D.δ / 8 ≤ z ∧ z ≤ 1 ∧ ∀ a, |a - b| ≤ D.η →
      Real.exp (-a) ≤ 1 - z ∧ 1 - Real.exp (-a) ≤ 2*z := by
  let r := b - D.η
  have hr : D.δ / 4 ≤ r := by unfold r; linarith [D.scales]
  refine ⟨1 - Real.exp (-r), ?_, by linarith [Real.exp_pos (-r)], fun a ha => ?_⟩
  · rw [Real.exp_neg, le_sub_comm, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have : 0 ≤ 1 - D.δ / 8 := by linarith [D.scales]
    calc
      1 ≤ (1 - D.δ / 8) * (D.δ / 4 + 1) := by nlinarith [D.scales]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp r]) this
  · rw [abs_le] at ha
    have h1 : r ≤ a := by unfold r; linarith
    have h2 : a ≤ r+r := by unfold r; linarith [D.scales]
    have h2' : Real.exp (-r) * Real.exp (-r) ≤ Real.exp (-a) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    exact ⟨by linarith [Real.exp_le_exp.mpr (neg_le_neg h1)],
      by linarith [sq_nonneg (1 - Real.exp (-r))]⟩

private lemma saving (e : Dial D) {z : ℝ} (hz : D.δ / 8 ≤ z) :
    (1-z) * (e.budget + D.η) + D.n * (2*z/10000) + D.n * D.σ ≤ e.budget := by
  have hp : 0 ≤ z := by linarith [D.δ_pos]
  have hm : D.η + 2*z/10000 + D.σ ≤ z / 1000 := by linarith [D.scales]
  have he : (1-z)*D.η ≤ D.n * D.η :=
    mul_le_mul_of_nonneg_right (by linarith [D.many']) D.η_pos.le
  have hr := e.rich
  unfold Deck.quota at hr
  linarith [mul_le_mul_of_nonneg_left hr hp, mul_le_mul_of_nonneg_left hm D.n_pos.le]

private lemma deficit {z a : ℝ} (ha : 0 ≤ a)
    (hlo : Real.exp (-a) ≤ 1-z) (hhi : 1 - Real.exp (-a) ≤ 2*z)
    (x : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-a) * (Free.thick x + u) ≤ Free.thick (x-a) +
      ((1-z)*u + 2*z/10000) := by
  have hc := mul_le_mul_of_nonneg_left (Free.shift x ha) (Real.exp_pos (-a)).le
  have he : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [mul_sub, ← mul_assoc _ (Real.exp a), he] at hc
  linarith [mul_le_mul_of_nonneg_right hlo hu]

/-- Reference-time drop supplies sufficient uniform credit. In the
conclusion a is the actual drop, which may vary in the neighborhood,
and x is the lag of i at A. -/
lemma credit {q : Query A J} (hq : d.X q)
    (hij : I ⊆ J) (hi : I ⊆ D.base) (hb : d.budget ≤ e.budget + D.η)
    {b : ℝ} (hd : D.δ/2 ≤ b) :
    ∃ c : ℕ → ℝ, e.Funds I c ∧
      ∀ a, |a - b| ≤ D.η → ∀ x i,
        Real.exp (-a) * (Free.thick x + (q i).fee) ≤ Free.thick (x-a) + c i := by
  obtain ⟨z,hz,hu,hg⟩ := gain D hd
  have hp : 0 ≤ z := by linarith [D.δ_pos]
  have hn : 0 ≤ 1-z := sub_nonneg.mpr hu
  refine ⟨fun i => (1-z)*(q i).fee + 2*z/10000, ⟨hi,fun i =>
    add_nonneg (mul_nonneg hn (q i).fee_nonneg) (by positivity), ?_⟩, fun a ha x i =>
    deficit (by linarith [abs_le.mp ha, D.scales]) (hg a ha).1 (hg a ha).2 x (q i).fee_nonneg⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  refine le_trans ?_ (saving e hz)
  have hf : (∑ i ∈ I, (q i).fee) ≤ e.budget + D.η := by
    refine le_trans ?_ (hq.fee.trans hb)
    rw [← Query.fee_all (hq.pack A.root)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hij (fun _ _ _ => Node.fee_nonneg _)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hf hn)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hi) (by positivity))) le_rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
