module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Streams.Tent
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Streams.Priority
public import OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Specs
import OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Slopes
import OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Clock

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four.Streams

open Set Filter Topology
open One.Rates hiding weight

noncomputable section
namespace Frame

variable {k : Kind} {a b : ℝ} {N d : ℕ} {m : Mass (Fin N)} {z : Phase (Fin N) d}
variable {s : Side} {time : ℕ → ℝ}

/-! ## Permission to apply blocks, and its consequences -/

def bottom (F : Frame k a b) : ℝ :=
  match k with
  | .expl => -F.L
  | .super => -F.U

def top (F : Frame k a b) (N : ℕ) : ℝ :=
  match k with
  | .expl => F.U
  | .super => -(if 6 ≤ N then 0 else F.L)

/-- A valid track; for fewer than six bodies it must be full. -/
structure OK (F : Frame k a b) (N : ℕ) (P : Track) : Prop extends F.Valid P where
  full : N < 6 → F.Full P

variable {P : Track} {F : Frame k a b}

lemma OK.steps (h : F.OK N P) :
    F.signed P 0 = 0 ∧ ∀ j, step (F.signed P) j ∈ Icc F.bottom (F.top N) := by
  refine ⟨by rw [signed, h.height_zero, mul_zero], fun j => ?_⟩
  rw [step, signed, signed, ← mul_sub]
  cases k with
  | expl =>
    rw [sign, one_mul]
    exact h.height_step _
  | super =>
    rw [sign, neg_one_mul]
    refine ⟨neg_le_neg (h.height_step j).2, neg_le_neg ?_⟩
    split
    · simpa only [cap, neg_zero] using (h.height_step j).1
    next hn => exact (h.full_step (h.full (lt_of_not_ge hn)) j).1

private lemma Valid.powers (h : F.Valid P) (obs : Reads m s z 1 (F.signed P) time)
    (cheap : ∀ p, 0 < p → Summable (due P p)) :
    k.Has m s z ∧ PowerPair m s z (F.ratio P) := by
  cases k with
  | expl =>
    have hs : F.signed P = F.height P := funext fun _ => one_mul _
    rw [hs] at obs
    unfold ratio
    rw [hs]
    exact obs.powers_exp fun p hp => (h.affordable hp (cheap p hp)).summable
  | super =>
    have hm : Monotone (F.height P) := monotone_nat_of_le_succ fun j =>
      sub_nonneg.mp (by simpa only [cap, neg_zero] using (h.height_step j).1)
    have hs (j) : F.signed P j = -F.height P j := neg_one_mul _
    have hh (j) : F.future P j = -F.signed P j := by
      rw [hs, neg_neg]
      exact (h.future_le le_rfl).antisymm (F.le_future _ fun _ h => hm h)
    unfold ratio
    simp_rw [hh]
    refine obs.powers_super fun i j hij => ?_
    rw [hs, hs]
    exact neg_le_neg (hm hij)

lemma log_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

lemma price_eq (F : Frame .expl a b) (P : Track) :
    One.Rates.weight 1 (F.signed P) = F.price P (Real.log 2) := by
  ext j
  rw [One.Rates.weight, price, signed, sign, one_mul, bill,
    Real.rpow_def_of_pos (by norm_num), neg_one_mul, mul_neg, neg_mul]

/-- For the infinite-volume result (uniform over slowdowns). In the
superhyperbolic case the totalized sum is zero by nonsummability. -/
lemma Valid.budget (h : F.Valid P) {x : ℝ} (hd : Charge (due P (Real.log 2)) x) :
    ∑' j, One.Rates.weight 1 (F.signed P) j ≤ F.factor (Real.log 2) * x := by
  cases k with
  | expl =>
    rw [price_eq]
    exact (h.affordable log_pos hd.summable).total.trans
      (mul_le_mul_of_nonneg_left hd.total (F.factor_nonneg _))
  | super =>
    have lo (j) : 1 ≤ One.Rates.weight 1 (F.signed P) j := by
      rw [One.Rates.weight, signed, sign, neg_one_mul, neg_one_mul, neg_neg]
      exact Real.one_le_rpow one_le_two (h.height_nonneg _)
    have ns : ¬Summable (One.Rates.weight 1 (F.signed P)) :=
      fun hs => (not_le_of_gt zero_lt_one) (ge_of_tendsto' hs.tendsto_atTop_zero lo)
    rw [tsum_eq_zero_of_not_summable ns]
    exact mul_nonneg (F.factor_nonneg _) ((tsum_nonneg hd.nonneg).trans hd.total)

-- Criterion convenient when attainment is on a subsequence.
private lemma sup_criterion {α : Type} [ConditionallyCompleteLinearOrder α]
    [DenselyOrdered α] [NoMaxOrder α] {x : α} {y : ℕ → α}
    (hi : ∀ z > x, ∀ᶠ i in atTop, y i ≤ z)
    (lo : ∀ z, (∀ᶠ i in atTop, y i ≤ z) → x ≤ z) :
    limsup y atTop = x := by
  rw [limsup_eq]
  obtain ⟨z, hz⟩ := exists_gt x
  refine IsGLB.csInf_eq ⟨fun _ => lo _, fun b hb => ?_⟩ ⟨z, hi z hz⟩
  exact le_of_forall_gt_imp_ge_of_dense fun z hz => hb (hi z hz)

private lemma inf_criterion {x : ℝ} {y : ℕ → ℝ}
    (lo : ∀ z < x, ∀ᶠ i in atTop, z ≤ y i)
    (hi : ∀ z, (∀ᶠ i in atTop, z ≤ y i) → z ≤ x) :
    liminf y atTop = x :=
  sup_criterion (α := ℝᵒᵈ) lo hi

private lemma toll (p : ℝ) (hp : 0 < p) (n : ℕ) :
    Charge (fun t : ℕ => bill p (n+t : ℕ)) (cost (fun t => bill p t) n) := by
  have h := summable_bill hp one_pos
  simp_rw [one_mul] at h
  exact charge h (fun _ => bill_nonneg _ _) n

private lemma Valid.hit_of_ticket (h : F.Valid P) (t)
    (high : ∀ u ≥ t, F.ticket (t+1) ≤ P.finish u) :
    F.ratio P (F.aim t) = P.y t :=
  h.hit t fun u hu =>
    (mul_le_of_le_one_left (Nat.cast_nonneg _) ((h.range t).2.trans F.small.le)).trans
      (high u hu)

/-! ## Stream figures -/

variable {y : ℕ → ℝ}

def stream (F : Frame k a b) (y : ℕ → ℝ) : Track where
  y := y
  finish t := incline k (y t) * F.base (t+1)

lemma stream_valid (F : Frame k a b) (hy : ∀ t, y t ∈ Icc a b) :
    F.Valid (F.stream y) where
  mem := hy
  nonneg t := mul_nonneg (F.pos.le.trans (F.low_at (hy t))) (Nat.cast_nonneg _)
  le _ := le_rfl
  plateau _ t := by
    have obs : (F.stream y).start t ≤ (F.base t : ℝ) := by
      cases t with
      | zero => exact Nat.cast_nonneg _
      | succ t =>
        exact mul_le_of_le_one_left (Nat.cast_nonneg _)
          ((F.high_at (hy t)).trans F.small.le)
    exact ((obs.trans (Nat.cast_le.mpr (F.base_lt_aim t).le)).trans (F.aim_le t)).trans
      (mul_le_mul_of_nonneg_right (F.low_at (hy t)) (Nat.cast_nonneg _))

namespace Valid

variable (h : F.Valid P) (hf : F.Full P)
include h hf

private lemma full_high (t) : F.ticket (t+1) ≤ P.finish t := by
  rw [hf]
  exact (F.ticket_le _).trans
    (mul_le_mul_of_nonneg_right (h.range t).1 (Nat.cast_nonneg _))

private lemma full_hit (t) : F.ratio P (F.aim t) = P.y t :=
  h.hit_of_ticket t fun _ hu => le_trans
    (Nat.cast_le.mpr (F.strict_ticket.monotone (Nat.succ_le_succ hu))) (h.full_high hf _)

-- Sandwiched between targets of this and previous slot,
-- by ray comparisons. No asymptotic errors.
private lemma full_between (j) (hj : 0 < j) :
    let t := F.slot j
    F.ratio P j ∈ Icc (min (P.y (t-1)) (P.y t)) (max (P.y (t-1)) (P.y t)) := by
  have hs (t : ℕ) : P.start t = incline k (P.y (t-1)) * F.base t := by
    cases t with
    | zero => rw [Track.start, F.base_zero, Nat.cast_zero, mul_zero]
    | succ t => exact hf t
  intro t
  have now := h.mem t
  have prev := h.mem (t-1)
  have hmin : min (P.y (t-1)) (P.y t) ∈ Icc a b := min_rec' (· ∈ Icc a b) prev now
  have hmax : max (P.y (t-1)) (P.y t) ∈ Icc a b := max_rec' (· ∈ Icc a b) prev now
  have hl : F.base t ≤ j := F.slot_left j
  have hr : j ≤ F.base (t+1) := (F.slot_right j).le
  refine ⟨h.le_ratio hj hmin ?_ (h.full_future hf j).ge, h.ratio_le hj hmax ?_⟩
  · apply h.height_lower hf hl hr (F.incline_mono hmin now (min_le_right _ _))
    rw [hs]
    exact mul_le_mul_of_nonneg_right (F.incline_mono hmin prev (min_le_left _ _))
      (Nat.cast_nonneg _)
  · apply h.height_upper hl hr (F.incline_mono now hmax (le_max_right _ _))
    rw [hs]
    exact mul_le_mul_of_nonneg_right (F.incline_mono prev hmax (le_max_left _ _))
      (Nat.cast_nonneg _)

private lemma full_limits {u v : ℝ} (hy : Span a b u v P.y) :
    liminf (F.ratio P) atTop = u ∧ limsup (F.ratio P) atTop = v := by
  have prev := (tendsto_sub_atTop_nat 1).comp F.slot_top
  constructor
  · refine inf_criterion (fun x hx => ?_) (fun x hx => ?_)
    · have lo := hy.lower x hx
      filter_upwards [eventually_gt_atTop 0, F.slot_top.eventually lo, prev.eventually lo]
        with j hj hn hp
      exact (le_min hp hn).trans (h.full_between hf j hj).1
    · obtain ⟨t, ht, hb⟩ := (hy.low.and_eventually (F.aim_top.eventually hx)).exists
      exact (hb.trans_eq (h.full_hit hf t)).trans ht
  · refine sup_criterion (fun x hx => ?_) (fun x hx => ?_)
    · have hi := hy.upper x hx
      filter_upwards [eventually_gt_atTop 0, F.slot_top.eventually hi, prev.eventually hi]
        with j hj hn hp
      exact (h.full_between hf j hj).2.trans (max_le hp hn)
    · obtain ⟨t, ht, hb⟩ := (hy.high.and_eventually (F.aim_top.eventually hx)).exists
      exact ht.trans ((h.full_hit hf t).symm.trans_le hb)

end Valid

lemma stream_cost (F : Frame k a b) (hy : ∀ t, y t ∈ Icc a b) (p) (hp : 0 < p) :
    Charge (due (F.stream y) p) (cost (fun t => bill p t) 0) := by
  have h := F.stream_valid hy
  refine (toll p hp 0).of_le (fun _ => bill_nonneg _ _) (fun t => ?_)
  rw [Nat.zero_add]
  cases t with
  | zero => rw [due, Track.start, Nat.cast_zero]
  | succ t => exact bill_anti hp ((Nat.cast_le.mpr (F.strict_ticket.id_le _)).trans
      (h.full_high (fun _ => rfl) t))

/-- Our tent schedule applied to a stream hits actual growth powers,
given the clock readings hypothesis. -/
lemma stream_result (F : Frame k a b) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hy : Span a b u v y)
    (obs : Reads m s z 1 (F.signed (F.stream y)) time) :
    k.Powers (v⁻¹ : ℝ) (u⁻¹ : ℝ) m s z := by
  have hok := F.stream_valid hy.mem
  obtain ⟨hd, h⟩ := hok.powers obs fun p hp => (F.stream_cost hy.mem p hp).summable
  obtain ⟨lo, hi⟩ := hok.full_limits (fun _ => rfl) hy
  rw [PowerPair, lo, hi, recip_of_pos hu, recip_of_pos hv] at h
  exact ⟨hd, h⟩

/-! ## Withdrawals

Give slot `t` a ticket: the height `aim (t-1)` (with ticket 0
for slot 0). This is small compared to `base t` but enough to
preserve the aiming heights of all earlier slots. At each slot
set its ending height to the ticket of the withdrawal target (or
by default the next slot's ticket).
-/

section Withdraw

variable (F : Frame k a b)

def revise (l : ℕ → ℕ) (y : ℕ → ℝ) : Track where
  y := y
  finish t := F.ticket (target l t)

private lemma valid_of_ticket (P : Track) (mem : ∀ t, P.y t ∈ Icc a b)
    (hn : ∀ t, 0 ≤ P.finish t)
    (ht : ∀ t, P.finish t ≤ F.ticket (t+1))
    (plateau : k = .super → ∀ t, P.start t ≤ P.finish t) :
    F.Valid P where
  mem := mem
  nonneg := hn
  le t := ((ht t).trans (F.ticket_le _)).trans
    (mul_le_mul_of_nonneg_right (F.low_at (mem t)) (Nat.cast_nonneg _))
  plateau := plateau

variable {l : ℕ → ℕ}

private lemma revise_finish (t) : (F.revise l y).finish t ≤ F.ticket (t+1) :=
  Nat.cast_le.mpr (F.strict_ticket.monotone target_le)

private lemma revise_start (t) : (F.revise l y).start t ≤ F.ticket t := by
  cases t with
  | zero => exact Nat.cast_nonneg _
  | succ t => exact F.revise_finish t

lemma revise_valid (hy : ∀ t, y t ∈ Icc a b) (hm : k = .super → Monotone l) :
    F.Valid (F.revise l y) := by
  refine F.valid_of_ticket _ hy (fun _ => Nat.cast_nonneg _) F.revise_finish (fun he t => ?_)
  refine (F.revise_start t).trans (Nat.cast_le.mpr (F.strict_ticket.monotone ?_))
  rcases (hm he t.le_succ).eq_or_lt with he | h
  · exact le_target le_rfl he
  · rw [target_rise h]; exact t.le_succ

-- At most two charges to each ticket (one regular and one
-- withdrawal), hence can pay from two geometric purses.
private lemma target_embedding (hl : Stair l) :
    Function.Injective (fun t => (target l t, decide (target l t ≤ t))) := by
  have rise {t} (ht : ¬target l t ≤ t) : target l t = t + 1 :=
    target_le.antisymm (lt_of_not_ge ht)
  intro i j h
  obtain ⟨he, he'⟩ := Prod.mk.inj h
  by_cases hi : target l i ≤ i
  · simp only [hi, decide_true, eq_comm (a := true), decide_eq_true_eq] at he'
    exact hl.target_inj hi he' he
  · simp only [hi, decide_false, eq_comm (a := false), decide_eq_false_iff_not] at he'
    exact Nat.succ.inj ((rise hi).symm.trans (he.trans (rise he')))

lemma revise_bound (hl : Stair l) (p) (hp : 0 < p)
    {m n : ℕ} (h : ∀ t ≥ m, n ≤ target l t) :
    Charge (fun t => bill p ((F.revise l y).finish (m+t)))
      (cost (fun i => bill p i) n * 2) := by
  have both : Charge (fun _ : Bool => (1:ℝ)) 2 :=
    ⟨fun _ => zero_le_one, (hasSum_fintype _).summable, by simp [tsum_fintype]⟩
  let f (t : ℕ) := target l (m+t)
  have hn (t) : n + (f t - n) = f t := Nat.add_sub_of_le (h _ (Nat.le_add_right ..))
  refine (((toll p hp n).prod both).shift (fun t => (f t - n, decide (f t ≤ m+t))) ?_).of_le
    (fun _ => bill_nonneg _ _) (fun t => ?_)
  · intro i j he
    obtain ⟨he, he'⟩ := Prod.mk.inj he
    have eq : f i = f j := by rw [← hn i, he, hn]
    exact Nat.add_left_cancel (target_embedding hl (Prod.ext eq he'))
  · rw [mul_one, hn]
    exact bill_anti hp (Nat.cast_le.mpr (F.strict_ticket.id_le _))

lemma revise_cost (hl : Stair l) (p) (hp : 0 < p) :
    Charge (due (F.revise l y) p) (1 + cost (fun t => bill p t) 0 * 2) := by
  apply due_funded
  simpa only [zero_add] using F.revise_bound (y := y) hl p hp (m := 0)
    (fun _ _ => Nat.zero_le _)

/-- If the future minimum is no higher than this slot's ticket,
the ratio is bounded above by o(1). -/
private lemma leak (P : Track) (h : F.Valid P) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ t in atTop, ∀ j ≥ F.base t, F.future P j ≤ F.ticket t → F.ratio P j ≤ x := by
  obtain ⟨e, dp, den⟩ := h.den_grows
  have hl : 0 < x * e / 3 := div_pos (mul_pos hx dp) (by norm_num)
  filter_upwards [eventually_gt_atTop 0, F.ticket_limit.eventually (gt_mem_nhds hl)]
    with t ht hlow
  intro j hj hlo
  have bp := F.base_pos ht
  have jp := (Nat.cast_pos.mp bp).trans_le hj
  rw [ratio, div_le_iff₀ (h.den_pos jp)]
  calc
    _ ≤ 3 * (F.ticket t : ℝ) := mul_le_mul_of_nonneg_left hlo (by norm_num)
    _ ≤ x * (e * F.base t) := by
      linear_combination 3 * ((div_lt_iff₀ bp).mp hlow).le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hx.le
      refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) dp.le).trans ?_
      exact den _

variable (hm : k = .super → Monotone l)
include hm

private lemma revise_hit (hy : ∀ t, y t ∈ Icc a b) (hl : Stair l)
    {t} (ht : Permanent l t) :
    F.ratio (F.revise l y) (F.aim t) = y t :=
  (F.revise_valid hy hm).hit_of_ticket t fun u hu =>
    Nat.cast_le.mpr (F.strict_ticket.monotone (hl.permanent_iff.mp ht u hu))

private lemma revise_upper (hy : ∀ t, y t ∈ Icc a b) (j) (hj : 0 < j) :
    F.ratio (F.revise l y) j ≤ y (F.slot j) := by
  have h := F.revise_valid hy hm
  refine h.ratio_le hj (hy _) (h.height_upper (F.slot_left j) (F.slot_right j).le le_rfl ?_)
  exact ((F.revise_start _).trans (F.ticket_le _)).trans
    (mul_le_mul_of_nonneg_right (F.low_at (hy _)) (Nat.cast_nonneg _))

private lemma suppress (hy : ∀ t, y t ∈ Icc a b) (hl : Stair l)
    {j} (ht : ¬Permanent l (F.slot j)) :
    F.future (F.revise l y) j ≤ F.ticket (F.slot j) := by
  rw [hl.permanent_iff] at ht
  push Not at ht
  obtain ⟨t, ht, hlow⟩ := ht
  have h := F.revise_valid hy hm
  have hj : j ≤ F.base (t+1) :=
    (F.slot_right j).le.trans (F.strict_base.monotone (Nat.succ_le_succ ht))
  refine ((h.future_le hj).trans_eq (h.height_next _)).trans ?_
  exact Nat.cast_le.mpr (F.strict_ticket.monotone hlow)

private lemma revise_inf (hy : ∀ t, y t ∈ Icc a b) :
    liminf (F.ratio (F.revise l y)) atTop = 0 := by
  have h := F.revise_valid hy hm
  apply inf_criterion
  · intro x hx
    filter_upwards [eventually_gt_atTop 0] with j hj
    exact hx.le.trans (div_nonneg (mul_nonneg (by norm_num) (h.future_nonneg _)) (h.den_pos hj).le)
  · intro x hx
    refine le_of_forall_gt_imp_ge_of_dense fun e he => ?_
    obtain ⟨t, ht, hb⟩ := ((F.leak _ h he).and
      (F.strict_base.tendsto_atTop.eventually hx)).exists
    apply hb.trans
    exact ht _ le_rfl
      (((h.future_le le_rfl).trans_eq (h.height_base _)).trans (F.revise_start _))

variable {v : ℝ}

private lemma revise_sup (hv : 0 < v) (hy : Revisions a b v l y) :
    limsup (F.ratio (F.revise l y)) atTop = v := by
  apply sup_criterion
  · intro x hx
    have h := F.revise_valid hy.mem hm
    have low := F.leak _ h (hv.trans hx)
    filter_upwards [eventually_gt_atTop 0,
      F.slot_top.eventually (hy.upper _ hx), F.slot_top.eventually low] with j hj up leak
    by_cases hp : Permanent l (F.slot j)
    · exact (F.revise_upper hm hy.mem j hj).trans (up hp)
    · exact leak j (F.slot_left j) (F.suppress hm hy.mem hy.toStair hp)
  · intro x hx
    obtain ⟨t, ⟨hp, ht⟩, hb⟩ := (hy.high.and_eventually (F.aim_top.eventually hx)).exists
    exact ht.trans ((F.revise_hit hm hy.mem hy.toStair hp).symm.trans_le hb)

/-- Tent schedule on a revisable stream: realize infinite upper
power together with the lower power read off the permanent words. -/
lemma revise_result (hv : 0 < v) (hy : Revisions a b v l y)
    (obs : Reads m s z 1 (F.signed (F.revise l y)) time) :
    k.Powers (v⁻¹ : ℝ) ⊤ m s z := by
  obtain ⟨hd, h⟩ := (F.revise_valid hy.mem hm).powers obs
    fun p hp => (F.revise_cost hy.toStair p hp).summable
  rw [PowerPair, F.revise_sup hm hv hy, F.revise_inf hm hy.mem, recip_of_pos hv, recip_zero] at h
  exact ⟨hd, h⟩

end Withdraw

/-! ## Pulse figures -/

section Pulse

variable (F : Frame .expl a b) {w : ℕ → ℕ}

/-- Slot endpoint request in response to a pulse. -/
def dip (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => min x n

def pulse (w : ℕ → ℕ) : Track where
  y _ := a
  finish t := dip (F.ticket t) (w t)

private lemma pulse_low (t) : (F.pulse w).finish t ≤ F.ticket t := by
  dsimp only [pulse]
  cases w t
  · exact le_rfl
  · exact min_le_left _ _

lemma pulse_valid (w : ℕ → ℕ) : F.Valid (F.pulse w) := by
  refine F.valid_of_ticket _ (fun _ => F.left) (fun t => ?_)
    (fun t => (F.pulse_low t).trans (Nat.cast_le.mpr (F.strict_ticket t.lt_succ_self).le))
    (by simp)
  dsimp only [pulse]
  cases w t
  · exact Nat.cast_nonneg _
  · exact le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)

open Real

lemma bill_nat (n : ℕ) : bill (log 2) n = (2:ℝ)⁻¹ ^ n := by
  rw [bill, mul_comm, exp_nat_mul, exp_neg, exp_log (by norm_num)]

private lemma dip_weight (x n) :
    bill (log 2) (dip x n) ∈ Icc (weight n) (bill (log 2) x + weight n) := by
  cases n with
  | zero =>
    rw [weight, add_zero]
    exact ⟨bill_nonneg _ _, le_rfl⟩
  | succ n =>
    have he : weight (n+1) = bill (log 2) n := by
      rw [weight, bill_nat]
    rw [he]
    exact ⟨bill_anti Frame.log_pos (min_le_right _ _), bill_min _ _ _⟩

lemma pulse_bound (hw : Summable (fun t => weight (w t))) (m) :
    Charge (fun t => bill (log 2) ((F.pulse w).finish (m+t)))
      (cost (fun t => bill (log 2) t) m + cost (fun t => weight (w t)) m) := by
  refine ((toll _ Frame.log_pos m).add (charge hw (fun _ => weight_nonneg _) m)).of_le
    (fun _ => bill_nonneg _ _) (fun t => (dip_weight ..).2.trans ?_)
  exact add_le_add (bill_anti Frame.log_pos (Nat.cast_le.mpr (F.strict_ticket.id_le _))) le_rfl

lemma pulse_cost (hw : Summable (fun t => weight (w t))) :
    Charge (due (F.pulse w) (log 2))
      (1 + (cost (fun t => bill (log 2) t) 0 + (∑' t, weight (w t)))) := by
  apply due_funded
  simpa only [zero_add, cost_zero] using F.pulse_bound hw 0

lemma pulse_pay (hw : Summable (fun t => weight (w t))) (m) :
    cost (fun t => weight (w t)) m ≤ cost (due (F.pulse w) (log 2)) m := by
  refine (((charge (F.pulse_cost hw).summable (fun _ => bill_nonneg _ _) m).shift
    _ (add_left_injective 1)).of_le (g := fun t => weight (w (m+t)))
      (fun _ => weight_nonneg _) (fun t => ?_)).total
  rw [← Nat.add_assoc, due_succ]
  exact (dip_weight ..).1

lemma pulse_total (hw : Summable (fun t => weight (w t))) :
    let d := One.Rates.weight 1 (F.signed (F.pulse w))
    Summable d ∧ ∑' t, weight (w t) ≤ ∑' j, d j := by
  rw [price_eq]
  have h := F.pulse_valid w
  have hs := (h.affordable Frame.log_pos (F.pulse_cost hw).summable).summable
  exact ⟨hs, by simpa only [cost_zero] using (F.pulse_pay hw 0).trans (h.due_le hs 0)⟩

/-- Even when no weights are requested, every tail contains a
ticket-low endpoint from the current slot. The weight of this
single block suffices to keep the tail from being exponentially small. -/
lemma pulse_not_small (hw : Summable (fun t => weight (w t))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      exp (-ε * j) ≤ ∑' i, One.Rates.weight 1 (F.signed (F.pulse w)) (j+i) := by
  have h := F.pulse_valid w
  have hs := (h.affordable Frame.log_pos (F.pulse_cost hw).summable).summable
  have small := F.ticket_limit.eventually
    (gt_mem_nhds (div_pos hε Frame.log_pos))
  filter_upwards [F.slot_top.eventually ((eventually_gt_atTop 0).and small)] with j ⟨jp, jt⟩
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (F.slot_right j).le
  rw [price_eq]
  refine le_trans ?_ ((summable_cost hs j).le_tsum i (fun _ _ => bill_nonneg _ _))
  rw [← hi, price, h.height_next]
  refine le_trans ?_ (bill_anti Frame.log_pos (F.pulse_low _))
  rw [div_lt_div_iff₀ (F.base_pos jp) Frame.log_pos] at jt
  rw [bill, exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff, mul_comm (log 2)]
  exact jt.le.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (F.slot_left j)) hε.le)

end Pulse
end Frame

/-! ## Choosing the parameters -/

variable {k : Kind} {a b : ℚ} {N d : ℕ}

/-- A band of target reciprocal powers. -/
structure Band (N d : ℕ) (k : Kind) (a b : ℚ) : Prop where
  pos : (0 : ℝ) < a
  le : (a : ℝ) ≤ b
  left : (b : ℝ)⁻¹ ∈ k.interior N d
  right : (a : ℝ)⁻¹ ∈ k.interior N d

lemma exists_band {k : Kind} {l r : ℝ} (hlr : l ≤ r)
    (h : Icc l r ⊆ k.interior N d) :
    ∃ (a b : ℚ), Band N d k a b ∧
      ∀ x ∈ Icc l r, 0 < x ∧ x⁻¹ ∈ Icc (a : ℝ) b := by
  have hopen := Kind.interior_isOpen (k := k) (N := N) (d := d)
  obtain ⟨_, _, hl, hl'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hopen.mem_nhds (h (left_mem_Icc.mpr hlr)))
  obtain ⟨_, _, hr, hr'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hopen.mem_nhds (h (right_mem_Icc.mpr hlr)))
  obtain ⟨p, hp, hpl⟩ := exists_rat_btwn hl.1
  obtain ⟨q, hrq, hq⟩ := exists_rat_btwn hr.2
  have mp := hl' ⟨hp, hpl.trans hl.2⟩
  have mq := hr' ⟨hr.1.trans hrq, hq⟩
  have pp := Kind.interior_pos mp
  refine ⟨q⁻¹, p⁻¹, ⟨?_, ?_, ?_, ?_⟩, fun x hx => ?_⟩ <;>
    simp only [Rat.cast_inv, inv_inv]
  · exact inv_pos.mpr (Kind.interior_pos mq)
  · exact inv_anti₀ pp ((hpl.le.trans hlr).trans hrq.le)
  · exact mp
  · exact mq
  · have px := Kind.interior_pos (h hx)
    exact ⟨px, inv_anti₀ px (hx.2.trans hrq.le), inv_anti₀ pp (hpl.le.trans hx.1)⟩

/-- Slopes are permissible, and the frame parameters are rational. -/
structure Suitable (N d : ℕ) (F : Frame k a b) : Prop where
  bottom : F.bottom ∈ slopes N d
  top : F.top N ∈ slopes N d
  L_rat : ∃ q : ℚ, F.L = q
  U_rat : ∃ q : ℚ, F.U = q

lemma single_band (hn : 6 ≤ N) : Band N d .expl 4⁻¹ 4⁻¹ := by
  have hx : ((4⁻¹ : ℚ) : ℝ)⁻¹ ∈ One.explInterior N d := by
    rw [One.explInterior, ite_eq_right (not_lt.mpr hn)]
    split <;> rw [mem_Ioi] <;> norm_num
  exact ⟨by norm_num, le_rfl, hx, hx⟩

private lemma signed_mem {x : ℝ} (hd : d = 2 ∨ d = 3)
    (hx : x⁻¹ ∈ k.interior N d) :
    sign k * incline k x ∈ slopes N d := by
  have px := inv_pos.mp (Kind.interior_pos hx)
  cases k with
  | expl =>
    have : sign .expl * incline .expl x = explSlope x⁻¹ := by
      simp only [incline, sign, explSlope]
      field_simp
    rw [this]
    exact explSlope_mem hd hx
  | super =>
    have : sign .super * incline .super x = superSlope x⁻¹ := by
      simp only [incline, sign, superSlope]
      field_simp
      rw [sub_eq_add_neg]
    rw [this]
    exact superSlope_mem hd hx

private lemma rat_inside {x y : ℝ} (hxy : x < y) {s : Set ℝ} (hs : IsOpen s)
    (h : x ∈ s ∨ y ∈ s) :
    ∃ q : ℚ, (q : ℝ) ∈ Ioo x y ∩ s := by
  have he : (Ioo x y ∩ s).Nonempty := by
    obtain ⟨z, hz, hm⟩ : ∃ z ∈ Icc x y, z ∈ s :=
      h.elim (fun hm => ⟨x, left_mem_Icc.mpr hxy.le, hm⟩)
        (fun hm => ⟨y, right_mem_Icc.mpr hxy.le, hm⟩)
    rw [← closure_Ioo hxy.ne] at hz
    rw [inter_comm]
    exact mem_closure_iff.mp hz _ hs hm
  exact Rat.denseRange_cast.exists_mem_open (isOpen_Ioo.inter hs) he

lemma Band.six (h : Band N d .expl a b) : 6 ≤ N := by
  by_contra! hn
  have hx := h.left
  rw [Kind.interior, One.explInterior, ite_eq_left hn] at hx
  exact hx

/-- There is room around the rays of any target band to pick rational
clamp slopes; all steps required by our schedules are admissible.

In detail: L can be taken just above zero (explosive) or just below
the lowest ray's slope (superhyperbolic), U just above the highest;
we want `-L` and `sign k * U` admissible. We need not use plateaus
if fewer than six bodies, and explosive bands do not arise then. -/
lemma Band.frame (h : Band N d k a b) (hd : d = 2 ∨ d = 3) :
    ∃ F : Frame k a b, Suitable N d F := by
  have den : ∀ x ∈ Icc (a : ℝ) b, 0 < 3 + 2 * sign k * x := by
    cases k with
    | expl =>
      intro x hx
      have := h.pos.trans_le hx.1
      rw [sign]
      positivity
    | super =>
      intro x hx
      have hb : 1 < (b : ℝ)⁻¹ := Kind.floor_lt h.left
      have hx1 : x ≤ 1 := hx.2.trans ((one_lt_inv₀ (h.pos.trans_le h.le)).mp hb).le
      rw [sign]
      linear_combination 2 * hx1
  have pa : 0 < incline k a := div_pos h.pos (den _ (left_mem_Icc.mpr h.le))
  have anchor : -(0 : ℝ) ∈ slopes N d ∨ -incline k a ∈ slopes N d := by
    cases k with
    | expl => rw [neg_zero]; exact .inl (zero_mem_slopes (h.six) hd)
    | super =>
      right
      simpa only [sign, neg_one_mul] using signed_mem hd h.right
  have hs := isOpen_slopes N d
  obtain ⟨L, ⟨pos, low⟩, memL⟩ :=
    rat_inside pa (hs.preimage continuous_neg) anchor
  change -(L : ℝ) ∈ slopes N d at memL
  obtain ⟨U, ⟨high, -⟩, memU⟩ :=
    rat_inside (lt_add_one (incline k b)) (hs.preimage (continuous_const.mul continuous_id))
      (.inl (signed_mem hd h.left))
  change sign k * U ∈ slopes N d at memU
  have half (he : k = .expl) : (U : ℝ) < 1/2 := by
    subst k
    simpa only [sign, one_mul] using memU.2.1
  have small : (U : ℝ) < 1 := by
    cases k with
    | expl => exact (half rfl).trans (by norm_num)
    | super => simpa only [sign, neg_one_mul, neg_lt_neg_iff] using memU.1
  obtain ⟨D, hD⟩ := exists_nat_ge (max 2 (max (1 / (incline k a - L)) (1 / (U - incline k b))))
  rw [max_le_iff, max_le_iff, div_le_iff₀' (sub_pos.mpr low),
    div_le_iff₀' (sub_pos.mpr high)] at hD
  obtain ⟨M, hm⟩ := pow_unbounded_of_one_lt ((D : ℝ) / L) one_lt_two
  let F : Frame k a b := ⟨L, U, D, M, pos, low, high, den, h.le,
    small, half, hD.1, hD.2.1, hD.2.2, (div_le_iff₀' pos).mp hm.le⟩
  refine ⟨F, ?_, ?_, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · cases k with
    | expl => exact memL
    | super => rw [sign, neg_one_mul] at memU; exact memU
  · cases k with
    | expl => rw [sign, one_mul] at memU; exact memU
    | super =>
      rw [Frame.top]
      split
      · rw [neg_zero]; exact zero_mem_slopes ‹_› hd
      · exact memL

end
end OAI.MathematicalPhysics.NewtonianGravity.Four.Streams
