module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysNeutralPeg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Anchor

/-!
# Newton engine for the neutral solution

An abstract solver in the valuation economy for ADS (`janchor`).
Here we

* keep two control prices, indexed by side, and also a third one
  for especially precise control of the jump;
* pay for the high-frequency part of the jump directly by
  updating the script;
* clear the upper frequencies of the remaining jump with the help
  of Supply (buying Reserve columns);
* handle low frequencies directly by updating the badge;
* clear the payroll by a triple trade, which already takes care of
  coupon compensation.

`Exchange.Audit` contains the required estimates of the nonlinear
errors, and the decoder lemma for Supply.

We have a special tracking mechanism since the low/upper split isn't
fixed. At **each iteration**, we spend a bit more width. At the new
width we need the upper estimate again. We use a cutoff strictly
separating the new upper region from the old low region; the transition
region all belongs to the old upper and new low regions. There is no
extra cost (no loss or buildup from successive reclassifications).
This lets us solve up to the desired precision and entirely avoids
keeping a basal projection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Cabin

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped StampCalc

/-!
# A triple trade in the neutral solution

An ingredient of ADS (`janchor`) is the simultaneous ability to:

* correct the payroll, by velocity and power adjustments,
* buy target lock columns by changing a sign and adjusting the
  amplitude at an expensive leg, and
* compensate at solo waves by coupons.

Here we prove the algebraic lemma (`trade`) doing these three things
at once, with estimates.

We'll also insert a new team in such a trade. Amplitudes on this
pending team start at zero and will be replaced by nearly nominal
ones (possibly with signs).

For payroll changes we use a *virtual* starting position: this fills
in nominal amplitudes on the pending team, so we need only handle
a small correction to the powers. All the other requirements are in
terms of actual quantities.
-/

section

open ZoomCalc
open scoped FastAdd

open Pod.Duty

variable [Zoom] [Request] [Design] [Forecast]

/-! ## The trading bid -/

section

variable (s : Stage)

abbrev couponFee := s.ny (s.v 230.29)

def wageFloor (t : Team) :=
  sidePower s t.side - (if BaseTeam t then labor s else 0.8 * bondFee s)

variable (a : Album)

structure Coupons (c : a.Wave → a.Wave → K) : Prop where
  lifts : Lifts (Function.uncurry c)
  support (j i) : c j i ≠ 0 →
    ¬BaseTeam (a.team j) ∧ BaseTeam (a.team i) ∧ a.side j = a.side i
  price (j i) : Price (-couponFee s) (c j i)

/-- Changes of solo powers prescribed by coupon compensation. -/
def Compensates (c : a.Wave → a.Wave → K) (g g' : a.Game) : Prop :=
  ∀ i, BaseTeam (a.team i) →
    g'.power i - g.power i =
      -∫ᶻ j, c j i * (g'.power j - g.power j) ∂tabZ a.Wave

/-- Column factor: product of the amplitude factors on that lock. -/
def turn (g : a.Game) (h : a.Lock) : K :=
  ∏ i ∈ (a.lock h).support, a.fraction g i

def shadow (p : Option Team) (g : a.Game) : a.Game where
  amp i := if p = some (a.team i) then a.amp i else g.amp i
  vel := g.vel

variable (p : Option Team) (x : ℤˣ → ℝ)

structure Open : Prop where
  nonneg (e) : 0 ≤ x e
  pending (t) : p = some t → ¬BaseTeam t ∧ x t.side = 0

structure Steps (g g' : a.Game) : Prop where
  vel (i) : Price (velPay s (a.side i) + x (a.side i)) (g'.vel i - g.vel i)
  fraction (i) : Price (x (a.side i)) (a.fraction g' i - a.fraction g i)

structure Bid (m : a.Wave → K) (c : a.Wave → a.Wave → K)
    (g : a.Game) (pawn : a.Wave → K) (δ : a.Lock → K) : Prop
    extends Open p x where
  valid : a.Valid s
  mass : a.toBook.Mass s m
  coupons : Coupons s a c

  game : a.Admissible s p g

  lifts_pawn : Lifts pawn
  price_pawn (i) : Price (wageFloor s (a.team i) + x (a.side i)) (pawn i)

  lifts_lock : Lifts δ
  price_new (h) : p = some .reserve → ReserveLock h →
    Price (margin s .reserve) (δ h ^ 2 - 1)
  price_old (h) : p ≠ some .reserve → ReserveLock h →
    Price (margin s .reserve + x (-1)) (δ h)

structure Trade (m : a.Wave → K) (c : a.Wave → a.Wave → K)
    (g : a.Game) (pawn : a.Wave → K) (δ : a.Lock → K) (g' : a.Game) : Prop where
  game : a.Admissible s none g'
  steps : Steps s a x g g'
  compensates : Compensates a c g g'
  turn (h) : ReserveLock h → turn a g' h - turn a g h = δ h
  cleared (i) :
    pawn i + (g'.vel i - g.vel i) +
    m i * (g'.power (a.bond i) - (shadow a p g).power (a.bond i)) = 0

end

variable {s : Stage} {a : Album} {p : Option Team} {x : ℤˣ → ℝ} {g : a.Game}

/-! ## The virtual starting point -/

theorem shadow_fraction (ha : a.Valid s) (p) (g) (i) :
    a.fraction (shadow a p g) i =
      if p = some (a.team i) then 1 else a.fraction g i := by
  simp only [Album.fraction, shadow]
  split
  · exact div_self (ha.amp_pos i).ne'
  · exact rfl

omit [Request] [Design] [Forecast] in
theorem shadow_power (p) (g : a.Game) (i) :
    (shadow a p g).power i = if p = some (a.team i) then a.power i else g.power i := by
  simp only [shadow, Book.Game.power]
  split <;> rfl

theorem shadow_admissible (ha : a.Valid s) (hg : a.Admissible s p g) :
    a.Admissible s none (shadow a p g) where
  lifts_amp :=
    (ha.lifts_weight.standard fun w => p = some w.team).if_then_else ha.lifts_amp hg.lifts_amp
  lifts_vel := hg.lifts_vel
  ann := hg.ann
  fixed := hg.fixed
  price_vel := hg.price_vel
  fraction_sq i _ := by
    rw [shadow_fraction ha]
    split
    · rw [one_pow, sub_self]; exact .zero
    · exact hg.fraction_sq i ‹_›
  fraction i _ hi := by
    rw [shadow_fraction ha]
    split
    · rw [sub_self]; exact .zero
    · exact hg.fraction i ‹_› hi
  zero_amp := by intro i e; contradiction
  zero_vel := by intro i e; contradiction

theorem lifts_turn (ha : a.Valid s) (hg : a.Admissible s p g) :
    Lifts (turn a g) :=
  ha.lifts_lock.word_support.fs_prod (f := fun _ i => a.fraction g i)
    (LiftsOn.id.snd.post (hg.lifts_fraction ha.toPriced))

theorem turn_unit (hg : a.Admissible s none g) (h) :
    ExactPrice 0 (turn a g h) :=
  Finset.prod_induction _ _ (fun _ _ h h' => zero_add (0 : ℝ) ▸ h.mul h') .one
    (fun i _ => hg.exact_fraction i (by nofun))

theorem shadow_turn (ha : a.Valid s) {h} (hh : ReserveLock h) :
    turn a (shadow a p g) h = if p = some .reserve then 1 else turn a g h := by
  split
  · apply Finset.prod_eq_one
    intro i hi
    rw [shadow_fraction ha, (ha.lock_support h i hi).trans hh, ite_eq_left ‹_›]
  · apply Finset.prod_congr rfl
    intro i hi
    rw [shadow_fraction ha, (ha.lock_support h i hi).trans hh, ite_eq_right ‹_›]

theorem turn_new (ha : a.Valid s) (hg : a.Admissible s (some .reserve) g)
    {h} (hh : ReserveLock h) : turn a g h = 0 := by
  obtain ⟨i,hi,_⟩ := ha.res_pair h hh
  apply Finset.prod_eq_zero hi
  rw [Album.fraction, hg.zero_amp, zero_div]
  rw [(ha.lock_support h i hi).trans hh]

/-! ## Signed factors

A correction factor can flip sign, but only when the team is
pending, so its side is in unrestricted motion (x = 0).
-/

structure Signed (s : Stage) (p : Option Team) (x : ℤˣ → ℝ) (t : Team) (f : K) : Prop where
  sq : Price (margin s t + x t.side) (f ^ 2 - 1)
  close : (p ≠ some .reserve ∨ t ≠ .reserve) →
    Price (margin s t + x t.side) (f - 1)

namespace Signed

variable {t : Team} {f f' : K} (hx : Open p x)
include hx

theorem pos (s) (t) : 0 < margin s t + x t.side :=
  add_pos_of_pos_of_nonneg (margin_pos _ _) (hx.nonneg _)

theorem unit (h : Signed s p x t f) : Price 0 f :=
  (nearOne_sq (pos hx _ _) h.sq).price

omit hx in
theorem subtract (h : Signed s p x t f) (hne : p ≠ some t) :
    Price (margin s t + x t.side) (f-1) := by
  by_cases ht : t = .reserve
  · subst t; exact h.close (.inl hne)
  · exact h.close (.inr ht)

theorem move (h : Signed s p x t f) : Price (x t.side) (f-1) := by
  by_cases ht : p = some t
  · rw [(hx.pending t ht).2]
    exact (h.unit hx).sub .one
  exact (h.subtract ht).mono (le_add_of_nonneg_left (margin_pos _ _).le)

theorem of_close (h : Price (margin s t + x t.side) (f-1)) :
    Signed s p x t f :=
  ⟨by simpa only [one_pow] using square_diff (nearOne (pos hx _ _) h).price .one h, fun _ => h⟩

theorem one : Signed s p x t (1 : K) :=
  of_close hx (by rw [sub_self]; exact .zero)

end Signed

omit [Request] [Design] [Forecast] in
theorem mul_close {z : ℝ} {v w : K} (hv : Price 0 v)
    (hv' : Price z (v-1)) (hw : Price z (w-1)) :
    Price z (v*w-1) :=
  sub_add_sub_cancel (v*w) v 1 ▸ (mul_nearOne hv hw).add hv'

omit [Request] [Design] [Forecast] in
theorem sq_unit {v : K} (hv : Price 0 v) : Price 0 (v^2) := by
  simpa only [mul_zero] using hv.pow 2

theorem Signed.mul {t : Team} {f f' : K} (h : Signed s p x t f) (h' : Signed s p x t f')
    (hx : Open p x) : Signed s p x t (f*f') :=
  ⟨by rw [mul_pow]; exact mul_close (sq_unit (h.unit hx)) h.sq h'.sq,
    fun hs => mul_close (h.unit hx) (h.close hs) (h'.close hs)⟩

/-! ## Currency conversion -/

theorem velPay_le_floor (s : Stage) (t : Team) :
    velPay s t.side ≤ wageFloor s t := by
  refine sub_le_sub le_rfl ?_
  split
  · exact le_rfl
  · stamp_calc s.weight_pos []

theorem mass_power {b : Book} {m : b.Wave → K} (hb : b.Structural s)
    (hm : b.Mass s m) {i} {v : K} {z : ℝ}
    (hv : Price (payout s (b.weight (b.bond i)) - s.volume + z) v) :
    Price (velPay s (b.side i) + z) (m i * v) := by
  rw [hb.weight_bond] at hv
  rw [Book.side]
  apply ((hm.price i).mul hv).mono
  stamp_calc s.weight_pos [swapped_le s (b.weight i)]

namespace Bid

/-! ## High leg -/

variable {m pawn : a.Wave → K} {c : a.Wave → a.Wave → K} {δ : a.Lock → K}
variable (q : Bid s a p x m c g pawn δ)

include q

local notation "g₀" => shadow a p g

theorem virtual : a.Admissible s none g₀ :=
  shadow_admissible q.valid q.game

def hiPeg : Peg a.toBook .resHi :=
  Classical.choice (Peg.exists_peg q.valid.toStructural _ (.inl rfl))

def loPeg : Peg a.toBook .resLo :=
  Classical.choice (Peg.exists_peg q.valid.toStructural _ (.inr rfl))

/-- Multiplicative change minus one to send to each high peg. -/
def twist (_q : Bid s a p x m c g pawn δ) (h) :=
  if p = some .reserve then δ h - 1 else δ h / turn a g₀ h

theorem lifts_twist : Lifts q.twist := by
  unfold twist
  by_cases hp : p = some .reserve
  · simp only [hp, ↓reduceIte]
    exact q.lifts_lock.sub (.const 1)
  · simp only [hp, ↓reduceIte]
    exact q.lifts_lock.div (lifts_turn q.valid q.virtual) (fun h _ => (turn_unit q.virtual h).low.ne_zero)

theorem twist_cost {h} (hh : ReserveLock h) :
    Signed s p x .reserve (1+q.twist h) := by
  rw [twist]
  split
  next hp =>
    rw [add_sub_cancel]
    refine ⟨?_, fun h => (h.elim (· hp) (· rfl)).elim⟩
    rw [(q.pending _ hp).2, add_zero]
    exact q.price_new h hp hh
  next hp =>
    apply Signed.of_close q.toOpen
    rw [add_sub_cancel_left]
    exact div_unit (q.price_old h hp hh) (turn_unit q.virtual h).low

theorem twist_turn {h} (hh : ReserveLock h) :
    turn a g₀ h * (1+q.twist h) = turn a g h + δ h := by
  rw [twist]
  split
  next hp =>
    subst p
    rw [shadow_turn q.valid hh, ite_eq_left rfl, one_mul, add_sub_cancel, turn_new q.valid q.game hh, zero_add]
  next hp =>
    rw [mul_add, mul_one, mul_div_cancel₀ _ (turn_unit q.virtual h).low.ne_zero,
      shadow_turn q.valid hh, ite_eq_right hp]

/-- Factor for the column trade, paid at one high leg. -/
def column (i) := 1 + q.hiPeg.send q.twist i

theorem lifts_column : Lifts q.column :=
  (LiftsOn.const 1).add (q.hiPeg.lifts_send q.valid.toStructural q.lifts_twist)

theorem column_cost (i) :
    Signed s p x (a.team i) (q.column i) := by
  rw [column]
  rcases q.hiPeg.cases_send q.twist i with e | ⟨h,hh,rfl,e⟩
  · rw [e, add_zero]
    exact Signed.one q.toOpen
  · rw [e, Book.team, q.hiPeg.weight hh]
    exact q.twist_cost hh

/-! ## Cash orders

Here we compute power gifts for the Tanner waves (to clear without
velocity changes) and low-peg companions (to clear a lock total).
Gifts to solos are left unspecified; they must meet a price test.
-/

def cash (i) :=
  if a.team i = .tanner then -pawn i else q.loPeg.ballast pawn i

theorem lifts_cash : Lifts q.cash :=
  (q.valid.lifts_weight.standard fun w => w.team = .tanner).if_then_else q.lifts_pawn.neg
    (q.loPeg.lifts_ballast q.valid.toStructural q.lifts_pawn)

theorem cash_cost (i) :
    Price (wageFloor s (a.team i) + x (a.team i).side) (q.cash i) := by
  rw [cash]
  split
  · exact (q.price_pawn i).neg
  · by_cases hi : a.weight i = .resLo
    · have ht : a.team i = .reserve := congrArg Weight.team hi
      rw [ht]
      refine q.loPeg.price_ballast q.valid.toStructural (fun j hj => ?_) i
      rw [← hj]
      exact q.price_pawn j
    · rw [Peg.ballast, q.loPeg.send_other _ hi]
      exact .zero

def claim (i) (solo : K) :=
  if BaseTeam (a.team i) then solo else q.cash (a.bond i) / m i

theorem lifts_claim {r : a.Wave → K} (lr : Lifts r) :
    Lifts (fun i => q.claim i (r i)) :=
  (q.valid.lifts_weight.standard fun w => BaseTeam w.team).if_then_else lr
    ((q.valid.lifts_bond.post q.lifts_cash).div q.mass.lifts
      (fun i _ => (q.mass.low i).ne_zero))

omit q in
theorem margin_small (s : Stage) (t : Team) :
    margin s t ≤ bondFee s / 10 := by
  cases t with
  | soloR | soloT | reserve => rw [margin]; stamp_calc s.weight_pos []
  | tanner => exact le_rfl

abbrev giftCost (s : Stage) (x : ℤˣ → ℝ) (w : Weight) :=
  margin s w.team + x w.side + (payout s w + s.volume)

omit q in
private theorem can_buy (s : Stage) (x : ℤˣ → ℝ) (w : Weight)
    (hs : ¬BaseTeam w.team) (hi : w ≠ .resHi) :
    giftCost s x w ≤ (wageFloor s w.team + x w.side)
      - (-s.pole w + s.ny (s.v 230.47)) := by
  rw [wageFloor, ite_eq_right hs]
  change _ ≤ sidePower s w.side - _ + _ - _
  stamp_calc s.weight_pos [(swapped_exact s w hs hi).le, margin_small s w.team]

def Fits (_q : Bid s a p x m c g pawn δ) (i) (solo : K) :=
  BaseTeam (a.team i) → Price (giftCost s x (a.weight i)) solo

theorem zero_fits (i) : q.Fits i 0 := fun _ => .zero

theorem cash_hi {i} (hi : a.weight i = .resHi) : q.cash i = 0 := by
  have ht : a.team i = .reserve := congrArg Weight.team hi
  rw [cash, ht, ite_eq_right (by nofun), Peg.ballast]
  exact q.loPeg.send_other _ (by rw [hi]; nofun)

theorem claim_cost {i solo} (hs : q.Fits i solo) :
    Price (giftCost s x (a.weight i)) (q.claim i solo) := by
  rw [claim]
  split
  next he => exact hs he
  next he =>
    by_cases hi : a.weight i = .resHi
    · rw [q.cash_hi ((q.valid.weight_bond i).trans hi), zero_div]
      exact .zero
    have h := q.cash_cost (a.bond i)
    rw [Book.team, q.valid.weight_bond] at h
    exact (h.div (q.mass.low i)).mono (can_buy s x (a.weight i) he hi)

/-! ## Amplitudes -/

def factor (i) (solo) :=
  q.column i * (1 + q.claim i solo / (g₀).power i).sqrt

def power (i) (solo) :=
  (g₀).power i * q.factor i solo ^ 2

theorem low_virtual (i) : Low (payout s (a.weight i) + s.volume) ((g₀).power i) :=
  q.virtual.low_payout q.valid.toPriced i (by nofun)

theorem lifts_factor {r : a.Wave → K} (lr : Lifts r) :
    Lifts (fun i => q.factor i (r i)) :=
  q.lifts_column.mul ((LiftsOn.const 1).add
    ((q.lifts_claim lr).div q.virtual.lifts_power (fun i _ => (q.low_virtual i).ne_zero))).sqrt

theorem lifts_power {r : a.Wave → K} (lr : Lifts r) :
    Lifts (fun i => q.power i (r i)) :=
  q.virtual.lifts_power.mul ((q.lifts_factor lr).pow 2)

theorem bonus_cost {i solo} (hs : q.Fits i solo) :
    Price (margin s (a.team i) + x (a.side i)) (q.claim i solo / (g₀).power i) :=
  ((q.claim_cost hs).div (q.low_virtual i)).mono (add_sub_cancel_right _ _).ge

theorem factor_cost {i solo} (hs : q.Fits i solo) :
    Signed s p x (a.team i) (q.factor i solo) :=
  (q.column_cost i).mul
    (Signed.of_close q.toOpen (sqrt_bonus (Signed.pos q.toOpen _ _) (q.bonus_cost hs))) q.toOpen

theorem identity {i solo} (hs : q.Fits i solo) (hc : q.column i = 1) :
    q.power i solo - (g₀).power i = q.claim i solo := by
  have hp := positive_bonus (Signed.pos q.toOpen s (a.team i)) (q.bonus_cost hs)
  rw [power, factor, hc, one_mul, K.sq_sqrt hp.le, mul_add, mul_one,
    add_sub_cancel_left, mul_div_cancel₀ _ (q.low_virtual i).ne_zero]

theorem gift_price {i solo} (hs : q.Fits i solo) :
    Price (payout s (a.weight i) - s.volume + x (a.side i))
      (q.power i solo - (g₀).power i) := by
  rw [power, ← mul_sub_one]
  exact (q.virtual.power_payout q.valid.toPriced i).mul
    ((q.factor_cost hs).sq.mono (le_add_of_nonneg_left (margin_pos _ _).le))

theorem delta_price {i solo} (hs : q.Fits i solo) :
    Price (payout s (a.weight i) - s.volume + x (a.side i))
      (q.power i solo - g.power i) := by
  rw [← sub_add_sub_cancel _ ((g₀).power i)]
  apply (q.gift_price hs).add
  by_cases hi : p = some (a.team i)
  · rw [show x (a.side i) = 0 from (q.pending _ hi).2, add_zero]
    exact (q.virtual.power_payout q.valid.toPriced i).sub (q.game.power_payout q.valid.toPriced i)
  · rw [shadow_power, ite_eq_right hi, sub_self]
    exact .zero

/-! ## Paying coupons -/

def bill (i j) :=
  c j i * (q.power j 0 - g.power j)

def purse (i) := -∫ᶻ j, q.bill i j ∂tabZ a.Wave

theorem lifts_bill : Lifts (Function.uncurry q.bill) :=
  ((LiftsOn.id.snd.pair LiftsOn.id.fst).post q.coupons.lifts).mul
    (LiftsOn.id.snd.post ((q.lifts_power (.const 0)).sub q.game.lifts_power))

theorem lifts_purse [GenericTheory] : Lifts q.purse :=
  q.lifts_bill.tabInt.neg

theorem price_bill (i j) :
    Price (-couponFee s + (sidePower s (a.side i) - s.volume + x (a.side i)))
      (q.bill i j) := by
  by_cases hij : c j i = 0
  · rw [bill, hij, zero_mul]; exact .zero
  obtain ⟨hj,_,e⟩ := q.coupons.support j i hij
  rw [← e]
  exact (q.coupons.price j i).mul
    ((q.delta_price (q.zero_fits j)).mono
      (add_le_add (sub_le_sub (payout_nonbase s (a.weight j) hj) le_rfl) le_rfl))

omit q in
private theorem can_pay (s : Stage) (x : ℤˣ → ℝ) (w : Weight) (hw : BaseTeam w.team) :
    giftCost s x w ≤
      -s.volume + (-couponFee s + (sidePower s w.side - s.volume + x w.side)) := by
  have e : margin s w.team = s.ny (s.v 230.295) := by
    rcases hw with h|h <;> rw [h] <;> rfl
  rw [giftCost, payout_base _ _ hw, e]
  stamp_calc s.weight_pos []

theorem fits [GenericTheory] (i) : q.Fits i (q.purse i) := by
  intro hi
  apply Price.neg
  refine Price.mono ?_ (can_pay s x (a.weight i) hi)
  exact price_tabInt q.valid.wave_card
    (((LiftsOn.const i).pair LiftsOn.id).post q.lifts_bill) (q.price_bill i)

theorem power_indep {i} (hi : ¬BaseTeam (a.team i)) (solo) :
    q.power i solo = q.power i 0 := by
  simp only [power, factor, claim, ite_eq_right hi]

/-! ## Closing the payroll -/

def raised (i) := q.power i (q.purse i)
def debit (i) := m i * (q.raised (a.bond i) - (g₀).power (a.bond i))
def changeVel (i) := -(pawn i + q.debit i)

def after : a.Game where
  amp i := (g₀).amp i * q.factor i (q.purse i)
  vel := g.vel + q.changeVel

theorem after_power (i) : q.after.power i = q.raised i :=
  mul_pow _ _ _

theorem after_fraction (i) :
    a.fraction q.after i = a.fraction g₀ i * q.factor i (q.purse i) :=
  (div_mul_eq_mul_div _ _ _).symm

theorem after_payroll (i) :
    pawn i + (q.after.vel i - g.vel i) +
      m i * (q.after.power (a.bond i) - (g₀).power (a.bond i)) = 0 := by
  rw [q.after_power]
  change pawn i + (g.vel i + -(pawn i + q.debit i) - g.vel i) + q.debit i = 0
  rw [add_sub_cancel_left, add_right_comm, add_neg_cancel]

theorem column_one {i} (hi : a.team i ≠ .reserve) :
    q.column i = 1 := by
  have he : a.weight i ≠ .resHi := fun e => hi (congrArg Weight.team e)
  rw [column, q.hiPeg.send_other _ he, add_zero]

theorem team_bond (i) : a.team (a.bond i) = a.team i :=
  congrArg Weight.team (q.valid.weight_bond i)

variable [GenericTheory]

theorem compensates : Compensates a c g q.after := by
  intro i hi
  have ht : a.team i ≠ .reserve := by intro e; rw [e] at hi; rcases hi with h|h <;> contradiction
  have hp : p ≠ some (a.team i) := fun e => (q.pending _ e).1 hi
  have he := q.identity (q.fits i) (q.column_one ht)
  rw [shadow_power, ite_eq_right hp, claim, ite_eq_left hi] at he
  rw [q.after_power, raised, he]
  apply congrArg Neg.neg
  apply tabInt_congr
  intro j
  rw [q.after_power, bill, raised]
  by_cases hj : c j i = 0
  · rw [hj, zero_mul, zero_mul]
  · rw [q.power_indep (q.coupons.support j i hj).1 (q.purse j)]

theorem debit_cash {i} (hi : ¬BaseTeam (a.team i)) (hc : q.column (a.bond i) = 1) :
    q.debit i = q.cash i := by
  rw [debit, raised, q.identity (q.fits _) hc, claim, q.team_bond, ite_eq_right hi, q.valid.bond_bond,
    q.mass.symm, mul_div_cancel₀ _ (q.mass.low i).ne_zero]

theorem zero_tanner (i) (hi : a.team i = .tanner) : q.changeVel i = 0 := by
  rw [changeVel, q.debit_cash, cash, ite_eq_left hi, add_neg_cancel, neg_zero]
  · rw [hi]; rintro (h|h) <;> contradiction
  · apply q.column_one
    rw [q.team_bond, hi]
    nofun

theorem debit_lock {h} (hh : ReserveLock h) {i} (hi : i ∈ (a.lock h).support) :
    q.debit i = q.loPeg.ballast pawn i := by
  have ht := (q.valid.lock_support h i hi).trans hh
  rw [q.debit_cash, cash, ht, ite_eq_right (by nofun)]
  · rw [ht]; rintro (e|e) <;> contradiction
  · rw [column, q.hiPeg.send_bond q.valid.toStructural _ hi, add_zero]

theorem zero_lock (h) (hh : ReserveLock h) :
    (a.lock h).dot q.changeVel = 0 := by
  change (a.lock h).dot (-(pawn + q.debit)) = 0
  rw [Word.dot_neg, neg_eq_zero]
  refine Eq.trans ?_ (q.loPeg.lock_ballast q.valid.toStructural pawn hh)
  apply Word.dot_congr
  intro i hi
  rw [Pi.add_apply, Pi.add_apply, q.debit_lock hh hi]

theorem ann : Pod.Annihilates a.toBook q.after.vel := by
  intro n hn
  have hd := annihilates q.valid.toStructural q.zero_lock q.zero_tanner n hn
  exact (Word.dot_add _ g.vel q.changeVel).trans (by rw [q.game.ann n hn, hd, add_zero])

omit [GenericTheory] in
theorem factor_lock {h} (hh : ReserveLock h) {i} (hi : i ∈ (a.lock h).support) (solo) :
    q.factor i solo = q.column i := by
  have ht := (q.valid.lock_support h i hi).trans hh
  have hz : q.cash (a.bond i) = 0 := by
    rw [cash, q.team_bond, ht, ite_eq_right (by nofun)]
    exact q.loPeg.send_bond q.valid.toStructural _ hi
  have he : ¬BaseTeam (a.team i) := by rw [ht]; rintro (e|e) <;> contradiction
  rw [factor, claim, ite_eq_right he, hz, zero_div, zero_div, add_zero, K.sqrt_one, mul_one]

omit [GenericTheory] in
theorem after_turn (h) (hh : ReserveLock h) :
    turn a q.after h - turn a g h = δ h := by
  rw [sub_eq_iff_eq_add', ← q.twist_turn hh, ← q.hiPeg.lock_product q.valid.toStructural _ hh,
    turn, turn, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [q.after_fraction, q.factor_lock hh hi]
  rfl

/-! ## Ranges and estimates -/

theorem lifts_raised : Lifts q.raised :=
  q.lifts_power q.lifts_purse

theorem lifts_changeVel : Lifts q.changeVel :=
  (q.lifts_pawn.add
    (q.mass.lifts.mul (q.valid.lifts_bond.post (q.lifts_raised.sub q.virtual.lifts_power)))).neg

theorem price_debit (i) :
    Price (velPay s (a.side i) + x (a.side i)) (q.debit i) := by
  apply mass_power q.valid.toStructural q.mass
  have h := q.gift_price (q.fits (a.bond i))
  rw [show a.side (a.bond i) = a.side i from congrArg Team.side (q.team_bond i)] at h
  exact h

theorem price_change (i) :
    Price (velPay s (a.side i) + x (a.side i)) (q.changeVel i) :=
  (((q.price_pawn i).mono (add_le_add (velPay_le_floor s (a.team i)) le_rfl)).add
    (q.price_debit i)).neg

theorem admissible : a.Admissible s none q.after where
  lifts_amp := q.virtual.lifts_amp.mul (q.lifts_factor q.lifts_purse)
  lifts_vel := q.game.lifts_vel.add q.lifts_changeVel
  ann := q.ann
  fixed i hi := by
    change g.vel i + q.changeVel i = 0
    rw [q.game.fixed i hi, q.zero_tanner i hi, add_zero]
  price_vel i :=
    (q.game.price_vel i).add ((q.price_change i).mono (le_add_of_nonneg_right (q.nonneg _)))
  fraction_sq i hi := by
    rw [q.after_fraction, mul_pow]
    exact mul_close (sq_unit (q.virtual.price_fraction i)) (q.virtual.fraction_sq i hi)
      ((q.factor_cost (q.fits i)).sq.mono (le_add_of_nonneg_right (q.nonneg _)))
  fraction i hi ht := by
    rw [q.after_fraction]
    have h := (q.factor_cost (q.fits i)).close (.inr ht)
    exact mul_close (q.virtual.price_fraction i) (q.virtual.fraction i hi ht)
      (h.mono (le_add_of_nonneg_right (q.nonneg _)))
  zero_amp := by intro i e; contradiction
  zero_vel := by intro i e; contradiction

theorem steps : Steps s a x g q.after where
  vel i := by
    change Price _ (g.vel i + q.changeVel i - _)
    rw [add_sub_cancel_left]
    exact q.price_change i
  fraction i := by
    by_cases hi : p = some (a.team i)
    · rw [show x (a.side i) = 0 from (q.pending _ hi).2]
      exact (q.admissible.price_fraction i).sub (q.game.price_fraction i)
    · rw [q.after_fraction, shadow_fraction q.valid, ite_eq_right hi]
      exact mul_nearOne (q.game.price_fraction i) ((q.factor_cost (q.fits i)).move q.toOpen)

/-- Triple trade on a bid: buy the specified factors for the
Reserve lock columns, clear the payroll, and redeem coupons. -/
theorem trade : ∃ g', Trade s a p x m c g pawn δ g' :=
  ⟨q.after, q.admissible, q.steps, q.compensates, q.after_turn, q.after_payroll⟩

end Bid
end

/-!
# The solver and its required estimates
-/

section

open ZoomCalc
open scoped FastAdd

open Pod.Duty Soft

variable [Zoom] [Request] [Design] [Forecast]

/-! ## Prices -/

section

variable (s : Stage)

abbrev gain := 0.1 * bondFee s
abbrev slack := 0.001 * s.rCost

/-- Target precision after solving. -/
abbrev tolerance := s.fy (s.v 231.992)

/-- Fee allowed in pricing a shipment of columns. -/
abbrev freight := s.fy (s.v 207)

/-- Motion controls `x` pay for changes by side. Motion needn't
cost anything on a side with a pending team. The split ensures
second order terms on the far (T, +1) side can be neglected when
working at the signal price on the near side. -/
structure Split (p : Option Team) (x : ℤˣ → ℝ) : Prop extends Open p x where
  order : x 1 ≤ x (-1)
  spread : signal s + slack s + x (-1) ≤ 4 * s.tCost + x 1

/-- Also choose a jump precision in an allowable range. -/
structure Window (p : Option Team) (x : ℤˣ → ℝ) (z : ℝ) : Prop extends Split s p x where
  low : badgePay s + x (-1) ≤ z
  high : z ≤ 4 * s.rCost - slack s + x (-1)

end

/-! ## Width bookkeeping -/

def Outside (i : ℝ) (u : Soft.Mark) := ¬Price (-i) u.key.val

def Boundary (i : ℝ) (k : Zed) := 0 < k.val ∧ ExactPrice (-i) k.val

structure Narrow (s : Stage) (w : ℝ) : Prop where
  pos : 0 < w
  size : 10 * w < freqLow s
  spool_good : Boundary (freqLow s) (spool s)

/-! ## Hypotheses -/

/-- Economy at a fixed pilot position.

Residuals are a total jump (before our corrections) and a payroll,
depending on our configuration data. On an active wave this payroll
is a secular payment per unit power; we require that it's also defined
for pending waves (shadow price). -/
structure Exchange (a : Album) where
  jump : a.Dock → Ribbon
  pawn : Option Team → a.Dock → a.Wave → K
  mass : a.Wave → K
  coupon : a.Wave → a.Wave → K
  packet : (a.Lock → K) → Ribbon
  carrier : a.Wave → K
  live : Prop

namespace Exchange

section

variable {a : Album} (e : Exchange a) (s : Stage) (w : ℝ)

/-- Jump with the direct costs left out. -/
def out (d : a.Dock) : Ribbon :=
  e.jump d + d.badge - d.script

def Quiet (d : a.Dock) := ¬e.live → d.script = 0

/-- Motion of the variables paying with price `x`. -/
structure Motion (p : Option Team) (x : ℤˣ → ℝ) (d d' : a.Dock) : Prop
    extends Split s p x, Steps s a x d.toGame d'.toGame where
  before : a.Aboard s w p d
  after : a.Aboard s w none d'

  compensates : Compensates a e.coupon d.toGame d'.toGame
  badge : Price (badgePay s + x (-1)) (d'.badge - d.badge)
  script : Price (scriptPay s + x (-1)) (d'.script - d.script)

/-- Estimates required of response throughout one motion. -/
structure Costs (p : Option Team) (x : ℤˣ → ℝ) (d d' : a.Dock) : Prop where
  pay (i) :
    Price (sidePower s (a.side i) - 0.5 * bondFee s + x (a.side i))
      (e.pawn none d' i -
        (e.pawn p d i + (d'.vel i - d.vel i) +
         e.mass i * (d'.power (a.bond i) - (shadow a p d.toGame).power (a.bond i))))
  all :
    Price (4 * s.rCost - slack s / 2 + x (-1))
      (e.out d' - e.out d)
  upper (δ) :
    Lifts δ →
    (∀ h, ReserveLock h → turn a d'.toGame h - turn a d.toGame h = δ h) →
    ∀ u, Outside d.width u → Outside d'.width u →
      Price (signal s + slack s / 2 + x (-1))
        ((e.out d' - e.out d) u - e.packet δ u)

/-- A command meeting requested upper entries (Supply). -/
structure Shipment (p : Option Team) (x : ℤˣ → ℝ) (k : Zed) (y : Ribbon)
    (δ : a.Lock → K) : Prop where
  lifts : Lifts δ
  price_new (h) : p = some .reserve → ReserveLock h →
    Price (margin s .reserve) (δ h ^ 2 - 1)
  price_old (h) : p ≠ some .reserve → ReserveLock h →
    Price (margin s .reserve + x (-1)) (δ h)
  price : Price (signal s - freight s + x (-1)) (e.packet δ)
  delivers (u) : u ∈ LowMark s → u ∉ Mark.box k → e.packet δ u = y u

/-- Hypotheses of the solver.

If the Reserve is open (`live`), we require shipping the requested
upper entries up to the spool. If not, we require that the jump is
narrow so long as there's no script, and only dummy shipping (of
zero). -/
structure Audit : Prop where
  stage : s.Valid
  album : a.Valid s
  narrow : Narrow s w
  mass : a.toBook.Mass s e.mass
  coupons : Coupons s a e.coupon
  carrier_lifts : Lifts e.carrier
  carrier_zero (i) : a.team i = .tanner → e.carrier i = 0
  carrier_ann : Pod.Annihilates a.toBook e.carrier
  lock_dot {v : a.Wave → K} : Pod.Annihilates a.toBook v →
    ∀ h, ReserveLock h → (a.lock h).dot v = 0

  lifts_pawn {p d} : a.Aboard s w p d → Lifts (e.pawn p d)
  jump_data {p d} : a.Aboard s w p d → JumpData s s.bandN (e.jump d)
  silent {p d} : a.Aboard s w p d → ¬e.live → d.script = 0 →
    Pad d.width (e.jump d)

  costs {p x d d'} : e.Motion s w p x d d' → e.Costs s p x d d'
  ship {p x i k y} :
    Open p x → w < i → i < 10*w → Boundary i k →
    JumpData s s.bandN y → Price (signal s + bondFee s + x (-1)) y →
    (¬e.live → y = 0) →
    ∃ δ, e.Shipment s p x k y δ

/-! ## Input and output -/

/-- Residual estimates before a solver step. -/
structure Funded (p : Option Team) (x : ℤˣ → ℝ) (z : ℝ) (d : a.Dock) : Prop where
  aboard : a.Aboard s w p d
  quiet : e.Quiet d
  window : Window s p x z

  pay (i) : Price (wageFloor s (a.team i) + x (a.side i)) (e.pawn p d i)
  jump : Price z (e.jump d)
  high (u) : u ∉ LowMark s → Price (scriptPay s + x (-1)) (e.jump d u)
  upper (u) : u ∈ LowMark s → Outside d.width u →
    Price (signal s + bondFee s + x (-1)) (e.jump d u)

/-- Landed to tolerance, and on mesh. The mesh test
includes the fixed carrier shift. -/
structure Landed (d : a.Dock) : Prop where
  aboard : a.Aboard s w none d
  quiet : e.Quiet d
  mesh (i) : IntK ((e.carrier i + d.vel i) / s.mesh)
  pay : Price (tolerance s) (e.pawn none d)
  jump : Price (tolerance s) (e.jump d)

end
end Exchange

variable {s : Stage} {w : ℝ}

/-! ## Width lemmas -/

section

omit [Request] [Design] [Forecast]

variable {i j : ℝ} {k : Zed} {u : Soft.Mark}

theorem Outside.smaller (h : Outside j u) (hij : i ≤ j) : Outside i u :=
  fun p => h (p.mono (neg_le_neg hij))

theorem Outside.zero {y : Ribbon} (h : Outside i u) (hy : Pad i y) : y u = 0 :=
  of_not_not (fun p => h (hy.freq u p))

theorem Boundary.exists (hi : 0 < i) : ∃ k, Boundary i k := by
  obtain ⟨z,hz,hle,hgt⟩ := IntK.exists_floor (mon (-i))
  have hp : Price 0 ((z+1) - mon (-i)) := by
    apply Price.one.of_abs_le
    rw [abs_one, abs_of_pos (sub_pos.mpr hgt)]
    exact sub_le_iff_le_add'.mpr (add_le_add hle le_rfl)
  refine ⟨⟨z+1,hz.add .one⟩, (mon_pos _).trans hgt, ?_⟩
  simpa only [add_sub_cancel] using (ExactPrice.mon _).add (hp.high (neg_neg_of_pos hi))

theorem in_box : u ∈ Mark.box k ↔ |u.key.val| ≤ k.val := by
  rw [← Zed.val_abs]; exact Iff.rfl

theorem Boundary.inside (h : Boundary i k) (hu : u ∈ Mark.box k) :
    Price (-i) u.key.val :=
  h.2.price.of_abs_le ((in_box.mp hu).trans (le_abs_self _))

theorem Boundary.out (h : Boundary j k) (hij : i < j) (hu : u ∉ Mark.box k) :
    Outside i u := by
  intro p
  apply hu
  rw [in_box, ← abs_of_pos h.1]
  exact ((p.high (neg_lt_neg hij)).abs_lt h.2.low).le

theorem lifts_box (k : Zed) : Lifts (fun u => u ∈ Mark.box k) :=
  Zed.lifts_le (Zed.lifts_abs LiftsOn.id.fst) (.const k)

end

theorem Narrow.high_out (h : Narrow s w) {i} (hi : i < 10*w) {u} (hu : u ∉ LowMark s) :
    Outside i u :=
  h.spool_good.out (hi.trans h.size) hu

/-! ## Price lemmas -/

section

variable (s : Stage)

theorem gain_pos : 0 < gain s := by stamp_calc s.weight_pos []
theorem badge_pos : 0 < badgePay s := by stamp_calc s.weight_pos []
theorem tol_pos : 0 < tolerance s := by stamp_calc s.weight_pos []

theorem vel_pos (o) : 0 < velPay s o := by
  rcases Int.units_eq_one_or o with rfl|rfl
  · rw [velPay, sidePower_pos_side]
    stamp_calc s.weight_pos []
  · rw [velPay, sidePower_neg_side]
    stamp_calc s.weight_pos []

theorem floor_pos (t) : 0 < wageFloor s t :=
  (vel_pos s _).trans_le (velPay_le_floor s t)

theorem earn (t : Team) :
    wageFloor s t + gain s ≤ sidePower s t.side - 0.5 * bondFee s := by
  rw [wageFloor]
  split <;> stamp_calc s.weight_pos []

theorem pay_gain (t : Team) (x : ℤˣ → ℝ) :
    wageFloor s t + (x t.side + gain s) ≤ sidePower s t.side - 0.5 * bondFee s + x t.side := by
  rw [add_comm (x _), ← add_assoc]
  exact add_le_add (earn s t) le_rfl

theorem mesh_vel (o) : velPay s o + tolerance s ≤ s.fy s.meshCost := by
  rcases Int.units_eq_one_or o with rfl|rfl
  · rw [velPay, sidePower_pos_side]
    stamp_calc s.weight_pos []
  · rw [velPay, sidePower_neg_side]
    stamp_calc s.weight_pos []

theorem split_flat {q} (hq : 0 ≤ q) :
    Split s none (fun _ => q) where
  nonneg _ := hq
  pending := by intro t h; contradiction
  order := le_rfl
  spread := add_le_add (by stamp_calc s.weight_pos []) le_rfl

end

variable {a : Album} {e : Exchange a}
variable {p : Option Team} {x : ℤˣ → ℝ} {z : ℝ} {d : a.Dock}

theorem Window.raise (h : Window s p x z) {q : ℝ} (hq : 0 ≤ q) :
    Window s none (fun o => x o + q) (z+q) where
  nonneg o := add_nonneg (h.nonneg o) hq
  pending := by intro t he; contradiction
  order := add_le_add h.order le_rfl
  spread := by rw [← add_assoc, ← add_assoc (4 * _)]; exact add_le_add h.spread le_rfl
  low := by rw [← add_assoc]; exact add_le_add h.low le_rfl
  high := by rw [← add_assoc]; exact add_le_add h.high le_rfl

namespace Exchange

/-! ## One step -/

variable (he : e.Audit s w) (hd : e.Funded s w p x z d)
include he hd

/-- Split the old jump as low + high − upper target, at an
intermediate cutoff. -/
private theorem partition {j} (hj : d.width < j) {k} (hk : Boundary j k) :
    ∃ l h y, JumpData s j l ∧ Price z l ∧
      JumpData s s.bandN h ∧ Price (scriptPay s + x (-1)) h ∧
      (∀ u, u ∈ LowMark s → h u = 0) ∧
      JumpData s s.bandN y ∧ Price (signal s + bondFee s + x (-1)) y ∧
      (¬e.live → h = 0 ∧ y = 0) ∧
      y = l + h - e.jump d := by
  have hjump := he.jump_data hd.aboard
  let l := mask (fun u => u ∈ LowMark s ∧ u ∈ Mark.box k) (e.jump d)
  let h := mask (fun u => u ∉ LowMark s) (e.jump d)
  let m := mask (fun u => u ∈ LowMark s ∧ u ∉ Mark.box k) (e.jump d)
  refine ⟨l, h, -m, ?_, ?_, hjump.cut (lifts_box _).not, ?_, ?_,
    (hjump.cut ((lifts_box _).and (lifts_box _).not)).neg, ?_, ?_, ?_⟩
  · have hl : JumpData s s.bandN l := hjump.cut ((lifts_box _).and (lifts_box _))
    refine {hl with pad := ⟨hl.pad.lifts, fun u hu => ?_⟩}
    simp only [l, mask] at hu
    split at hu
    next h => exact hk.inside h.2
    next => exact (hu rfl).elim
  · intro u
    simp only [l, mask]
    split
    · exact hd.jump u
    · exact .zero
  · intro u
    simp only [h, mask]
    split
    · exact hd.high u ‹_›
    · exact .zero
  · intro u hu
    exact ite_eq_right (not_not.mpr hu)
  · apply Price.neg
    intro u
    simp only [m, mask]
    split
    next hu => exact hd.upper u hu.1 (hk.out hj hu.2)
    next => exact .zero
  · intro he0
    have hs := he.silent hd.aboard he0 (hd.quiet he0)
    rw [neg_eq_zero]
    constructor
    · funext u
      simp only [h, mask, Pi.zero_apply]
      split
      · exact (he.narrow.high_out hd.aboard.thin ‹_›).zero hs
      · rfl
    · funext u
      simp only [m, mask, Pi.zero_apply]
      split
      next hu => exact (hk.out hj hu.2).zero hs
      next => rfl
  · funext u
    by_cases hu : u ∈ LowMark s
    · by_cases hu' : u ∈ Mark.box k <;> simp [m,l,h,mask,hu,hu']
    · simp [m,l,h,mask,hu]

/-- Check the residuals at the end of a step. -/
private theorem restore {d' : a.Dock} {y : Ribbon} {δ} {k : Zed}
    (hm : e.Motion s w p x d d') (hq : e.Quiet d')
    (hw : d.width ≤ d'.width) (hk : Boundary d'.width k)
    (ht : Trade s a p x e.mass e.coupon d.toGame (e.pawn p d) δ d'.toGame)
    (hs : e.Shipment s p x k y δ)
    (py : Price (signal s + bondFee s + x (-1)) y)
    (hj : e.jump d' = e.out d' - e.out d - y) :
    e.Funded s w none (fun o => x o + gain s) (z + gain s) d' := by
  have hc := he.costs hm
  have pu (u) (hu : Outside d'.width u) :
      Price (signal s + slack s / 2 + x (-1)) ((e.out d' - e.out d) u - e.packet δ u) :=
    hc.upper _ hs.lifts ht.turn _ (hu.smaller hw) hu
  refine ⟨hm.after, hq, hd.window.raise (gain_pos s).le, ?_, ?_, ?_, ?_⟩
  · intro i
    have hp := hc.pay i
    rw [ht.cleared, sub_zero] at hp
    exact hp.mono (pay_gain s (a.team i) x)
  · rw [hj]
    exact (hc.all.mono (by stamp_calc s.weight_pos [hd.window.high])).sub
      (py.mono (by stamp_calc s.weight_pos [hd.window.high]))
  · intro u hu
    have po := he.narrow.high_out hm.after.thin hu
    rw [hj, Pi.sub_apply, ← sub_add_sub_cancel _ (e.packet δ u)]
    apply Price.add
    · exact (pu u po).mono (by stamp_calc s.weight_pos [])
    · exact ((hs.price u).mono (by stamp_calc s.weight_pos [])).sub
        ((py u).mono (by stamp_calc s.weight_pos []))
  · intro u hu ho
    rw [hj, Pi.sub_apply, ← hs.delivers u hu (fun hu => ho (hk.inside hu))]
    exact (pu u ho).mono (by stamp_calc s.weight_pos [])

/-- One solver step buys a shipment. The new data use badge plus low
and script minus high, and the triple trade provides the new wave
data. -/
theorem step [GenericTheory] :
    ∃ d', e.Funded s w none (fun o => x o + gain s) (z + gain s) d' ∧
      Price z (d'.badge - d.badge) := by
  obtain ⟨j,hj,hj'⟩ := exists_between hd.aboard.thin
  have hw := hd.aboard.wide.trans_lt hj
  obtain ⟨k,hk⟩ := Boundary.exists (he.narrow.pos.trans hw)
  obtain ⟨l,h,y,hl,pl,hh,ph,high,hy,py,quiet,splitEq⟩ := partition he hd hj hk
  obtain ⟨δ,hs⟩ := he.ship hd.window.toOpen hw hj' hk hy py (fun hn => (quiet hn).2)
  have bid : Bid s a p x e.mass e.coupon d.toGame (e.pawn p d) δ :=
    ⟨hd.window.toOpen, he.album, he.mass, he.coupons, hd.aboard.toAdmissible,
      he.lifts_pawn hd.aboard, hd.pay, hs.lifts, hs.price_new, hs.price_old⟩
  obtain ⟨g,ht⟩ := bid.trade

  let d' : a.Dock := ⟨g, j, d.badge + l, d.script - h⟩
  have el : d'.badge - d.badge = l := add_sub_cancel_left _ _
  have eh : d'.script - d.script = -h := sub_sub_cancel_left _ _
  have plc := pl.mono hd.window.low
  have hx := hd.window.nonneg (-1)
  have ha : a.Aboard s w none d' :=
    { toAdmissible := ht.game
      wide := hw.le
      thin := hj'
      badge := (hd.aboard.badge.wider hj.le).add hl
      price_badge := hd.aboard.price_badge.add (plc.mono (le_add_of_nonneg_right hx))
      script := hd.aboard.script.sub hh
      high := by
        intro u hu
        change d.script u - h u = 0
        rw [hd.aboard.high u hu, high u hu, sub_zero]
      price_script := hd.aboard.price_script.sub (ph.mono (le_add_of_nonneg_right hx)) }
  have hq : e.Quiet d' := by
    intro hn
    change d.script - h = 0
    rw [hd.quiet hn, (quiet hn).1, sub_zero]
  have hm : e.Motion s w p x d d' :=
    ⟨hd.window.toSplit, ht.steps, hd.aboard, ha, ht.compensates, by rwa [el],
      by rw [eh]; exact ph.neg⟩
  refine ⟨d', restore he hd hm hq hj.le hk ht hs py ?_, by rwa [el]⟩
  rw [out, out, sub_sub_sub_comm, add_sub_add_comm, el, eh, splitEq, sub_neg_eq_add, add_assoc]
  rw [sub_add_eq_add_sub, sub_sub_sub_cancel_right, add_sub_cancel_right]

/-! ## Rounding and solving -/

omit hd

private theorem round (ha : a.Aboard s w none d) :
    ∃ v, Lifts v ∧ Price (s.fy s.meshCost) (v-d.vel) ∧
    (∀ i, IntK ((e.carrier i + v i) / s.mesh)) ∧
    Pod.Annihilates a.toBook v ∧ (∀ i, a.team i = .tanner → v i = 0) := by
  have hr h (hh : ReserveLock h) :
      (a.lock h).dot (e.carrier + d.vel) = 0 := by
    rw [Word.dot_add, he.lock_dot he.carrier_ann h hh, he.lock_dot ha.ann h hh, add_zero]
  have ht i (hi : a.team i = .tanner) : (e.carrier + d.vel) i = 0 := by
    rw [Pi.add_apply, he.carrier_zero i hi, ha.fixed i hi, add_zero]
  obtain ⟨u,lu,pu,mu,au,fu⟩ := velocity_round he.stage he.album.toStructural
    (he.carrier_lifts.add ha.lifts_vel) hr ht
  refine ⟨u-e.carrier, lu.sub he.carrier_lifts, by rwa [sub_sub], ?_, ?_, ?_⟩
  · intro i
    rw [Pi.sub_apply, add_sub_cancel]
    exact mu i
  · intro n hn
    rw [Word.dot_sub, au n hn, he.carrier_ann n hn, sub_zero]
  · intro i hi
    rw [Pi.sub_apply, fu i hi, he.carrier_zero i hi, sub_zero]

/-- Switch the final velocity to its rounded version. -/
private theorem land (ha : a.Aboard s w none d) (hq : e.Quiet d)
    (hp : Price (tolerance s) (e.pawn none d))
    (hj : Price (tolerance s) (e.jump d)) :
    ∃ d', e.Landed s w d' ∧ d'.badge = d.badge := by
  obtain ⟨v,lv,pv,mesh,ann,fixed⟩ := round he ha
  let d' := { d with vel := v }
  have pvel (i) :
      Price (velPay s (a.side i) + tolerance s) (v i - d.vel i) :=
    (pv i).mono (mesh_vel s _)
  have ha' : a.Aboard s w none d' :=
    { ha with
      lifts_vel := lv
      ann := ann
      fixed := fixed
      zero_vel := by intro i h; contradiction
      price_vel := by
        intro i
        change Price _ (v i)
        rw [← sub_add_cancel (v i) (d.vel i)]
        exact ((pvel i).mono (le_add_of_nonneg_right (tol_pos s).le)).add (ha.price_vel i) }
  have hm : e.Motion s w none (fun _ => tolerance s) d d' :=
    { toSplit := split_flat s (tol_pos s).le
      vel := pvel
      fraction := by
        intro i
        change Price _ (a.fraction d.toGame i - _)
        rw [sub_self]; exact .zero
      before := ha
      after := ha'
      badge := by change Price _ (d.badge - _); rw [sub_self]; exact .zero
      script := by change Price _ (d.script - _); rw [sub_self]; exact .zero
      compensates := by
        intro i hi
        rw [show d'.toGame.power = d.toGame.power from rfl]
        simp only [sub_self, mul_zero, integralZ_zero, neg_zero] }
  have hc := he.costs hm
  refine ⟨d', ⟨ha',hq,mesh,?_,?_⟩, rfl⟩
  · intro i
    have h := hc.pay i
    rw [shadow_power, ite_eq_right (by nofun), show d'.toGame.power = d.toGame.power from rfl,
      sub_self, mul_zero, add_zero] at h
    have h₁ : 0 ≤ sidePower s (a.side i) - 0.5 * bondFee s :=
      (add_nonneg (floor_pos s _).le (gain_pos s).le).trans (earn s (a.team i))
    have h₂ : Price (tolerance s) (d'.vel i - d.vel i) :=
      (pvel i).mono (le_add_of_nonneg_left (vel_pos s _).le)
    simpa only [sub_add_cancel] using (h.mono (le_add_of_nonneg_left h₁)).add ((hp i).add h₂)
  · have h := hc.all
    rw [out, out, show d'.script = d.script from rfl, sub_sub_sub_cancel_right,
      show d'.badge = d.badge from rfl, add_sub_add_right_eq_sub] at h
    rw [← sub_add_cancel (e.jump d') (e.jump d)]
    exact (h.mono (by stamp_calc s.weight_pos [])).add hj

variable [GenericTheory]
include hd

private theorem many (n : ℕ) (hn : ∀ o, tolerance s ≤ x o + n * gain s) :
    ∃ d', e.Landed s w d' ∧ Price z (d'.badge - d.badge) := by
  induction n generalizing p x z d with
  | zero =>
    obtain ⟨d',hd',hb⟩ := step he hd
    have hx (o) : tolerance s ≤ x o + gain s := by
      simpa only [Nat.cast_zero, zero_mul, add_zero] using
        add_le_add (hn o) (gain_pos s).le
    have hp : Price (tolerance s) (e.pawn none d') := fun i =>
      (hd'.pay i).mono ((hx _).trans (le_add_of_nonneg_left (floor_pos s _).le))
    have hz := (hx _).trans ((le_add_of_nonneg_left (badge_pos s).le).trans hd'.window.low)
    obtain ⟨r,hr,hb'⟩ := land he hd'.aboard hd'.quiet hp (hd'.jump.mono hz)
    exact ⟨r, hr, by rwa [hb']⟩
  | succ n ih =>
    obtain ⟨d',hd',hb⟩ := step he hd
    rw [Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)] at hn
    obtain ⟨r,hr,hb'⟩ := ih hd' (by simpa only [add_assoc] using hn)
    exact ⟨r, hr, sub_add_sub_cancel r.badge d'.badge d.badge ▸
      (hb'.mono (le_add_of_nonneg_right (gain_pos s).le)).add hb⟩

/-- Solve from any funded position. In particular, the conservative
badge precision retained through solving does not depend on the
width losses. -/
theorem solve :
    ∃ d', e.Landed s w d' ∧ Price z (d'.badge - d.badge) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (tolerance s / gain s)
  exact many he hd n fun o =>
    ((div_lt_iff₀ (gain_pos s)).mp hn).le.trans (le_add_of_nonneg_left (hd.window.nonneg o))

end Exchange
end

/-!
# Funding the solves

Here we set solver parameters for seed, insertion, pilot motion
(ADS `janchor`). Besides getting back to tolerance we want a
**specific** price for the change in the jump badge.

* On seed, use the coarse position bound.
* On either insertion, use the sharp jump precision. On Tanner
  insertion, restrict R motion to the extent allowed by the split.
* On a pilot move at price δ, charge each side according to δ
  compared with the power price on that side (or charge nothing,
  whichever is more). This is enough: on a side where δ is too
  small to even cover power, **only solos** can have appeared.
  They can pay into velocity at full price; no power adjustment is
  required against their own payroll.

The hypotheses separate clearly the estimates to get from the
equations.
-/

open ZoomCalc
open scoped FastAdd

open Pod.Duty Soft
open Anchor (Step)

variable [Zoom] [Request] [Design] [Forecast]

/-! ## Parameter lemmas -/

section

variable (s : Stage)

/-- Price on badge change at a new step. -/
abbrev birthPrice (t : Step) :=
  t.insert s.toParams + 0.01 * s.rCost

/-- Price on badge change at pilot motion. -/
abbrev movePrice (δ : ℝ) := δ + 1.5 * s.rCost

theorem badge_allowance : badgePay s ≤ 4 * s.rCost - slack s := by
  stamp_calc s.weight_pos []

theorem birth_seed : birthPrice s .solo ≤ badgePay s := by
  rw [birthPrice, Step.insert]
  stamp_calc s.weight_pos []

/-! ### Insertion -/

def Incoming : Step → Team → Prop
  | .reserve => (· = .reserve)
  | .tanner => (· = .tanner)
  | .solo => fun _ => False

abbrev limit := 4 * s.tCost - (signal s + slack s)

abbrev sharp (x : ℤˣ → ℝ) :=
  4 * s.rCost - slack s + x (-1)

private theorem insert_split {t g} (h : Incoming t g) :
    ∃ x, Split s (some g) x ∧ x 1 = 0 ∧ birthPrice s t ≤ sharp s x := by
  have hp : 0 ≤ limit s := by stamp_calc s.weight_pos []
  cases t with
  | solo => exact h.elim
  | reserve =>
    change g = .reserve at h
    subst g
    refine ⟨fun _ => 0, { split_flat s le_rfl with pending := ?_ }, rfl, ?_⟩
    · rintro _ he; cases he
      exact ⟨by rintro (h|h) <;> contradiction, rfl⟩
    · rw [birthPrice, Step.insert]
      stamp_calc s.weight_pos []
  | tanner =>
    change g = .tanner at h
    subst g
    let x (o : ℤˣ) := if o = 1 then 0 else limit s
    refine ⟨x, ?_, rfl, ?_⟩
    · refine
        { nonneg := fun o => ?_
          pending := ?_
          order := hp
          spread := ?_ }
      · unfold x
        split
        · exact le_rfl
        · exact hp
      · rintro _ he; cases he
        exact ⟨by rintro (h|h) <;> contradiction, rfl⟩
      · change _ + limit s ≤ _ + 0
        rw [limit, add_sub_cancel, add_zero]
    · rw [birthPrice, Step.insert]
      change _ ≤ _ + limit s
      stamp_calc s.weight_pos []

theorem wage_upper (g : Team) : wageFloor s g ≤ sidePower s g.side := by
  refine sub_le_self _ ?_
  split <;> stamp_calc s.weight_pos []

theorem side_le (o : ℤˣ) : sidePower s o ≤ 2 * s.tCost := by
  rcases Int.units_eq_one_or o with rfl|rfl
  · exact le_rfl
  · rw [sidePower_neg_side]
    stamp_calc s.weight_pos []

theorem wage_tol (g : Team) : wageFloor s g + limit s ≤ tolerance s :=
  (add_le_add ((wage_upper s _).trans (side_le s _)) le_rfl).trans
    (by stamp_calc s.weight_pos [])

/-! ### Pilot motion -/

def Appears (t : Step) : Team → Prop
  | .reserve => t ≠ .solo
  | .tanner => t = .tanner
  | .soloR | .soloT => True

def charge (δ : ℝ) (o : ℤˣ) :=
  max (δ - sidePower s o - 3 * slack s) 0

abbrev flex (δ : ℝ) := 2 * s.rCost + δ - 4 * slack s

private theorem charge_neg (δ) :
    charge s δ (-1) = max (δ - 2 * s.rCost - 3 * slack s) 0 := rfl

private theorem charge_pos (δ) :
    charge s δ 1 = max (δ - 2 * s.tCost - 3 * slack s) 0 := rfl

theorem step_floor (t : Step) :
    1.5 * s.rCost ≤ t.floor s.toParams - s.fy 1 := by
  cases t <;> rw [Step.floor] <;> stamp_calc s.weight_pos []

theorem charge_window {δ} (hδ : 1.5 * s.rCost ≤ δ) :
    Window s none (charge s δ) (flex s δ) where
  nonneg _ := le_max_right _ _
  pending := by intro _ e; contradiction
  order := by
    rw [charge_pos, charge_neg]
    exact max_le_max (by stamp_calc s.weight_pos []) le_rfl
  spread := by
    rw [charge_neg, charge_pos, add_max, add_max]
    exact max_le_max (by stamp_calc s.weight_pos []) (by stamp_calc s.weight_pos [])
  low := by
    rw [charge_neg, add_max]
    exact max_le (by stamp_calc s.weight_pos []) (by stamp_calc s.weight_pos [hδ])
  high := by
    rw [charge_neg, add_max]
    exact le_max_of_le_left (by stamp_calc s.weight_pos [])

theorem upper_charge {δ} (hδ : 1.5 * s.rCost ≤ δ) :
    bondFee s + charge s δ (-1) ≤ δ - slack s := by
  rw [charge_neg, add_max]
  exact max_le (by stamp_calc s.weight_pos []) (by stamp_calc s.weight_pos [hδ])

private theorem nonbase_appears {t g} (hg : Appears t g) (h : ¬BaseTeam g) :
    sidePower s g.side + slack s ≤ t.floor s.toParams - s.fy 1 := by
  cases g with
  | soloR => exact (h (.inl rfl)).elim
  | soloT => exact (h (.inr rfl)).elim
  | reserve =>
    change 2 * s.rCost + _ ≤ _
    cases t with
    | solo => exact (hg rfl).elim
    | reserve | tanner => rw [Step.floor]; stamp_calc s.weight_pos []
  | tanner =>
    change t = .tanner at hg
    change 2 * s.tCost + _ ≤ _
    rw [hg, Step.floor]
    stamp_calc s.weight_pos []

theorem pay_charge {t g δ} {v : K}
    (hδ : t.floor s.toParams - s.fy 1 ≤ δ) (hg : Appears t g)
    (hp : Price (δ - slack s) v) (hs : BaseTeam g → Price (wageFloor s g) v) :
    Price (wageFloor s g + charge s δ g.side) v := by
  rw [charge]
  rcases max_choice (δ - sidePower s g.side - 3 * slack s) 0 with e|e
  · rw [e]
    exact hp.mono (by stamp_calc s.weight_pos [wage_upper s g])
  · rw [e, add_zero]
    by_cases h : BaseTeam g
    · exact hs h
    · exact hp.mono ((wage_upper s g).trans (le_sub_iff_add_le.mpr
        ((nonbase_appears s hg h).trans hδ)))

end

variable {s : Stage} {a : Album} {e : Exchange a} {w : ℝ} {d : a.Dock}

namespace Exchange

variable [GenericTheory] (he : e.Audit s w)
include he

private theorem depart {p x z q}
    (ha : a.Aboard s w p d)
    (hq : e.Quiet d) (hw : Window s p x z)
    (hp : ∀ i, Price (wageFloor s (a.team i) + x (a.side i)) (e.pawn p d i))
    (hj : Price z (e.jump d))
    (hu : ∀ u, Outside d.width u →
      Price (signal s + bondFee s + x (-1)) (e.jump d u))
    (hz : q ≤ z) :
    ∃ d', e.Landed s w d' ∧ Price q (d'.badge - d.badge) := by
  have hf : e.Funded s w p x z d :=
    ⟨ha, hq, hw, hp, hj,
      fun _ h => (hu _ (he.narrow.high_out ha.thin h)).mono (by stamp_calc s.weight_pos []),
      fun _ _ k => hu _ k⟩
  obtain ⟨d',hd',hb⟩ := solve he hf
  exact ⟨d', hd', hb.mono hz⟩

/-- Seed from the coarse width and payroll estimates. -/
theorem seed
    (ha : a.Aboard s w none d) (hl : ¬e.live) (hq : e.Quiet d)
    (hp : ∀ i, Price (wageFloor s (a.team i)) (e.pawn none d i))
    (hj : Price (badgePay s) (e.jump d)) :
    ∃ d', e.Landed s w d' ∧ Price (birthPrice s .solo) d'.badge := by
  have hw : Window s none (fun _ => 0) (badgePay s) :=
    ⟨split_flat s le_rfl, (add_zero _).le, by simpa only [add_zero] using badge_allowance s⟩
  obtain ⟨d',hd',_⟩ := depart he ha hq hw (by simpa only [add_zero]) hj
    (fun u hu => by rw [hu.zero (he.silent ha hl (hq hl))]; exact .zero) le_rfl
  exact ⟨d', hd', hd'.aboard.price_badge.mono (birth_seed s)⟩

/-- Insert a team into a solved state. Here `d` is understood to
be the old data transported to the extended catalog, with `g`
still pending. -/
theorem advance {t g} (h : Incoming t g)
    (ha : a.Aboard s w (some g) d) (hq : e.Quiet d)
    (hop : ∀ i, a.team i ≠ g → Price (tolerance s) (e.pawn (some g) d i))
    (hnp : ∀ i, a.team i = g → Price (wageFloor s g) (e.pawn (some g) d i))
    (hj : Price (tolerance s) (e.jump d)) :
    ∃ d', e.Landed s w d' ∧ Price (birthPrice s t) (d'.badge - d.badge) := by
  obtain ⟨x,hx,hx1,hz⟩ := insert_split s h
  have hlo : x (-1) ≤ limit s :=
    le_sub_iff_add_le'.mpr (by simpa only [hx1, add_zero] using hx.spread)
  have hx' (o) : x o ≤ limit s := by
    rcases Int.units_eq_one_or o with rfl|rfl
    · exact hx.order.trans hlo
    · exact hlo
  have hw : Window s (some g) x (sharp s x) :=
    ⟨hx, add_le_add (badge_allowance s) le_rfl, le_rfl⟩
  refine depart he ha hq hw ?_ ?_ ?_ hz
  · intro i
    by_cases hi : a.team i = g
    · rw [show a.side i = (a.team i).side from rfl, hi, (hx.pending g rfl).2, add_zero]
      exact hnp i hi
    · exact (hop i hi).mono ((add_le_add le_rfl (hx' _)).trans (wage_tol s _))
  · exact hj.mono (by stamp_calc s.weight_pos [hlo])
  · exact fun _ _ => (hj _).mono (by stamp_calc s.weight_pos [hlo])

/-- Start from residuals after a pilot move. -/
theorem move {t δ}
    (hδ : t.floor s.toParams - s.fy 1 ≤ δ) (ht : ∀ i, Appears t (a.team i))
    (ha : a.Aboard s w none d) (hq : e.Quiet d)
    (hp : Price (δ - slack s) (e.pawn none d))
    (hs : ∀ i, BaseTeam (a.team i) → Price (wageFloor s (a.team i)) (e.pawn none d i))
    (hj : Price (2 * s.rCost + δ - slack s) (e.jump d))
    (hu : ∀ u, Outside d.width u → Price (signal s + δ - slack s) (e.jump d u)) :
    ∃ d', e.Landed s w d' ∧ Price (movePrice s δ) (d'.badge - d.badge) := by
  have hδ' := (step_floor s t).trans hδ
  refine depart he ha hq (charge_window s hδ')
    (fun i => pay_charge s hδ (ht i) (hp i) (hs i))
    (hj.mono (by stamp_calc s.weight_pos [])) ?_ (by stamp_calc s.weight_pos [])
  intro u ho
  apply (hu u ho).mono
  rw [add_assoc, add_sub_assoc]
  exact add_le_add le_rfl (upper_charge s hδ')

end Exchange

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Cabin
