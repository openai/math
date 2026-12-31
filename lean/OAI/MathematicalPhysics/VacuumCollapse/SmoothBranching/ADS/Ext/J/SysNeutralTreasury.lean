module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Cabin.SysNeutralRegatta

/-!
# The actual treasury

ADS stationary data and the neutral equations.

The solver and the training transitions of `Regatta` came with goals on
economic estimates (`Charter`, `Treasury`). We discharge these using in
particular the full Mint contract on the balanced pieces.
We get `Trainer.Alliance`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Cabin
open scoped StampCalc

open ZoomCalc
open scoped FastAdd

open scoped ZoomCalc.Tablet ComplexConjugate
open Pod Pod.Duty Soft
variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {G : Rest} {w : ℝ} {S : Seats} {t : Anchor.Step}
variable {p : Option Team} {x : ℤˣ → ℝ} {r r' : S.Dock}

/-! ## Estimating low coordinates by tests -/

theorem low_price [RoundKit] [GenericTheory]
    {u : Ribbon} (pad : Padded u) (free : keep s 0 u = u)
    {q : ℝ} (prices : ∀ v, Det.Eligible s 0 v → Price 0 v → Price q (omega u v))
    {a} (ha : a ∈ LowMark s) :
    Price q (u a) := by
  by_cases f : Free s 0 a
  swap
  · rw [← free, keep, mask, ite_eq_right f]
    exact .zero
  have bound : Boundary (freqLow s) (Soft.spool s) :=
    Classical.epsilon_spec (Boundary.exists (by stamp_calc s.weight_pos []))
  let v : Ribbon := Pi.single a (-1)
  have off {j} (ne : j ≠ a) : v j = 0 := Pi.single_eq_of_ne ne _
  have pv : Pad (freqLow s) v := pad_single (bound.inside ha) _
  have hv : keep s 0 v = v := by
    funext j
    rw [keep, mask]
    split
    · rfl
    next h => exact (off (fun e : j = a => h (e ▸ f))).symm
  have el : Det.Eligible s 0 (spin v) :=
    ⟨s.allows_zero, rfl, pv.spin, by rw [keep_spin, hv]⟩
  have price : Price 0 v := by
    intro j
    rw [show v j = _ from Pi.single_apply ..]
    split
    · exact Price.one.neg
    · exact .zero
  have hp := prices (spin v) el (price_spin price)
  let k : Mark.box (Soft.spool s) := ⟨a, ha⟩
  rw [omega, spin_spin, pad.dot_eq pv.neg.padded, tabInt_single k] at hp
  · simpa [k, v] using hp
  · intro j hj
    rw [Pi.neg_apply, off (fun e : j.val = a => hj (Subtype.ext e)), neg_zero, mul_zero]
  · intro j hj
    rw [Pi.neg_apply, off (fun e : j = a => hj (e ▸ ha)), neg_zero, mul_zero]

variable [Casting]

/-! ## Voice of the coupons

Compensation means variations on solos exactly refund the orders
arising from power variations on non-solos. Use the support of the
coupon matrix to take just one side.

On integrating those variations against the response we thus get
the same cancellation as in the estimate for each coupon.
-/

abbrev changeFee (s : Stage) (x : ℤˣ → ℝ) :=
  4 * s.rCost - slack s / 2 + x (-1)

namespace Cruise

private def diff (o : ℤˣ) (r r' : S.Dock) (i : S.Wave) : K :=
  if S.side i = o then r'.power i - r.power i else 0

private def purchase (o : ℤˣ) (r r' : S.Dock) (i : S.Wave) : K :=
  if (S.team i).single then 0 else diff o r r' i

variable (h : Cruise S s G w t p x r r')
include h

theorem power (i) :
    Price (payout s (S.weight i) - s.volume + x (S.side i))
      (r'.power i - r.power i) :=
  h.before.valid.sub_power h.before.toAdmissible h.after.toAdmissible (h.fraction i)

private theorem lifts_purchase (o) : Lifts (purchase o r r') :=
  (h.before.valid.lifts_team.standard (fun t => t.single = true)).if_then_else (.const _)
    ((h.before.valid.lifts_side.eq (.const o)).if_then_else
      (h.after.lifts_power.sub h.before.lifts_power) (.const _))

private theorem tube (i) :
    r'.power i - r.power i =
      (if (S.team i).single then 0 else r'.power i - r.power i) -
        ∫ᶻ j, S.fill j i * (r'.power j - r.power j) ∂tabZ S.Wave := by
  split
  next hi => rw [zero_sub, ← h.compensates i ((base_iff _).mpr hi)]
  next hi =>
    have hz j : S.fill j i = 0 :=
      of_not_not (fun ne => hi (h.before.stock.support _ _ ne).2.1)
    simp only [hz, zero_mul, integralZ_zero, sub_zero]

private theorem spends (o i) :
    diff o r r' i =
      purchase o r r' i - ∫ᶻ j, S.fill j i * purchase o r r' j ∂tabZ S.Wave := by
  by_cases hi : S.side i = o
  · have ho : purchase o r r' i =
        if (S.team i).single then 0 else r'.power i - r.power i := by
      rw [purchase, diff, ite_eq_left hi]
    rw [diff, ite_eq_left hi, ho]
    refine (h.tube i).trans (congrArg (_ - ·) (integralZ_congr fun j _ => ?_))
    by_cases e : S.fill j i = 0
    · rw [e, zero_mul, zero_mul]
    obtain ⟨hn, _, he⟩ := h.before.stock.support _ _ e
    rw [purchase, ite_eq_right hn, diff, ite_eq_left (he.symm.trans hi)]
  · have ho j : S.fill j i * purchase o r r' j = 0 := by
      by_cases e : S.fill j i = 0
      · rw [e, zero_mul]
      obtain ⟨hn, _, he⟩ := h.before.stock.support _ _ e
      rw [purchase, ite_eq_right hn, diff, ite_eq_right (ne_of_eq_of_ne he.symm hi), mul_zero]
    simp only [ho, integralZ_zero, sub_zero]
    rw [purchase, diff, ite_eq_right hi, ite_self]

variable [GenericTheory]

private theorem record (o) {R : S.Wave → KC} (lr : Lifts R) :
    (∫ᶻ i, diff o r r' i • R i ∂tabZ S.Wave) =
      ∫ᶻ i, purchase o r r' i • (R i - ∫ᶻ j, S.fill i j • R j ∂tabZ S.Wave) ∂tabZ S.Wave := by
  simp only [h.spends o, sub_smul, ← integralZ_smul_const, smul_sub,
    ← integralZ_smul, integralZ_sub]
  rw [tabInt_swap]
  · refine congrArg (_ - ·) (integralZ_congr fun i _ => integralZ_congr fun j _ => ?_)
    rw [mul_comm, mul_smul]
  · exact (((LiftsOn.id.snd.pair LiftsOn.id.fst).post h.before.stock.lifts_fill).mul
      (LiftsOn.id.snd.post (h.lifts_purchase o))).smul (LiftsOn.id.fst.post lr)

/-- The charge from cancellation. -/
theorem cancel (o) {v} (el : Det.Eligible s 0 v) (hp : Price 0 v) :
    Price (changeFee s x)
      (∫ᶻ i, (if S.side i = o then r'.power i - r.power i else 0) • S.response s G v i
        ∂tabZ S.Wave) := by
  have f : changeFee s x ≤
      -s.volume + (sidePower s o - s.volume + x o + s.fy (s.v 230.07)) := by
    rcases Int.units_eq_one_or o with rfl|rfl
    · rw [sidePower_pos_side]
      stamp_calc s.weight_pos [h.spread]
    · rw [sidePower_neg_side]
      stamp_calc s.weight_pos []

  have lr := h.before.stock.lifts_response v el
  change Price _ (∫ᶻ i, diff o r r' i • S.response s G v i ∂tabZ S.Wave)
  rw [h.record o lr]
  refine (price_tabInt h.before.valid.wave_card ?_ (fun i => ?_)).mono f
  · exact (h.lifts_purchase o).smul (lr.sub (LiftsOn.tabInt
      (h.before.stock.lifts_fill.smul (LiftsOn.id.snd.post lr))))
  · rw [purchase]
    split
    · rw [zero_smul]; exact .zero
    next hi =>
      refine Price.smul ?_ (h.before.stock.cancel v i el hp hi)
      rw [diff]
      split
      next he =>
        have hs := payout_nonbase s (S.weight i) (fun g => hi ((base_iff _).mp g))
        rw [← he]
        exact (h.power i).mono (add_le_add (sub_le_sub hs le_rfl) le_rfl)
      next => exact .zero

end Cruise

/-! ## Overhead on payroll caused by unbalanced terms -/

variable [ResetKit]

def balance (S : Seats) (s : Stage) (G : Rest) (r : S.Dock) (o : ℤˣ) :=
  (r.tree s G).tally s.shelves (S.foil o)

def tip (S : Seats) (s : Stage) (G : Rest) (r : S.Dock) (i : S.Wave) : K :=
  ((r.invoice s G s.shelves - balance S s G r (S.side i)).pay 0 (1, i)).re

def payDiff (S : Seats) (s : Stage) (G : Rest) (r : S.Dock) (i : S.Wave) : K :=
  tip S s G r i / r.power i

def feeDebt (S : Seats) (s : Stage) (G : Rest) (r : S.Dock) (i : S.Wave) : K :=
  ((balance S s G r (S.side i)).pay 0 (1, i)).re / r.power i -
    (S.bias s G i + r.vel i + S.swapRate s G i * r.power (S.bond i))

omit [Casting] in
theorem debt_split (i) :
    debt S s G r i = feeDebt S s G r i + payDiff S s G r i := by
  rw [debt, Book.Dock.payroll, feeDebt, payDiff, tip]
  change _ = _ + KC.re (_ - _) / _
  rw [KC.sub_re, sub_div]
  abel

variable [GenericTheory] [BookTheory] [ColdTheory] [ResetTheory]

omit [GenericTheory] [BookTheory] [ColdTheory] [ResetKit] [ResetTheory] in
theorem Boarding.low (h : Boarding S s G w t p r) (i) (hi : p ≠ some (S.team i)) :
    Low (payout s (S.weight i) + s.volume) (r.power i) :=
  h.low_payout h.valid.toPriced i hi

theorem Boarding.diff (h : Boarding S s G w t p r) (i) (hi : p ≠ some (S.team i)) :
    Price (sidePower s (S.side i)) (payDiff S s G r i) := by
  have hp := h.voyage.pay_residual le_rfl 0 (1, i)
  rw [Pi.zero_apply, add_zero] at hp
  refine (hp.re.div (h.low i hi)).mono ?_
  unfold Book.side
  stamp_calc s.weight_pos [payout_surplus s (S.weight i), payout_nonneg s (S.weight i)]

theorem Cruise.tip_price (h : Cruise S s G w t p x r r') (i) :
    Price (deposit s (S.side i) - s.fy 1 + x (S.side i))
      (tip S s G r' i - tip S s G r i) := by
  have hp := h.voyage.pay_residual le_rfl 0 (1, i)
  rw [tally_difference, tally_difference, sub_sub_sub_comm] at hp
  rw [tip, tip, ← KC.sub_re]
  exact hp.re

theorem Cruise.price_diff (h : Cruise S s G w t p x r r') (i) (hi : p ≠ some (S.team i)) :
    Price (payFee s (S.side i) + x (S.side i))
      (payDiff S s G r' i - payDiff S s G r i) := by
  have hl := h.after.low i (by simp)
  have alg :
      payDiff S s G r' i - payDiff S s G r i =
        (tip S s G r' i - tip S s G r i) / r'.power i -
          (payDiff S s G r i * (r'.power i - r.power i)) / r'.power i := by
    rw [payDiff, ← sub_div, mul_sub, payDiff,
      div_mul_cancel₀ _ (h.before.low i hi).ne_zero, sub_sub_sub_cancel_right,
      sub_div, mul_div_cancel_right₀ _ hl.ne_zero]
  rw [alg]
  refine (((h.tip_price i).div hl).mono ?_).sub
    ((((h.before.diff i hi).mul (h.power i)).div hl).mono (by stamp_calc s.weight_pos []))
  unfold Book.side
  stamp_calc s.weight_pos [payout_surplus s (S.weight i), payout_nonneg s (S.weight i)]

/-! ## Clearing the invoice -/

namespace Boarding

section

variable (h : Boarding S s G w t p r)
include h

theorem smooth : Bill.Smooth s (r.invoice s G s.shelves) :=
  voice_smooth h.prism h.row le_rfl

theorem real : Bill.Real s (r.invoice s G s.shelves) :=
  voice_real h.prism h.row le_rfl h.row_real

theorem rev : Bill.Reversible s (r.invoice s G s.shelves) :=
  voice_rev h.prism h.row le_rfl h.row_rev

theorem data : JumpData s s.bandN (r.jump s G) :=
  ⟨h.smooth.jump _, h.smooth.free _,
   by simpa only [Book.Dock.jump, neg_zero] using (h.real.jump 0).symm,
   by simpa only [Book.Dock.jump, neg_zero] using (h.rev.jump 0).symm⟩

end

variable (h : Boarding S s G w t none r)
include h

omit [GenericTheory] in
theorem runs {q : Path S.toBook} (hq : q.Allowed s) {i} (hi : i ≠ 0) :
    r.invoice s G s.shelves i q = 0 := by
  have hb := h.valid.toStructural
  refine Eq.trans (settle_congr ?_) (settle_zero ..)
  intro d hd m hm
  by_contra ne
  obtain ⟨hn, ht⟩ := mul_ne_zero_iff.mp ne
  have hue := hb.decoding.cue_pure ((neutralGate hb).mask hd hm hn).2
  rw [hue, sub_zero] at ht
  exact hi (((h.harvest hd).support _ _ _ hq ht).dc (d.dry_empty) (row_dc r))

theorem drops {k} (hn : s.m.v 233 ≤ k) (hk : k ≤ s.shelves)
    {q : Path S.toBook} (hq : q.Allowed s)
    (hp : Price (tolerance s) (r.invoice s G s.shelves 0 q))
    (i) :
    Price (s.fy (s.v 231.99)) (r.invoice s G k i q) := by
  have he : Price (tolerance s) (r.invoice s G s.shelves i q) := by
    by_cases hi : i = 0
    · rwa [hi]
    · rw [h.runs hq hi]; exact .zero
  rw [← sub_sub_cancel (r.invoice s G s.shelves i q) (r.invoice s G k i q)]
  exact (he.sub (tail_price h.voyage (neutralGate h.valid.toStructural) hn hk i hq)).mono
    (by stamp_calc s.weight_pos [])

theorem one_color (a) :
    (r.invoice s G s.shelves).pay 0 a =
      (((r.invoice s G s.shelves).pay 0 (1, a.2)).re : KC) := by
  let P := r.invoice s G s.shelves
  have e : P.pay 0 (-1, a.2) = P.pay 0 (1, a.2) := by
    simpa only [neg_zero] using h.rev.pay 0 (1, a.2)
  have eq : P.pay 0 a = P.pay 0 (1, a.2) := by
    rcases a with ⟨u, i⟩
    rcases Int.units_eq_one_or u with rfl|rfl
    · rfl
    · exact e
  refine eq.trans ?_
  have c := (h.real.pay 0 (1, a.2)).symm
  rw [neg_zero] at c
  have c := congrArg KC.im (c.trans e)
  rw [KC.conj_im, neg_eq_self] at c
  exact KC.ext (KC.ofK_re _).symm (c.trans (KC.ofK_im _).symm)

theorem cleared
    (hj : Price (tolerance s) (r.jump s G))
    (hp : Price (tolerance s) (r.payroll s G)) {k}
    (hn : s.m.v 233 ≤ k) (hk : k ≤ s.shelves) :
    Book.Cleared s (r.invoice s G k) where
  jump i u := h.drops hn hk (q := .jump u) trivial (hj u) i
  pay i a := h.drops hn hk (q := .pay a) trivial (by
    have p0 : Price 0 (r.power a.2) :=
      (h.power_payout h.valid.toPriced a.2).mono
      (by stamp_calc s.weight_pos [payout_ge s (S.weight a.2),
        side_minimum s (S.weight a.2).side])
    have paid := (hp a.2).mul p0
    rw [Book.Dock.payroll, div_mul_cancel₀ _ (h.low _ (by simp)).ne_zero, add_zero] at paid
    change Price _ ((r.invoice s G s.shelves).pay ..)
    rw [h.one_color]
    exact paid.ofK) i

end Boarding

theorem Boarding.pay_lifts (h : Boarding S s G w t p r) :
    Lifts (payroll S s G p r) := by
  have li : Lifts (fun i => (r.invoice s G s.shelves).pay 0 (1, i)) :=
    ((LiftsOn.const 0).pair ((LiftsOn.const 1).pair .id)).post h.smooth.lifts_pay
  have lf : Lifts (forecast S s G) :=
    h.stock.lifts_bias.add (h.stock.mass.lifts.mul
      ((h.valid.lifts_bond.post h.valid.lifts_amp).pow 2))
  have sh := shadow_admissible h.valid h.toAdmissible
  refine ((h.valid.lifts_team.standard (fun t => p = some t)).if_then_else lf
    (li.re.div sh.lifts_power (fun i _ =>
      (sh.low_payout h.valid.toPriced i (by simp)).ne_zero))).congr (fun i _ => ?_)
  dsimp only
  rw [payroll, shadow_power]
  split <;> rfl

/-! ## Combining both sides -/

omit [ResetKit] [ResetTheory] [ColdTheory] [Casting] in
private theorem jump_price {b : Book} {T : Tree Empty b} {q}
    (h : Voyage s x T) (hx : Across s x)
    (fee : q ≤ signal s - s.fy 1 + x (-1))
    (price : ∀ o, Price q ((T.tally s.shelves (b.foil o)).jump 0)) :
    Price q ((T.tally s.shelves (aft b)).jump 0) := by
  let y := (T.tally s.shelves (aft b)).jump 0
  let f (o) := (T.tally s.shelves (b.foil o)).jump 0
  have hp : Price q (y - f (-1) - f 1) := (h.jump_residual le_rfl hx 0).mono fee
  rw [sub_sub] at hp
  change Price _ y
  rw [← sub_add_cancel y (f (-1) + f 1)]
  exact hp.add ((price (-1)).add (price 1))

theorem Boarding.funded (h : Boarding S s G w t p r)
    (price : ∀ o, Price (badgePay s) ((balance S s G r o).jump 0)) :
    Price (badgePay s) (r.jump s G) := by
  rw [h.jump]
  have pay := jump_price h.voyage (Across.flat s 0)
    (by rw [Pi.zero_apply]; stamp_calc s.weight_pos []) price
  exact (pay.sub h.price_badge).add (h.price_script.mono (by stamp_calc s.weight_pos []))

theorem Cruise.funded (h : Cruise S s G w t p x r r')
    (price : ∀ o, Price (changeFee s x)
      ((balance S s G r' o).jump 0 - (balance S s G r o).jump 0)) :
    Price (changeFee s x) (steerage s G r' - steerage s G r) := by
  have hp := jump_price (q := changeFee s x) h.voyage h.spread
    (by stamp_calc s.weight_pos [])
  simp only [tally_difference] at hp
  exact hp price

/-! ## Shipping orders

Take a delivery (small lock coefficients mapping to the order).
For Reserve arrival add also a nearly-signed package with zero
projected image; this gives turns for installing the waves.
-/

section
omit [ResetTheory]

def Delivers (S : Seats) (s : Stage) (G : Rest)
    (k : Zed) (y : Ribbon) (a : S.Lock → K) : Prop :=
  ∀ u, u ∈ LowMark s → u ∉ Mark.box k → parcel S s G a u = y u

namespace Venue

theorem issue (h : Venue S s G w t)
    (ho : Open p x) {k y}
    (live : t ≠ .solo →
      (∃ a, Lifts a ∧ Delivers S s G k y a ∧
        ∀ z, ReserveLock z → Price (margin s .reserve + x (-1)) (a z)) ∧
      (∃ b, Lifts b ∧ Delivers S s G k 0 b ∧
        ∀ z, ReserveLock z → Price (margin s .reserve) (b z ^ 2 - 1)))
    (off : t = .solo → y = 0) :
    ∃ δ, (market S s G t (parcel S s G)).Shipment s p x k y δ := by
  by_cases solo : t = .solo
  · have n z (hz : ReserveLock (b := S.toBook) z) : False := by
      obtain ⟨i, hi, _⟩ := h.valid.res_pair z hz
      exact h.stock.reserve i ((h.valid.lock_support _ _ hi).trans hz) solo
    refine ⟨0, .const _, fun z _ hz => (n z hz).elim, fun _ _ _ => .zero, ?_, ?_⟩
    · change Price _ (parcel _ _ _ 0)
      rw [parcel_zero]; exact .zero
    · intro u _ _
      change parcel _ _ _ 0 u = _
      rw [off solo, parcel_zero]
  obtain ⟨⟨a, la, da, pa⟩, b, lb, db, pb⟩ := live solo
  have m := margin_pos s .reserve
  by_cases he : p = some .reserve
  swap
  · exact ⟨a, la, fun _ e => (he e).elim, fun z _ => pa z,
      h.parcel_price la (fun z hz => (pa z hz).mono (le_add_of_nonneg_left m.le)), da⟩

  have z : x (-1) = 0 := (ho.pending _ he).2
  rw [z, add_zero] at pa
  have ub z hz := (nearOne_sq m (pb z hz)).price
  have u z hz := ((pa z hz).mono m.le).add (ub z hz)
  refine ⟨a + b, la.add lb, ?_, fun _ ne => (ne he).elim,
    h.parcel_price (la.add lb) (fun i hi => (u i hi).mono z.le), ?_⟩
  · intro i _ hi
    rw [← sub_add_sub_cancel ((a + b) i ^ 2) (b i ^ 2)]
    exact (square_diff (u i hi) (ub i hi) (by rw [add_sub_cancel_right]; exact pa i hi)).add (pb i hi)
  · intro j hj out
    change parcel S s G (a + b) _ = _
    rw [parcel_plus, Pi.add_apply, da j hj out, db j hj out, Pi.zero_apply, add_zero]

end Venue

/-! ## Using the mint

We discharge the estimates and decoder calls for balanced pieces
and shipping, from `MintTheory`. This completes the proof for the
treasury contract and hence the neutral alliance.
-/

variable [Det.Temper] [MintTheory]

namespace Venue

variable (h : Venue S s G w t)
include h

omit [ResetKit] [GenericTheory] [BookTheory] [ColdTheory] [Det.Temper] [MintTheory] in
set_option backward.isDefEq.respectTransparency.types false in
theorem parcel_eq (a) :
    parcel S s G a = S.packet s G a := by
  funext i
  refine integralZ_congr (fun z _ => ?_)
  unfold cargo ReserveLock
  split
  swap
  · rw [zero_add]
  rw [← smul_add, ← smul_add]
  have nom := support_prod h.valid.toStructural S.amp z 1
  rw [dir_pos] at nom
  simp only [primitive, principal, dir_pos, dir_neg, Album.column, Album.nominal, nom]
  rfl

theorem ship
    {i k} (ho : Open p x) (wi : w < i) (bnd : Boundary i k)
    {y} (dat : JumpData s s.bandN y)
    (price : Price (signal s + bondFee s + x (-1)) y)
    (off : t = .solo → y = 0) :
    ∃ δ, (market S s G t (parcel S s G)).Shipment s p x k y δ := by
  refine h.issue ho (fun live => ?_) off
  have hwb := le_trans (show w ≤ 10 * w by linarith [h.pilot.pos]) (widthOk h.pilot)
  have adj := h.benefit.adjust live (isThin h.pilot le_rfl) hwb (z := k)
    (fun u hu => bnd.out wi (fun hn => hu.not_ge hn))
  constructor
  · obtain ⟨a, la, pa, del⟩ :=
      adj.pay dat.pad.padded dat.free dat.reality dat.reversible price
    exact ⟨a, la, fun u hu ho => by rw [h.parcel_eq, del u hu (lt_of_not_ge ho)],
      fun z _ => (pa z).mono (by rw [margin]; stamp_calc s.weight_pos [])⟩
  · obtain ⟨a, la, pa, del⟩ := adj.jitter
    refine ⟨a, la, fun u hu ho => by rw [h.parcel_eq]; exact del u hu (lt_of_not_ge ho),
      fun z _ => ?_⟩
    have hp := (pa z).mono
      (show margin s .reserve ≤ _ by rw [margin]; stamp_calc s.weight_pos [])
    have q := square_diff (nearOne (margin_pos _ _) hp).price .one hp
    rwa [sq_abs, one_pow] at q

end Venue
end

variable [Det.Temper] [MintTheory]

section
omit [GenericTheory] [BookTheory]

theorem Boarding.mint (h : Boarding S s G w t p r) (o) :
    S.Prices s G o s.shelves (r.row s G) :=
  h.benefit.prices (capacity s) le_rfl (h.range o)

omit [Det.Temper] [MintTheory] [ColdTheory] in
theorem Cruise.move (h : Cruise S s G w t p x r r') (o) :
    Mint.Move s o (r'.row s G) (r.row s G) (x o) where
  power i he := by
    rw [← he, row_power, row_power, ← KC.ofK_sub]
    exact (h.power i).ofK.mono (add_le_add (purse_le s (S.weight i)) le_rfl)
  pace i he := by
    rw [← he]
    exact (h.fares.pace i).mono (add_le_add (speed_le s _) le_rfl)
  core X he hx := by rw [he]; exact h.core_fare X hx
  global _ := h.fares.reset o
  needle := h.fares.needle o

theorem Cruise.lip (h : Cruise S s G w t p x r r') (o) :
    S.Lipschitz s G o s.shelves (r'.row s G) (r.row s G) (x o) :=
  h.before.benefit.lip (capacity s) le_rfl (h.after.range o) (h.before.range o) (h.move o)

end

/-! ### Payroll economics -/

section
omit [Det.Temper] [MintTheory] [GenericTheory] [BookTheory] [ColdTheory] [ResetTheory]

theorem Boarding.power_ne (h : Boarding S s G w t p r)
    (i) (hi : p ≠ some (S.team i)) :
    (r.row s G).power i ≠ 0 := by
  rw [row_power, Ne, KC.ofK_eq_zero]
  exact (h.low i hi).ne_zero

omit [Casting]

private theorem power_conj (r : S.Dock) (i) :
    conj ((r.row s G).power i) = (r.row s G).power i := by
  rw [row_power, KC.conj_ofK]

theorem pay_error (i) :
    (S.payError s G (S.side i) s.shelves (r.row s G) (1, i)).re =
      feeDebt S s G r i := by
  unfold Seats.payError
  rw [row_power, row_power, row_pace, KC.smul_def, ← KC.ofK_mul,
      ← KC.ofK_add, ← KC.ofK_add, KC.sub_re, KC.ofK_re]
  rw [div_eq_mul_inv, ← KC.ofK_inv, KC.mul_re, KC.ofK_im, KC.ofK_re, mul_zero, sub_zero,
    ← div_eq_mul_inv]
  rfl

end

omit [GenericTheory] [BookTheory] [ColdTheory] [Casting] [ResetKit] [ResetTheory]
  [Det.Temper] [MintTheory] in
private theorem pay_le (s : Stage) (o) :
    payFee s o ≤ s.reward o - s.ny (s.v 230.48) := by
  stamp_calc s.weight_pos []

theorem Boarding.debt_price (h : Boarding S s G w t none r) (i) :
    Price (payFee s (S.side i)) (debt S s G r i) := by
  rw [debt_split, ← pay_error]
  exact (((h.mint (S.side i)).pay (1, i) rfl (h.power_ne i (by simp)) (power_conj _ _)).re.mono
    (pay_le _ _)).add ((h.diff i (by simp)).mono (by stamp_calc s.weight_pos []))

theorem Cruise.debt_price (h : Cruise S s G w t p x r r') (i) (hi : p ≠ some (S.team i)) :
    Price (payFee s (S.side i) + x (S.side i))
      (debt S s G r' i - debt S s G r i) := by
  rw [debt_split, debt_split, add_sub_add_comm, ← pay_error, ← pay_error, ← KC.sub_re]
  exact (((h.lip (S.side i)).pay (1, i) rfl (h.after.power_ne i (by simp)) (power_conj _ _)
    (h.before.power_ne i hi) (power_conj _ _)).re.mono
    (add_le_add (pay_le _ _) le_rfl)).add (h.price_diff i hi)

/-! ### Jump economics -/

theorem Boarding.jump_price (h : Boarding S s G w t p r) :
    Price (badgePay s) (r.jump s G) :=
  h.funded fun o => (h.mint o).jump.mono
    (by stamp_calc s.weight_pos [side_minimum s o])

omit [Det.Temper] [MintTheory] in
theorem Boarding.balanced (h : Boarding S s G w t p r) (o) :
    Bill.Smooth s (S.portion s G o s.shelves (r.row s G)) :=
  portion_smooth h.prism h.row le_rfl o

namespace Cruise

variable (h : Cruise S s G w t p x r r') (o : ℤˣ)
include h

omit [ResetKit] [ResetTheory] [ColdTheory] [BookTheory] [GenericTheory] [Det.Temper] [MintTheory] in
theorem cost :
    changeFee s x ≤ 2 * s.reward o - s.fy (s.v 210) + x o := by
  change _ ≤ 2 * sidePower s o - _ + _
  rcases Int.units_eq_one_or o with rfl|rfl
  · rw [sidePower_pos_side]
    stamp_calc s.weight_pos [h.spread]
  · rw [sidePower_neg_side]
    stamp_calc s.weight_pos []

variable [RoundKit]

theorem low (v) (hv : Det.Eligible s 0 v) (hp : Price 0 v) :
    Price (changeFee s x) (omega ((S.portion s G o s.shelves (r'.row s G)).jump 0 -
      (S.portion s G o s.shelves (r.row s G)).jump 0) v) := by
  have pay := ((h.lip o).omega v hv hp).mono (h.cost o)
  rw [Seats.omegaError, Seats.omegaError, sub_sub_sub_comm, ← integralZ_sub,
    ← omega_sub_left ((h.after.balanced o).jump 0).padded
      ((h.before.balanced o).jump 0).padded hv.pad.padded] at pay
  refine recover pay (h.cancel o hv hp) (integralZ_congr (fun i _ => ?_))
  rw [row_power, row_power]
  split
  · rw [← sub_mul, KC.smul_def, KC.ofK_sub]
  · rw [sub_self, zero_smul]
where
  recover {a b c : KC} (hab : Price (changeFee s x) (a - b))
      (hc : Price (changeFee s x) c) (e : b = c) : Price (changeFee s x) a := by
    rw [← sub_add_cancel a b]
    exact hab.add (e.symm ▸ hc)

theorem foil_price :
    Price (changeFee s x) ((S.portion s G o s.shelves (r'.row s G)).jump 0 -
      (S.portion s G o s.shelves (r.row s G)).jump 0) := by
  intro u
  by_cases hu : u ∈ LowMark s
  · have b := h.before.balanced o
    have b' := h.after.balanced o
    exact low_price (((b'.jump 0).sub (b.jump 0)).padded)
      (by rw [keep_sub, b.free, b'.free]) (h.low o) hu
  · exact ((h.lip o).high u hu).mono (h.cost o)

end Cruise

/-! ## Closing the contracts -/

variable [RoundKit]

theorem charter (h : Venue S s G w t) :
    Charter S s G w t (parcel S s G) where
  toVenue := h
  lifts a := a.pay_lifts
  data a := a.data
  price_jump a := a.jump_price
  price_debt a := a.debt_price
  clear a hj hp _ := a.cleared hj hp
  cruise_debt a := a.debt_price
  cruise_all a := a.funded (fun o => a.foil_price o)
  cruise_upper a _ _ := a.upper
  ship ho wi _ b d := h.ship ho wi b d

theorem treasury : Treasury :=
  fun h => ⟨_, charter h⟩

end Cabin
end

section

open ZoomCalc Soft Pod

theorem alliance [Request] [Design] [Forecast] [Casting] [ResetKit]
    [ResetTheory] [GenericTheory] [RoundKit] [ColdTheory]
    [BookTheory] [BrokerTheory] [Det.Temper] [MintTheory] :
    @Trainer.Alliance _ _ _ neutral :=
  Cabin.alliance Cabin.treasury

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.alliance

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
