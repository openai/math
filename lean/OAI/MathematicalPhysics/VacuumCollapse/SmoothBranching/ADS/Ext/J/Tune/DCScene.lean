module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune.DC
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Cabin.SysNeutralRegatta

/-!
# Proof of DCTheory

ADS modulated junction, frozen response. We compute on a trial
variation as in the contract. We estimate parameters and wages,
calculate the phase contribution, then conclude with the balanced part
of the power response.

## Starting a stationary response trial

* The basepoint has the properties of a trained neutral position.
* The charge for a lock has adequate lower bounds, individually
  tracking the two sides.
* Consequently we control phase on each wave.

We also estimate the other parameters and payments in setting up
the trial and an intermediate even (reversal symmetric) trial.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Stamp StampCalc

section
namespace Hall

open ZoomCalc
open scoped FastAdd

open Pod Pod.Duty Cabin
open scoped ZoomCalc.Tablet ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

variable (h : Hall)

abbrev scene := h.S.scene h.s h.G
abbrev booth := h.S.booth h.s h.G
abbrev instrument := h.S.instrument h.s h.G

structure Kit [Casting] [ResetKit] (w : ℝ) : Prop
    extends Boarding h.S h.s h.G w .tanner none h.r where
  net : h.k.Valid h.s
  deep : h.s.m.v 233 ≤ h.cap
  depth : h.cap ≤ h.s.shelves
  cleared : Book.Cleared h.s (h.r.invoice h.s h.G h.cap)
  booth_ok : h.booth.Valid
  lifts_j : Lifts h.instrument.j
  real_j (z) : conj (h.instrument.j z) = h.instrument.j z
  low_j (z) : Low (h.s.fy 10) (h.instrument.j z)

/-- Common large price used for trial costs, so that any two such
costs combined pay much more than p'. -/
abbrev token := h.p * 0.9

namespace Kit
variable [Casting] [ResetKit] {h} {w : ℝ}
variable (a : h.Kit w)
include a

theorem ten : 10 ≤ h.cap := by
  apply le_trans _ a.deep
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_ofNat]; stamp_price

variable [BookTheory]

/-- Payment allowance for phase division, by side. -/
theorem low_q (z) :
    Low (premium h.s (h.S.lockTeam z).side + h.s.fy 12) (h.q z) := by
  refine ((low_actual a.valid a.toAdmissible z 1).ofK.mul (a.low_j z)).mono ?_
  stamp_calc h.s.weight_pos [(score_dir a.valid.toStructural z 1).2]

theorem q_ne (z) : h.q z ≠ 0 :=
  (a.low_q z).ne_zero

omit [BookTheory] in
private theorem lifts_q : Lifts h.q :=
  (lifts_principal a.valid.toStructural a.lifts_amp).ofK.mul a.lifts_j

theorem ticket [ResetTheory] : h.Ticket where
  lifts_q := a.lifts_q
  real_q z := by
    rw [q, map_mul, KC.conj_ofK, a.real_j]
  low_q z := by
    refine (a.low_q z).mono ?_
    unfold premium
    split <;> stamp_price h.s.weight_pos
  earns := a.fares.rent

variable [GenericTheory] {ξ : Slice h.S.toBook}
variable (b : h.Small ξ)
include b

omit [GenericTheory] in
private theorem lifts_div :
    Lifts (fun z => ξ (.L z) / h.q z) :=
  b.lifts_L.div a.lifts_q fun z _ => a.q_ne z

theorem lifts_phi : Lifts (h.phi ξ) :=
  LiftsOn.tabInt (((LiftsOn.id.snd.inl.pair LiftsOn.id.fst).post a.net.lifts_dual).smul
    (LiftsOn.id.snd.post (a.lifts_div b)))

/-- Each phase wave costs at most the price loss from
locks on its own side. -/
theorem phase (i) :
    Price (h.p - h.s.fy 20 - premium h.s (h.S.side i)) (h.phi ξ i) := by
  refine (price_tabInt (q := h.p - h.s.fy 15 - premium h.s (h.S.side i)) a.valid.lock_card
    (((LiftsOn.id.inl.pair (.const i)).post a.net.lifts_dual).smul (a.lifts_div b)) ?_).mono ?_
  · intro z
    by_cases he : h.S.lockTeam z = h.S.team i
    · have es : h.S.side i = (h.S.lockTeam z).side := by rw [he]; rfl
      have hp : Price h.p (ξ (.L z)) := by simpa only [xCost, add_zero] using b.price (.L z)
      refine ((a.net.price_dual _ _).smul (hp.div (a.low_q z))).mono ?_
      rw [es]
      stamp_calc h.s.weight_pos []
    · rw [Function.uncurry_apply_pair, a.net.team_dual (.inl z) i he, zero_smul]
      exact .zero
  · stamp_calc h.s.weight_pos []

theorem phase_token : Price h.token (h.phi ξ) := by
  intro i
  refine (a.phase b i).mono ?_
  unfold premium
  split <;> stamp_price h.s.weight_pos

omit b [BookTheory]

theorem dot_phi (ξ : Slice h.S.toBook) (z) :
    (h.S.lock z).dot (h.phi ξ) = ξ (.L z) / h.q z := by
  calc
    _ = ∫ᶻ l, ((h.k.basis (.inl z)).dot (h.k.dual (.inl l))) • (ξ (.L l) / h.q l)
        ∂tabZ h.S.Lock := by
      simp only [Word.dot_def, phi, Finset.sum_smul, smul_assoc,
        ← Int.cast_smul_eq_zsmul K, integralZ_sum, integralZ_smul]
      rfl
    _ = _ := by
      rw [tabInt_single z, a.net.diag, one_smul]
      intro l hl
      rw [a.net.off _ _ (fun e => hl (Sum.inl.inj e.symm)), zero_smul]

end Kit

/-! ## Earnings on the power and velocity change

We use two gains for the two purposes. One is relative to even
the smallest waves; the other is much better and applies on the
balanced returns, where only power matters.
-/

abbrev peak := (2 * (h.s.L : ℝ) - 2) * h.s.rCost

/-- Gain used for the net wage argument (unbalanced returns).
Uses the biggest possible loss from the *small* waves. -/
abbrev walk (o : ℤˣ) := h.p - 2 * h.s.reward o - h.peak

/-- Gain for pricing the balanced returns, measured without
accounting for small waves. -/
abbrev run (o : ℤˣ) := h.p - 2 * h.s.reward o + bondFee h.s / 2

/-- We can dispose of returns at this price, even for reading
even payments on small waves. -/
abbrev discard := h.p + h.peak + h.s.rCost

/-- The required even-row price. -/
abbrev target (i : h.S.Wave) :=
  h.p' + (payout h.s (h.S.weight i) - h.s.volume - h.s.reward (h.S.side i))

theorem token_pos : 0 < h.token := by stamp_price h.s.weight_pos

theorem reward_le (o) : h.s.reward o ≤ 2 * h.s.tCost :=
  Cabin.side_le h.s o

theorem peak_wage (w : Weight) :
    payout h.s w ≤ h.s.reward w.side + h.peak := by
  rcases Int.units_eq_one_or w.side with e|e
  · rw [e]
    show _ ≤ 2 * h.s.tCost + _
    stamp_calc h.s.weight_pos [payout_all h.s w]
  · rw [e]
    show _ ≤ 2 * h.s.rCost + _
    stamp_calc h.s.weight_pos [payout_r h.s w e]

theorem token_walk (o) : h.token ≤ h.walk o := by
  stamp_calc h.s.weight_pos [h.reward_le o, h.reward_le o]
theorem walk_pos (o) : 0 < h.walk o := h.token_pos.trans_le (h.token_walk o)

theorem walk_run (o) : h.walk o ≤ h.run o := by
  stamp_calc h.s.weight_pos []

theorem peak_i (i) : payout h.s (h.S.weight i) ≤ h.s.reward (h.S.side i) + h.peak :=
  h.peak_wage _

theorem target_le (i) : h.target i ≤ h.discard := by
  stamp_calc h.s.weight_pos [h.peak_i i]

theorem wage_gain (o) :
    h.discard ≤ deposit h.s o - h.s.fy 1 + h.walk o := by
  rcases Int.units_eq_one_or o with rfl|rfl
  · rw [deposit, ite_eq_left rfl]
    show _ ≤ _ + (h.p - 2 * (2 * h.s.tCost) - _)
    stamp_price h.s.weight_pos
  · rw [deposit, ite_eq_right (by decide)]
    show _ ≤ _ + (h.p - 2 * (2 * h.s.rCost) - _)
    stamp_price h.s.weight_pos

variable (ξ : Slice h.S.toBook)

/-! ## Changing power -/

abbrev A (i : h.S.Wave) := (h.r.amp i : KC)
abbrev U (i : h.S.Wave) := h.A i ^ 2

/-- Even amplitude change (relative). -/
def tweak (i : h.S.Wave) := ξ (.E i) / (2 * h.U i)

variable {h} {ξ}

namespace Small
variable (b : h.Small ξ)
include b

theorem power (i) :
    Price (h.s.reward (h.S.side i) + h.run (h.S.side i)) (ξ (.E i)) := by
  refine (b.price (.E i)).mono ?_
  rw [xCost, Params.pole, ite_eq_right (by decide)]
  stamp_calc h.s.weight_pos []

theorem speed (i) :
    Price (velPay h.s (h.S.side i) + h.run (h.S.side i)) (ξ (.W i)) := by
  refine (b.price (.W i)).mono ?_
  rw [xCost, Params.pole, Params.pole, ite_eq_right (by decide), ite_eq_left rfl]
  show (h.s.reward (h.S.side i) - labor h.s) + _ ≤ _
  stamp_calc h.s.weight_pos []

theorem real_tweak (i) : conj (h.tweak ξ i) = h.tweak ξ i := by
  simp only [tweak, U, A, map_div₀, b.real_E, map_mul, map_ofNat, map_pow, KC.conj_ofK]

end Small

omit [Request] [Design] [Forecast] in
theorem coin : Low 0 (2 : KC) := by
  have h : Low 0 (2 : K) := ExactPrice.one.low.of_abs_le (by norm_num)
  simpa using h.ofK

variable [Casting] [ResetKit] {w : ℝ}

namespace Kit
variable (a : h.Kit w)
include a

theorem lifts_U : Lifts h.U := a.lifts_amp.ofK.pow 2

theorem price_U (i) : Price (payout h.s (h.S.weight i) - h.s.volume) (h.U i) := by
  simpa only [Book.Game.power, KC.ofK_pow] using
    (a.power_payout a.valid.toPriced i).ofK

theorem low_U (i) : Low (payout h.s (h.S.weight i) + h.s.volume) (h.U i) := by
  simpa only [Book.Game.power, KC.ofK_pow] using
    (a.low_payout a.valid.toPriced i (by simp)).ofK

theorem U_ne (i) : h.U i ≠ 0 :=
  (a.low_U i).ne_zero

variable (b : h.Small ξ)
include b

theorem lifts_tweak : Lifts (h.tweak ξ) :=
  b.lifts_E.div ((LiftsOn.const _).mul a.lifts_U) fun i _ =>
    mul_ne_zero coin.ne_zero (a.U_ne i)

theorem tweak_walk (i) : Price (h.walk (h.S.side i)) (h.tweak ξ i) :=
  ((b.power i).div (coin.mul (a.low_U i))).mono
    (by stamp_calc h.s.weight_pos [h.peak_i i])

theorem ratio (i) : ExactPrice 0 (1 + h.tweak ξ i) :=
  .add .one ((a.tweak_walk b i).high (h.walk_pos _))

end Kit

/-! ## Reversal-symmetric trial -/

section
omit [Casting]
variable (h) (ξ)

open Classical in
def half : Row h.S.toBook :=
  { h.base with
    strike a j := if j = 0 then h.A a.2 * (1 + h.tweak ξ a.2) else 0
    pace i j := if j = 0 then (h.r.vel i : KC) + ξ (.W i) else 0 }

theorem strike (a) :
    (h.half ξ).strike a 0 = h.A a.2 * (1 + h.tweak ξ a.2) :=
  ite_eq_left rfl

theorem pace (i) :
    (h.half ξ).pace i 0 = (h.r.vel i : KC) + ξ (.W i) :=
  ite_eq_left rfl

theorem dc : (h.half ξ).DC where
  strike _ _ ne := of_not_not (fun he => ne (ite_eq_right he))
  pace _ _ ne := of_not_not (fun he => ne (ite_eq_right he))
  thru _ _ ne := (ne rfl).elim
  needle := (row_dc (s := h.s) (G := h.G) h.r).needle

end

namespace Kit
variable (a : h.Kit w)
variable (b : h.Small ξ)
include a b

theorem legal [ResetTheory] [ColdTheory] : (h.half ξ).Valid h.s (working h.s) := by
  refine valid_dc a.isValid a.valid.toValid (working_width _) (h.dc ξ) rfl ?_ ?_
    a.row.reset a.row.normal (a.row.high 0)
  · simp only [strike]
    exact LiftsOn.id.snd.post (a.lifts_amp.ofK.mul ((LiftsOn.const _).add (a.lifts_tweak b)))
  · simp only [pace]
    exact a.lifts_vel.ofK.add b.lifts_W

omit b in
theorem rev [ResetTheory] (ξ) : (h.half ξ).rev = h.half ξ := by
  refine rev_dc (h.dc ξ) rfl (by intro; simp only [strike]) a.reset_rev ?_
  change Soft.revR ((h.r.row h.s h.G).needle 0) = (h.r.row h.s h.G).needle 0
  rw [row_needle, a.script.reversible]

theorem fares_walk : Fares h.s h.walk (h.half ξ - h.base) where
  dc := Fares.dc_sub (h.dc ξ) (row_dc _)
  thru := sub_self _
  strike i := by
    change Price _ ((h.half ξ).strike _ _ - (h.r.row h.s h.G).strike _ _)
    rw [strike, row_strike, mul_add, mul_one, A, add_sub_cancel_left]
    exact (a.price_amp a.valid.toPriced _).ofK.mul (a.tweak_walk b _)
  pace i := by
    change Price _ ((h.half ξ).pace _ _ - (h.r.row h.s h.G).pace _ _)
    rw [pace, row_pace, add_sub_cancel_left]
    exact (b.speed _).mono (add_le_add le_rfl (h.walk_run _))
  reset _ := by
    change Price _ (h.base.reset - h.base.reset)
    rw [sub_self]; exact .zero
  needle _ := by
    change Price _ (h.base.needle 0 - h.base.needle 0)
    rw [sub_self]; exact .zero

variable [ResetTheory]

theorem fares_half : Fares h.s 0 (h.half ξ) where
  dc := h.dc ξ
  thru := rfl
  strike i := by
    rw [strike, Pi.zero_apply]
    exact (a.price_amp a.valid.toPriced _).ofK.mul (a.ratio b i.2).price
  pace i := by
    rw [pace, Pi.zero_apply, add_zero]
    exact (a.price_vel i).ofK.add ((b.speed i).mono
      (le_add_of_nonneg_right ((h.walk_pos _).le.trans (h.walk_run _))))
  reset := a.fares.reset
  needle := a.fares.needle

variable [ColdTheory]

theorem sail : Voyage h.s 0 (h.scene.brew (h.half ξ)) :=
  Cabin.voyage a.prism (a.legal b) (a.fares_half b).rent

theorem sail_walk :
    Voyage h.s h.walk (h.scene.brew (h.half ξ) - h.scene.brew h.base) :=
  voyage_sub a.prism (a.legal b) (a.fares_half b).rent a.prism a.row a.fares.rent
    (a.fares_walk b).pays (fun _ _ _ => near_here ..)

omit b in
theorem sail_booth : Voyage h.s 0 (h.booth.brew h.base) :=
  Cabin.voyage a.booth_ok a.row a.fares.rent

theorem sail_booth_walk :
    Voyage h.s h.walk (h.scene.brew (h.half ξ) - h.booth.brew h.base) := by
  refine voyage_sub a.prism (a.legal b) (a.fares_half b).rent a.booth_ok a.row a.fares.rent
    (a.fares_walk b).pays ?_
  intro d hd o
  have hn := near_here h.scene d (h.walk o)
  refine ⟨hn.pilot, hn.rho, ?_, fun ne => (ne hd).elim⟩
  change Price _ (h.S.micro h.s - 0)
  rw [sub_zero]
  refine a.stock.price_micro.mono ?_
  have hr : 0 ≤ h.s.reward o :=
    le_trans (by stamp_price h.s.weight_pos) (side_minimum h.s o)
  show _ ≤ _
  stamp_calc h.s.weight_pos [hr, hr]

variable [BookTheory] [GenericTheory]

/-- Difference of payments survives even small-wave costs after
discarding the balanced return on the corresponding side. -/
theorem pay_residual (i : Atom h.S.toBook) :
    let T := h.scene.brew (h.half ξ) - h.scene.brew h.base
    Price h.discard
      ((T.tally h.cap h.S.neutralMask - T.tally h.cap (h.S.foil (h.S.side i.2))).pay 0 i) :=
  ((a.sail_walk b).pay_residual a.depth 0 i).mono (h.wage_gain _)

theorem residual {p : Path h.S.toBook} (hp : p.Allowed h.s) :
    let T := h.scene.brew (h.half ξ) - h.scene.brew h.base
    Price h.discard
      ((T.tally h.cap h.S.neutralMask - T.tally h.cap (h.S.foil (-1)) -
        T.tally h.cap (h.S.foil 1)) 0 p) :=
  (a.sail_walk b).residual a.depth 0 p hp (fun ho =>
    read_blank a.prism (a.legal b) a.row rfl rfl rfl ho _ hp) h.wage_gain

end Kit

/-! ## Actual powers and their changes -/

section
omit [Casting]
variable (h) (ξ)

theorem base_power (i) :
    h.base.power i = h.U i := by
  simp only [base, Row.power, row_strike, U, A, sq]

/-- Power multiplier. -/
def factorSq (i) := (1 + h.tweak ξ i) ^ 2

theorem half_power (i) :
    (h.half ξ).power i = h.U i * h.factorSq ξ i := by
  simp only [Row.power, strike, ← sq, mul_pow, U, factorSq]

/-- Effective power change. -/
def changeU (i) := (h.half ξ).power i - h.U i

variable {ξ}

omit [ResetKit] in
theorem real_U (i) : conj (h.U i) = h.U i := by simp [U, A]

theorem Small.real_half (b : h.Small ξ) (i) :
    conj ((h.half ξ).power i) = (h.half ξ).power i := by
  rw [half_power, map_mul, real_U, factorSq, map_pow, map_add, map_one, b.real_tweak]

end

namespace Kit
variable (a : h.Kit w) (b : h.Small ξ)
include a b

theorem lifts_changeU : Lifts (h.changeU ξ) := by
  unfold changeU
  simp only [half_power]
  exact (a.lifts_U.mul (((LiftsOn.const _).add (a.lifts_tweak b)).pow 2)).sub a.lifts_U

theorem factorSq_unit (i) : ExactPrice 0 (h.factorSq ξ i) := by
  simpa only [factorSq, sq, add_zero] using (a.ratio b i).mul (a.ratio b i)

theorem power_ne (i) : (h.half ξ).power i ≠ 0 := by
  rw [half_power]
  exact mul_ne_zero (a.U_ne _) (a.factorSq_unit b i).ne_zero

theorem factorSq_change (i) : Price (h.walk (h.S.side i)) (h.factorSq ξ i - 1) := by
  have hr := a.tweak_walk b i
  rw [factorSq,
    show ∀ x : KC, (1 + x) ^ 2 - 1 = x + (1 + x) * x from fun _ => by ring]
  exact hr.add (((a.ratio b i).price.mul hr).mono (by rw [zero_add]))

omit b in
theorem change_eq (ξ) (i) :
    h.changeU ξ i - ξ (.E i) = (ξ (.E i) / 2) * h.tweak ξ i := by
  rw [changeU, half_power, factorSq, tweak]
  have hu := a.U_ne i
  generalize h.U i = u at *
  field_simp
  ring

theorem change_price (i) :
    Price (h.s.reward (h.S.side i) + h.run (h.S.side i)) (h.changeU ξ i) := by
  rw [← sub_add_cancel (h.changeU ξ i) (ξ (.E i)), a.change_eq]
  refine Price.add ((((b.power i).div coin).mul (a.tweak_walk b i)).mono ?_) (b.power i)
  rw [sub_zero]; exact le_add_of_nonneg_right (h.walk_pos _).le

omit a [Casting] [ResetKit] in
theorem power_token (i) : Price h.token (ξ (.E i)) :=
  (b.power i).mono (((h.token_walk _).trans (h.walk_run _)).trans
    (le_add_of_nonneg_left (le_trans (by stamp_price h.s.weight_pos) (side_minimum h.s _))))

theorem change_error (i) :
    Price (h.token + h.token) (h.changeU ξ i - ξ (.E i)) := by
  rw [a.change_eq]
  exact (((power_token b i).div coin).mono (sub_zero _).ge).mul
    ((a.tweak_walk b i).mono (h.token_walk _))

theorem change_token (i) : Price h.token (h.changeU ξ i) :=
  (a.change_price b i).mono (((h.token_walk _).trans (h.walk_run _)).trans
    (le_add_of_nonneg_left (le_trans (by stamp_price h.s.weight_pos) (side_minimum h.s _))))

end Kit

end Hall
end

/-!
## Phase masks at DC

We can change phase directly on a raw-solution tree by
multiplicative strike factors. If these factors are approximately
linear in the phase (through a price P), the change in a reading
is the tally weighted by the corresponding dot product, to
second order precision. By reversal, on a symmetric input
this weighted tally costs zero on the **even** payment.

Furthermore:

* Approximate pricing lets us replace the tree here, e.g. to
  return to a reference configuration.
* Better pricing lets us neglect everything but lock events.
  Here we need the detailed wages, to show non-events survive even
  the large weights used to read locks.

Here are lemmas for these calculations. See ADS janchor.
-/

section
namespace Masks

open ZoomCalc
open scoped FastAdd

open Pod Pod.Duty Cabin

variable [Zoom] {b : Book}

/-- Phase-weighted mask. -/
def vibrato (g : Gates b) (φ : b.Wave → KC) : Gates b :=
  fun d m => g d m * m.word.dot φ

/-- Scale just the strikes. -/
def tune (α : Atom b → KC) : Scale b where
  strike := α
  pace := 1
  reset := 1
  thru := 1
  needle := 1

theorem tune_prod (α : Atom b → KC) (d : Duty.D) (m) :
    (tune α).prod d m = (m.map α).prod := by
  rw [Scale.prod, Finset.prod_eq_one, mul_one]; rfl
  intro t _
  rw [show (tune α).token t = 1 by cases t <;> rfl, one_pow]

/-! ## The linear term -/

theorem signed (u : ℤˣ) {z : KC} {q} (h : Price q z) :
    Price q ((u : ℤ) • z) := by
  rcases Int.units_eq_one_or u with rfl|rfl
  · simpa using h
  · simpa using h.neg

variable {φ : b.Wave → KC} {α : Atom b → KC} {q : ℝ}

private theorem dot_cons (a : Atom b) (m : Ink b.Wave) :
    (Ink.word (a ::ₘ m)).dot φ = ((a.1 : ℤ) • φ a.2) + m.word.dot φ := by
  simp [Word.dot_word]

theorem price_dot (m : Ink b.Wave) (h : ∀ a ∈ m, Price q (φ a.2)) :
    Price q (m.word.dot φ) := by
  induction m using Multiset.induction with
  | empty => rw [Ink.word_zero, Word.zero_dot]; exact .zero
  | cons a m ih =>
    rw [dot_cons]
    exact (signed _ (h a (Multiset.mem_cons_self _ _))).add
      (ih fun i hi => h i (Multiset.mem_cons_of_mem hi))

private theorem dot_cellwise {k} (h : Lifts φ) :
    Cellwise (σ := Empty) b k fun _ m => m.word.dot φ :=
  fun _ _ => LiftsOn.id.ink_word.word_dot (f := fun _ => φ) (LiftsOn.id.snd.post h)

theorem cellwise {k g} (hg : Cellwise b k g) (h : Lifts φ) :
    Cellwise b k (vibrato g φ) :=
  fun _ hd => (hg _ hd).mul (dot_cellwise h _ hd)

structure Approximately (q : ℝ) (φ : b.Wave → KC) (α : Atom b → KC) : Prop where
  nonneg : 0 ≤ q
  lifts : Lifts φ
  scale : Lifts α
  price : Price q φ
  linear (a) : Price (q + q) (α a - 1 - (a.1 : ℤ) • φ a.2)

theorem Approximately.small (h : Approximately q φ α) (a) :
    Price q (α a - 1) := by
  have hp := (h.linear a).mono (le_add_of_nonneg_right h.nonneg)
  simpa only [sub_add_cancel] using hp.add (signed a.1 (h.price a.2))

theorem Approximately.prod (h : Approximately q φ α) (m : Ink b.Wave) :
    Price (q + q) ((m.map α).prod - 1 - m.word.dot φ) := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a m ih =>
    have hm : Price q ((m.map α).prod - 1) := by
      simpa only [sub_add_cancel] using (ih.mono (le_add_of_nonneg_right h.nonneg)).add
        (price_dot m fun _ _ => h.price _)
    rw [Multiset.map_cons, Multiset.prod_cons, dot_cons,
      show ∀ a b c d : KC, a * b - 1 - (c + d) = (a - 1 - c) + (b - 1 - d) + (a - 1) * (b - 1) by
        intros; ring]
    exact ((h.linear a).add ih).add ((h.small a).mul hm)

variable [Request] [Design] [Forecast] {s : Stage} {k : ℕ}
variable {π : Prism s b} {w : ℝ} {r : Row b}
variable [GenericTheory] [BookTheory]

theorem Approximately.response [ColdTheory] (h : Approximately q φ α)
    (hv : π.Valid) (hr : r.Valid s w) (hvoy : Voyage s 0 (π.brew r))
    (hk : k ≤ s.shelves) (i) {p : Path b} (hp : p.Allowed s) :
    Price (q + q)
      ((π.brew ((tune α).act r)).tally k b.neutralMask i p -
        (π.brew r).tally k b.neutralMask i p -
        (π.brew r).tally k (vibrato b.neutralMask φ) i p) := by
  let g : Gates b := fun _ m => (m.map α).prod - 1 - m.word.dot φ
  have hg : Cellwise b k g := fun _ hd =>
    ((LiftsOn.id.ms_prod (f := fun _ => α) (LiftsOn.id.snd.post h.scale)).sub (.const _)).sub
      (dot_cellwise h.lifts _ hd)
  have ht : Price (q + q) ((π.brew r).tally k (fun d m => b.neutralMask d m * g d m) i p) := by
    refine hvoy.price_weighted hk (neutralGate hv.book.toStructural) hg hp ?_
    intro o d m j _ _ _ _
    exact (h.prod m).mono (sub_le_self _ (by simpa using score_nonneg s d))
  refine show Price _ _ from Eq.mpr (congrArg _ ?_) ht
  rw [Tree.tally, Tree.tally, Tree.tally, Tree.tally, ← settle_sub, ← settle_sub]
  refine settle_congr (fun d hd m _ => ?_)
  dsimp only [g, vibrato]
  rw [(((hv.sound hr).natural d m _ (hd.trans hk)).scale (tune α) h.scale).read p hp,
    tune_prod]
  ring

/-! ## Reading payments by reversal -/

theorem anti [ColdTheory] (hv : π.Valid) (hr : r.Valid s w) (rev : r.rev = r)
    (hk : k ≤ s.shelves) (h : Lifts φ) (i : b.Wave) :
    let P := (π.brew r).tally k (vibrato b.neutralMask φ)
    P.pay 0 (-1, i) = - P.pay 0 (1, i) := by
  have hb := hv.book.toStructural
  have hc := (routes hv hr).cellwise hk
    (cellwise ((neutralGate hb).cells hk) h) 0 (p := .pay (-1, i)) trivial
  dsimp only [Bill.pay, Tree.tally]
  rw [← settle_flip hc, ← settle_neg]
  refine settle_congr (fun d hd m hm => ?_)
  dsimp only [vibrato]
  rw [Ink.word_flip, Word.neg_dot, mul_neg, neutral_flip hb d (hm.trans hk)]
  by_cases hz : b.neutralMask d m = 0
  · simp [hz]
  have hm' := hm.trans hk
  have pure := ((neutralGate hb).mask (hd.trans hk) hm' hz).2
  rw [hb.decoding.cue_pure pure, hb.decoding.cue_pure
    ((hb.decoding.pure_flip (hm'.trans (store s))).mpr pure), sub_zero, neg_mul]
  have e := ((hv.sound hr).natural d m 0 (hd.trans hk)).reverse.pay (1, i)
  rw [rev, neg_zero] at e
  exact congrArg (fun x => -(_ * x)) e

/-! ## Changing trees -/

variable {T T' : Tree Empty b} {x : ℤˣ → ℝ}

theorem transfer (h : Voyage s x (T - T')) (hf : ∀ o, q ≤ x o)
    (hk : k ≤ s.shelves) (hl : Lifts φ) (hc : Price q φ)
    (i) {p : Path b} (hp : p.Allowed s) :
    Price (q + q)
      (T.tally k (vibrato b.neutralMask φ) i p - T'.tally k (vibrato b.neutralMask φ) i p) := by
  rw [← Pi.sub_apply, ← Pi.sub_apply, ← tally_difference]
  refine h.price_weighted hk (neutralGate h.book.toStructural) (dot_cellwise hl) hp ?_
  intro o d m j _ _ _ _
  exact (price_dot m (fun _ _ => hc _)).mono (sub_le_iff_le_add.mpr
    (add_le_add le_rfl ((hf o).trans (le_add_of_nonneg_left (score_nonneg s d)))))

/-! ## Lock event weights -/

/-- On T locks of both lengths, and R locks, use the coarser price
`premium` for all wave phase weights; earn a surplus on every
non-event. We collect 90 percent of a Reserve amplitude cost. -/
theorem events
    (h : Voyage s 0 T)
    (hk : k ≤ s.shelves) (hl : Lifts φ)
    (hc : ∀ i, Price (q - premium s (b.side i)) (φ i))
    (i) {p : Path b} (hp : p.Allowed s) :
    Price (q + 0.9 * s.rCost)
      (T.tally k (vibrato b.neutralMask φ) i p -
        T.tally k (vibrato (ticketGate b False) φ) i p) := by
  rw [← Pi.sub_apply, ← Pi.sub_apply, ← Tree.tally_sub]
  simp only [vibrato, ← sub_mul]

  have hb := h.book.toStructural
  refine h.price_weighted hk ((neutralGate hb).sub (eventGate hb False)) (dot_cellwise hl) hp ?_
  intro o d m j ho hs hn _
  by_cases hz : m.word = 0
  · rw [hz, Word.zero_dot]; exact .zero
  have he : ¬ Event b d m := fun e =>
    hn (sub_eq_zero.mpr ((neutral_one ho hs).trans (ticket_all e).symm))
  refine price_dot m fun a ha => (hc _).mono ?_
  rw [ho.atom a ha, Pi.zero_apply, add_zero]
  stamp_calc s.weight_pos [ho.surplus hb hz he]

end Masks
end

/-! ## Applying phase to a trial -/

section
namespace Hall

open ZoomCalc
open scoped FastAdd

open Pod Pod.Duty Cabin
open scoped ZoomCalc.Tablet ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

variable [ResetKit]

open Masks

variable (h : Hall) (ξ : Slice h.S.toBook)

/-- Scale taking the half trial to the full trial. -/
def factor (i : Atom h.S.toBook) :=
  1 + ((i.1 : ℤ) • h.phi ξ i.2) / (1 + h.tweak ξ i.2)

/-- Change due to phase. -/
abbrev modulation (r' : Row h.S.toBook) :=
  h.read r' - h.read (h.half ξ)

/-- Approximation by the weighted phase mask. -/
abbrev tremble :=
  (h.scene.brew (h.half ξ)).tally h.cap (vibrato h.S.neutralMask (h.phi ξ))

/-- Lock event part, calculated at the base configuration with
microscopic shifts switched off. -/
abbrev trill :=
  (h.booth.brew h.base).tally h.cap
    (vibrato (ticketGate h.S.toBook False) (h.phi ξ))

abbrev clearFee := h.p + h.s.rCost / 2

variable {h} {ξ} {r' : Row h.S.toBook}

namespace Kit

variable [Casting] {w : ℝ}
variable (a : h.Kit w) (b : h.Small ξ)
include a b

theorem act (t : h.Trial ξ r') :
    (tune (h.factor ξ)).act (h.half ξ) = r' := by
  unfold Scale.act tune
  simp only [Pi.one_apply, one_smul]
  refine Row.ext (funext fun i => funext fun j => ?_) (funext fun i => funext fun j => ?_)
    t.reset.symm t.thru.symm t.needle.symm
  · dsimp only [Pi.smul_apply, smul_eq_mul]
    by_cases e : j = 0
    · rw [e, strike, factor, t.strike]
      change (1 + ((i.1 : ℤ) • h.phi ξ i.2) / (1 + h.tweak ξ i.2)) * _ =
        h.A i.2 + h.A i.2 * (h.tweak ξ i.2 + (i.1 : ℤ) • h.phi ξ i.2)
      rw [mul_left_comm, add_mul, one_mul, div_mul_cancel₀ _ (a.ratio b i.2).ne_zero,
        add_assoc, mul_add, mul_one]
    · rw [dc_strike (h.dc ξ) i e, dc_strike t.dc i e, mul_zero]
  · change (h.half ξ).pace i j = _
    by_cases e : j = 0
    · rw [e, pace, t.pace]
    · rw [dc_pace (h.dc ξ) i e, dc_pace t.dc i e]

variable [BookTheory] [GenericTheory]

private theorem linear :
    Approximately h.token (h.phi ξ) (h.factor ξ) where
  nonneg := h.token_pos.le
  lifts := a.lifts_phi b
  price := a.phase_token b
  scale := by
    unfold factor
    simp only [zsmul_eq_mul]
    exact (LiftsOn.const _).add
      (((LiftsOn.id.fst.standard (fun u : ℤˣ => ((u : ℤ) : KC))).mul
        (LiftsOn.id.snd.post (a.lifts_phi b))).div
      ((LiftsOn.const _).add (LiftsOn.id.snd.post (a.lifts_tweak b)))
      (fun i _ => (a.ratio b i.2).ne_zero))
  linear i := by
    have he := a.ratio b i.2
    rw [factor, add_sub_cancel_left, div_sub' he.ne_zero, mul_comm (1 + _), mul_add, mul_one,
      ← sub_sub, sub_self, zero_sub]
    have hp := (signed i.1 (a.phase_token b i.2)).mul
      ((a.tweak_walk b i.2).mono (h.token_walk _))
    simpa only [sub_zero] using hp.neg.div he.low

variable [ResetTheory] [ColdTheory]

private theorem phase_change (t : h.Trial ξ r') {p} (hp : p.Allowed h.s) :
    Price (h.token + h.token)
      (h.modulation ξ r' 0 p - h.tremble ξ 0 p) := by
  rw [← a.act b t]
  exact (a.linear b).response a.prism (a.legal b) (a.sail b) a.depth 0 hp

theorem phase_even (t : h.Trial ξ r') (i) :
    Price (h.target i)
      (((h.modulation ξ r').pay 0 (1, i) + (h.modulation ξ r').pay 0 (-1, i)) / 2) := by
  have e : (h.tremble ξ).pay 0 (-1, i) = - (h.tremble ξ).pay 0 (1, i) :=
    anti a.prism (a.legal b) (a.rev ξ) a.depth (a.lifts_phi b) i
  have hp := (a.phase_change b t (p := .pay (1, i)) trivial).add
    (a.phase_change b t (p := .pay (-1, i)) trivial)
  unfold Bill.pay at e
  rw [sub_add_sub_comm, e, add_neg_cancel, sub_zero] at hp
  exact (hp.div coin).mono ((h.target_le i).trans (by stamp_price h.s.weight_pos))

theorem phase_trill
    (t : h.Trial ξ r') {p} (hp : p.Allowed h.s) :
    Price h.clearFee (h.modulation ξ r' 0 p - h.trill ξ 0 p) :=
  (((a.phase_change b t hp).sub_trans
    (transfer (a.sail_booth_walk b) h.token_walk a.depth (a.lifts_phi b) (a.phase_token b)
      0 hp)).mono (by stamp_price h.s.weight_pos)).sub_trans
    ((events a.sail_booth a.depth (a.lifts_phi b) (a.phase b) 0 hp).mono
      (by stamp_price h.s.weight_pos))

end Kit
end Hall
end

/-!
# Phase response from primitive lock readings

ADS stationary data. Here we identify the weighted lock readings
(the trills) exactly. In particular on the lock row we get the
prescribed variation, using

* the payment is common with one charge per letter;
* read by the duals to the locks.
-/

section
namespace Hall

open ZoomCalc
open scoped FastAdd

open Pod Pod.Duty Cabin
open scoped ZoomCalc.Tablet ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

open Masks

variable (h : Hall)

/-- Odd payment. -/
def outlay (P : Bill h.S.toBook) (i : h.S.Wave) : KC :=
  (P.pay 0 (1, i) - P.pay 0 (-1, i)) / 2

/-- Payment on a dual, reading odd payments. -/
def voice (P : Bill h.S.toBook) (z : h.S.Lock) : KC :=
  ∫ᶻ i, h.k.dual (.inl z) i • h.outlay P i ∂tabZ h.S.Wave

abbrev bird (ξ : Slice h.S.toBook) :=
  vibrato (ticketGate h.S.toBook False) (h.phi ξ)

namespace Kit

variable [Casting] [ResetKit] [BookTheory] [GenericTheory]
variable {h} {w : ℝ} {ξ : Slice h.S.toBook}
variable (a : h.Kit w)
include a

theorem trill_rule
    {f : Duty.D → Ink h.S.Wave → KC}
    (lf : Cellwise h.S.toBook h.cap (fun d m => h.bird ξ d m * f d m))
    {g : h.S.Lock → ℤˣ → KC}
    (scale : ∀ z u, atLock f z u = (principal _ h.r.amp z : KC) * g z u) :
    settle h.S.toBook h.cap (fun d m => h.bird ξ d m * f d m) =
      ∫ᶻ z, (ξ (.L z) / h.instrument.j z) * (g z 1 - g z (-1)) ∂tabZ h.S.Lock := by
  have hb := a.valid.toStructural
  refine (settle_events hb a.deep lf (fun _ _ ne =>
    ticket_support (left_ne_zero_of_mul (left_ne_zero_of_mul ne)))).trans ?_
  refine integralZ_congr (fun z _ => ?_)
  have charge : ξ (.L z) / h.q z * (principal _ h.r.amp z : KC) =
      ξ (.L z) / h.instrument.j z := by
    refine (eq_div_iff (a.low_j z).ne_zero).mpr ?_
    rw [mul_assoc]
    exact div_mul_cancel₀ _ (a.q_ne z)
  simp only [atLock] at scale
  simp only [atLock, scale, bird, vibrato, at_ticket hb, false_implies, ↓reduceIte, one_mul]
  rw [Cabin.dir_pos, Cabin.dir_neg, Ink.word_flip, Word.word_ink, Word.neg_dot, a.dot_phi,
    neg_mul, ← mul_assoc, ← mul_assoc, charge, mul_sub, sub_eq_add_neg]

variable (b : h.Small ξ)
include b

theorem cells : Cellwise _ h.cap (h.bird ξ) :=
  Masks.cellwise ((eventGate a.valid.toStructural False).cells a.depth) (a.lifts_phi b)

variable [ResetTheory] [ColdTheory]

theorem trill_exact {p : Path h.S.toBook} (hp : p.Allowed h.s) :
    h.trill ξ 0 p = ∫ᶻ z, (ξ (.L z) / h.instrument.j z) *
      (primitive h.booth z 1 p - primitive h.booth z (-1) p) ∂tabZ h.S.Lock := by
  refine a.trill_rule (g := fun z u => primitive h.booth z u p)
    (a.sail_booth.cellwise a.depth (a.cells b) 0 hp) (fun z u => ?_)
  simp only [atLock, cue_dir a.valid.toStructural, sub_zero]
  exact (event_scale a.booth_ok a.row z u).read p hp

theorem trill_price {p : Path h.S.toBook} (hp : p.Allowed h.s) :
    Price (h.p - h.s.fy 15) (h.trill ξ 0 p) := by
  rw [a.trill_exact b hp]
  have lp (u) := lifts_primitive a.booth_ok u hp
  have ld := b.lifts_L.div a.lifts_j (fun z _ => (a.low_j z).ne_zero)
  refine (price_tabInt (q := h.p - h.s.fy 10 + -h.s.fy 1)
    a.valid.lock_card (ld.mul ((lp _).sub (lp _))) ?_).mono (by stamp_calc h.s.weight_pos [])
  intro z
  have hl : Price h.p (ξ (.L z)) := by simpa only [xCost, add_zero] using b.price (.L z)
  have hc (u) := primitive_price a.booth_ok z u hp
  exact (hl.div (a.low_j z)).mul ((hc _).sub (hc _))

/-- Useful on WW readings and high jump. -/
theorem modulation_price {r'} (t : h.Trial ξ r') {p : Path h.S.toBook} (hp : p.Allowed h.s) :
    Price (h.p' - h.s.fy (h.s.v 219)) (h.modulation ξ r' 0 p) := by
  rw [← sub_add_cancel (h.modulation ξ r' 0 p) (h.trill ξ 0 p)]
  exact ((a.phase_trill b t hp).mono (by stamp_price h.s.weight_pos)).add
    ((a.trill_price b hp).mono (by stamp_price h.s.weight_pos))

/-! ## Primitive lock payments -/

variable [PrimTheory]

section
omit [ResetTheory] b [GenericTheory]

theorem positive_payment (z) (u : ℤˣ) (i : h.S.Wave) :
    primitive h.booth z 1 (.pay (u, i)) =
      if 0 < (u : ℤ) * h.S.lock z i then h.instrument.j z else 0 := by
  split
  next hp =>
    rw [primitive, Cabin.dir_pos]
    exact ((PrimTheory.responses a.booth_ok).lock z (Word.dot_zero _)).1 _ (Word.mem_ink.mpr hp)
  next hn =>
    by_contra ne
    have size : (waves (σ := Empty) h.S.toBook (h.S.dir z 1)).size ≤ h.s.shelves :=
      (waves_size _ _).le.trans (dir_shelves a.valid.toStructural z 1)
    have mem := (primitive_routes a.booth_ok).pay size ne
    rw [Cabin.dir_pos] at mem
    exact hn (Word.mem_ink.mp mem)

omit [PrimTheory] in
theorem payment_reversed (z) (u : ℤˣ) (i : h.S.Wave) :
    primitive h.booth z (-1) (.pay (u, i)) =
      primitive h.booth z 1 (.pay (-u, i)) := by
  rw [primitive, primitive, Cabin.dir_pos, Cabin.dir_neg]
  have size : (h.S.lock z).ink.card ≤ h.s.shelves := by
    rw [← Cabin.dir_pos]
    exact dir_shelves a.valid.toStructural z 1
  exact a.booth_ok.payment_rev size _

theorem payment (z) (u : ℤˣ) (i : h.S.Wave) :
    primitive h.booth z 1 (.pay (u, i)) - primitive h.booth z (-1) (.pay (u, i)) =
      ((u : ℤ) * h.S.lock z i) • h.instrument.j z := by
  rw [a.payment_reversed, a.positive_payment, a.positive_payment, Units.val_neg, neg_mul]
  have small : |(u : ℤ) * h.S.lock z i| ≤ 1 := by
    rcases Int.units_eq_one_or u with rfl|rfl <;> simpa using a.valid.lock_simple z i
  set n := (u : ℤ) * _
  have := abs_le.mp small
  rcases show n = 1 ∨ n = -1 ∨ n = 0 by omega with e|e|e <;> simp [e]

end

theorem trill_pay (i) (u : ℤˣ) :
    (h.trill ξ).pay 0 (u, i) =
      ∫ᶻ z, ((u : ℤ) * h.S.lock z i) • ξ (.L z) ∂tabZ h.S.Lock := by
  rw [Bill.pay, a.trill_exact b (p := .pay _) trivial]
  refine integralZ_congr (fun z _ => ?_)
  rw [a.payment, zsmul_eq_mul, mul_left_comm,
    div_mul_cancel₀ _ (a.low_j z).ne_zero, zsmul_eq_mul]

theorem trill_outlay (i) :
    h.outlay (h.trill ξ) i =
      ∫ᶻ z, h.S.lock z i • ξ (.L z) ∂tabZ h.S.Lock := by
  rw [outlay, a.trill_pay b, a.trill_pay b]
  simp only [Units.val_one, Units.val_neg, one_mul, neg_one_mul, neg_smul, integralZ_neg]
  rw [sub_neg_eq_add, ← mul_two, mul_div_cancel_right₀ _ coin.ne_zero]

omit [Casting] [ResetKit] a b [ResetTheory] [ColdTheory] [BookTheory] [PrimTheory] in
private theorem voice_entry (z l) (c : KC) :
    (∫ᶻ i, h.k.dual (.inl z) i • h.S.lock l i • c ∂tabZ h.S.Wave) =
      ((h.k.basis (.inl l)).dot (h.k.dual (.inl z))) • c := by
  simp only [← Int.cast_smul_eq_zsmul K, ← mul_smul]
  simp_rw [mul_comm (h.k.dual _ _), integralZ_smul_const, ← smul_eq_mul, tabInt_word]
  rfl

/-- Reading the lock response by duality. -/
theorem trill_voice (z) :
    h.voice (h.trill ξ) z = ξ (.L z) := by
  simp only [voice, a.trill_outlay b, ← integralZ_smul]
  rw [tabInt_swap]
  · simp_rw [voice_entry]
    rw [tabInt_single z, a.net.diag, one_smul]
    intro l hl
    rw [a.net.off _ _ (fun e => hl (Sum.inl.inj e)), zero_smul]
  unfold Function.uncurry
  simp only [← Int.cast_smul_eq_zsmul K]
  exact (((LiftsOn.const _).pair LiftsOn.id.fst).post a.net.lifts_dual).smul
    ((((LiftsOn.id.snd.post a.valid.lifts_lock).word_apply LiftsOn.id.fst).standard
      ((↑) : ℤ → K)).smul
      (LiftsOn.id.snd.post b.lifts_L))

end Kit
end Hall
end

/-!
# The stationary response: estimates and conclusion

ADS, modulated junction problem. Work at frozen tones: variation
on a small ball, relative to the neutral solution with unloaded
mask. To finish the calculation:

* We evaluate the remaining variation at a reversal-symmetric trial,
  reading velocities and power variations.
* Combine with the phase calculations. In particular for the low
  response, add the trills (phase) and balanced charges (power)
  and **test** against normalized ribbons.
-/

section
namespace Hall

open ZoomCalc
open scoped FastAdd

open Pod Pod.Duty Cabin
open scoped ZoomCalc.Tablet ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

open Soft

/-! ## Responding from a halfway trial -/

variable (h : Hall)

/-- Linear term on divided payments. -/
def call (ξ : Slice h.S.toBook) (i) :=
  (h.S.swapRate h.s h.G i : KC) * ξ (.E (h.S.bond i)) + ξ (.W i)

/-- Even payment target after accounting for first factor of power. -/
abbrev asking (i) := h.p' - h.s.reward (h.S.side i)

/-- WW error allowance (and sufficient for high jump). -/
abbrev allowance := h.p' - h.s.fy (h.s.v 219)

theorem allowance_le : h.allowance ≤ h.p' := by stamp_price h.s.weight_pos

/-- Change from neutral to halfway in balanced pieces alone. -/
abbrev lot [ResetKit] (ξ : Slice h.S.toBook) (o : ℤˣ) :=
  h.S.portion h.s h.G o h.cap (h.half ξ) - h.S.portion h.s h.G o h.cap h.base

/-- Both sides. -/
abbrev pair [ResetKit] (ξ : Slice h.S.toBook) :=
  h.lot ξ (-1) + h.lot ξ 1

/-- Full trial change. -/
abbrev response [ResetKit] (r : Row h.S.toBook) :=
  h.read r - h.read h.base

variable {h}
variable {w : ℝ} {ξ : Slice h.S.toBook} {r : Row h.S.toBook}

/-! ## Combining integrals over both sides -/

section

/-- Ledger split; no positivity or prices for the integrand needed here. -/
private theorem split_price (q : ℝ) (f : ℤˣ → KC) {g : h.S.Wave → KC}
    (hp : ∀ o, Price q
      (f o - ∫ᶻ i, if h.S.side i = o then g i else 0 ∂tabZ h.S.Wave)) :
    Price q (f (-1) + f 1 - ∫ᶻ i, g i ∂tabZ h.S.Wave) := by
  have p := (hp (-1)).add (hp 1)
  rw [sub_add_sub_comm, ← integralZ_add] at p
  refine Eq.mp (congrArg (Price q) (congrArg (_ - ·) (integralZ_congr fun i _ => ?_))) p
  rcases Int.units_eq_one_or (h.S.side i) with e | e <;> simp [e]

/-- Error can be summed on meeting the indicated price. -/
private theorem price_wave [Casting] [ResetKit] [GenericTheory]
    (a : h.Kit w) {f : h.S.Wave → KC} (lf : Lifts f)
    (p : Price (h.clearFee - h.s.fy 1) f) :
    Price h.p' (∫ᶻ i, f i ∂tabZ h.S.Wave) :=
  (price_tabInt a.valid.wave_card lf p).mono (by stamp_price h.s.weight_pos)

omit [Request] [Design] [Forecast] in
private theorem half_price {x : KC} {p} (hp : Price p x) : Price p (x / 2) :=
  (hp.div coin).mono (by rw [sub_zero])

end

variable [Casting] [ResetKit]

namespace Kit

variable (a : h.Kit w) (b : h.Small ξ)
include a b

/-! ## Some rough prices to be used on quadratic terms -/

omit b in
theorem unit_price (i) : Price 0 (h.U i) :=
  (a.price_U i).mono (by
    stamp_calc h.s.weight_pos [payout_ge h.s (h.S.weight i),
      side_minimum h.s (h.S.weight i).side])

omit b in
theorem swap_price (i) : Price (-h.s.fy 1) (h.S.swapRate h.s h.G i : KC) := by
  refine (a.stock.mass.price i).ofK.mono ?_
  rw [Params.pole]
  split <;> stamp_price h.s.weight_pos

theorem call_price (i) : Price (-h.s.fy 1 + h.token) (h.call ξ i) :=
  ((a.swap_price i).mul (power_token b _)).add ((b.speed i).mono
    (by show _ ≤ (h.s.reward _ - labor h.s) + _
        stamp_calc h.s.weight_pos [h.reward_le (h.S.side i)]))

/-! ## Calling the mint -/

theorem move (o) :
    Mint.Move h.s o (h.half ξ) h.base (h.run o) where
  power i he := by
    rw [← he, base_power]
    exact (a.change_price b i).mono (by stamp_calc h.s.weight_pos [])
  pace i he := by
    rw [← he, pace, base, row_pace, add_sub_cancel_left]
    exact (b.speed i).mono (add_le_add (speed_le h.s _) le_rfl)
  core _ _ _ := show Price _ (h.base.reset _ - h.base.reset _) by rw [sub_self]; exact .zero
  global _ := show Price _ (h.base.reset - h.base.reset) by rw [sub_self]; exact .zero
  needle := show Price _ (h.base.needle _ - h.base.needle _) by rw [sub_self]; exact .zero

variable [ResetTheory] [ColdTheory]

theorem lip [Det.Temper] [MintTheory] (o) :
    h.S.Lipschitz h.s h.G o h.cap (h.half ξ) h.base (h.run o) :=
  a.benefit.lip a.ten a.depth
    ((a.fares_half b).range (a.legal b) a.core_fare o) (a.range o) (a.move b o)

variable [BookTheory] [GenericTheory]

/-! ## Errors from separating both stages -/

theorem balanced_error {p : Path h.S.toBook} (hp : p.Allowed h.s) :
    Price h.clearFee (h.response (h.half ξ) 0 p - h.pair ξ 0 p) := by
  have e := a.residual b hp
  dsimp only at e
  rw [tally_difference, tally_difference, tally_difference, sub_sub] at e
  exact e.mono (by stamp_price h.s.weight_pos)

/-- Change = trills + balanced returns, with clear-price error. -/
theorem plain (t : h.Trial ξ r) {p : Path h.S.toBook} (hp : p.Allowed h.s) :
    Price h.clearFee
      (h.response r 0 p - (h.trill ξ + h.pair ξ) 0 p) := by
  have e := (a.phase_trill b t hp).add (a.balanced_error b hp)
  simp only [modulation, response, Pi.sub_apply] at e
  rw [sub_add_sub_comm, sub_add_sub_cancel] at e
  exact e

theorem paired (t : h.Trial ξ r) {p : Path h.S.toBook} (hp : p.Allowed h.s) :
    Price h.allowance (h.response r 0 p - h.pair ξ 0 p) :=
  (phase_piece t).sub_trans ((a.balanced_error b hp).mono (by stamp_price h.s.weight_pos))
where
  phase_piece (t : h.Trial ξ r) :
      Price h.allowance (h.response r 0 p - h.response (h.half ξ) 0 p) := by
    rw [← Pi.sub_apply, ← Pi.sub_apply, response, response, sub_sub_sub_cancel_right]
    exact a.modulation_price b t hp

/-! ## High and WW -/

section
variable [Det.Temper] [MintTheory]

theorem high_price (t : h.Trial ξ r) (i) (hi : i ∉ LowMark h.s) :
    Price (h.p' - h.s.fy (h.s.v 220)) ((h.response r).jump 0 i) := by
  have lot (o) : Price h.allowance ((h.lot ξ o).jump 0 i) :=
    ((a.lip b o).high i hi).mono (by stamp_calc h.s.weight_pos [])
  rw [Bill.jump, ← sub_add_cancel (h.response r 0 _) (h.pair ξ 0 (.jump i))]
  exact ((a.paired b t (p := .jump i) trivial).add ((lot _).add (lot _))).mono
    (by stamp_price h.s.weight_pos)

theorem ward (t : h.Trial ξ r) (l) (hl : Rot h.s h.S.toBook l) :
    Price h.allowance
      ((h.response r).ww 0 l - ∫ᶻ i, l i • ξ (.E i) ∂tabZ h.S.Wave) := by
  refine (a.paired b t (p := .ww l) hl).sub_trans ?_
  have flux : Price h.allowance
      ((h.pair ξ).ww 0 l - ∫ᶻ i, l i • h.changeU ξ i ∂tabZ h.S.Wave) := by
    refine split_price _ (fun o => (h.lot ξ o).ww 0 l) (fun o => ?_)
    have e := (a.lip b o).flux l hl
    rw [Seats.fluxError, Seats.fluxError, sub_sub_sub_comm, ← integralZ_sub] at e
    refine (Eq.mp (congrArg (Price _) (congrArg (_ - ·) (integralZ_congr fun i _ => ?_))) e).mono
      (by stamp_calc h.s.weight_pos [])
    split
    · rw [base_power, ← sub_mul, KC.smul_def, mul_comm]
      rfl
    · rw [sub_self]

  refine flux.sub_trans (Price.mono ?_ h.allowance_le)
  simp only [← integralZ_sub, ← smul_sub]
  exact price_wave a (hl.lifts.smul ((a.lifts_changeU b).sub b.lifts_E)) fun i =>
    ((hl.price i).smul (a.change_error b i)).mono (by stamp_price h.s.weight_pos)

end

/-! ## Even payment

Specifically on payments note two points:

1. We may need much more accuracy than the `clearFee` budget.
   Use reversal to discard phase changes at even greater accuracy.
2. Mint estimates are for divided payments, but actual change
   in raw payments has a cross term from restoring the divisor.
   The problem is the large **old** divided payment. Use being at
   an actual neutral solution: for the **full** payment this is negligible.
   Thus even the old balanced payment is as small as the unbalanced
   part and our overall savings for unbalanced changes cover this
   cross term also.

So we should get a good reading of velocity plus swap times power change.
-/

private abbrev cash (h : Hall) (r : Row h.S.toBook) (i : Atom h.S.toBook) :=
  (h.S.portion h.s h.G (h.S.side i.2) h.cap r).pay 0 i

omit b in
private theorem old_cash (i : Atom h.S.toBook) :
    Price (deposit h.s (h.S.side i.2) - h.s.fy 1) (cash h h.base i) := by
  let old := (h.read h.base).pay 0 i
  have e := a.voyage.pay_residual a.depth 0 i
  rw [Pi.zero_apply, add_zero] at e
  rw [← sub_sub_cancel old (cash h h.base i)]
  refine Price.sub ((a.cleared.pay 0 i).mono ?_) e
  rw [deposit]; split <;> stamp_price h.s.weight_pos

variable [Det.Temper] [MintTheory]

omit [BookTheory] [GenericTheory] in
private theorem divided (i : Atom h.S.toBook) :
    Price (h.asking i.2)
      (cash h (h.half ξ) i / (h.half ξ).power i.2 - cash h h.base i / h.U i.2 -
        h.call ξ i.2) := by
  have e := (a.lip b (h.S.side i.2)).pay i rfl (a.power_ne b _) (b.real_half h _)
    (by rw [base_power]; exact a.U_ne _) (by rw [base_power, real_U])
  rw [Seats.payError, Seats.payError, sub_sub_sub_comm, add_sub_add_comm, pace,
    add_sub_add_left_eq_sub, base_power, base_power,
    show h.base.pace i.2 0 = _ from row_pace h.r i.2, add_sub_cancel_left, ← smul_sub] at e
  refine (e.mono (by stamp_calc h.s.weight_pos [])).sub_trans ?_
  rw [call, add_comm (ξ _), add_sub_add_right_eq_sub, KC.smul_def, ← mul_sub]
  refine ((a.swap_price i.2).mul (a.change_error b _)).mono ?_
  stamp_calc h.s.weight_pos [side_minimum h.s (h.S.side i.2)]

omit a b [Det.Temper] [MintTheory] [BookTheory] [GenericTheory] [Casting]
  [ResetKit] [ResetTheory] [ColdTheory] [Request] [Design] [Forecast] in
private theorem cash_formula {u v f : KC} (y y' c : KC)
    (ne : u ≠ 0) (ne' : v ≠ 0) (e : v = u * f) :
    y' - y - u * c =
      v * (y' / v - y / u - c) + y * (f - 1) + (v - u) * c := by
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ ne', e,
    mul_comm u f, mul_assoc, mul_div_cancel₀ _ ne]
  ring

private theorem cash_price (i : Atom h.S.toBook) :
    Price (h.target i.2)
      (cash h (h.half ξ) i - cash h h.base i - h.U i.2 * h.call ξ i.2) := by
  rw [cash_formula _ _ _ (a.U_ne _) (a.power_ne b _) (h.half_power ξ _)]
  refine Price.add (Price.add ?_ ?_) ?_
  · have e := (a.price_U i.2).mul (a.factorSq_unit b i.2).price
    rw [← half_power] at e
    exact (e.mul (a.divided b i)).mono (by stamp_calc h.s.weight_pos [])
  · exact ((a.old_cash i).mul (a.factorSq_change b i.2)).mono
      ((h.target_le _).trans (h.wage_gain _))
  · exact ((a.change_token b _).mul (a.call_price b _)).mono
      ((h.target_le _).trans (by stamp_price h.s.weight_pos))

theorem half_pay (i : Atom h.S.toBook) :
    Price (h.target i.2)
      ((h.response (h.half ξ)).pay 0 i - h.U i.2 * h.call ξ i.2) := by
  have e := a.pay_residual b i
  dsimp only at e
  rw [tally_difference, tally_difference] at e
  exact Price.sub_trans (e.mono (h.target_le _)) (a.cash_price b i)

theorem even (t : h.Trial ξ r) (i) :
    Price (h.target i)
      (((h.response r).pay 0 (1, i) + (h.response r).pay 0 (-1, i)) / 2 -
        h.U i * h.call ξ i) := by
  have center (i) : Price (h.target i)
      (((h.response (h.half ξ)).pay 0 (1, i) + (h.response (h.half ξ)).pay 0 (-1, i)) / 2 -
        h.U i * h.call ξ i) := by
    have e := half_price ((a.half_pay b (1, i)).add (a.half_pay b (-1, i)))
    rw [sub_add_sub_comm, sub_div, ← mul_two, mul_div_cancel_right₀ _ coin.ne_zero] at e
    exact e
  refine Price.sub_trans ?_ (center i)
  rw [← sub_div, add_sub_add_comm]
  simp only [Bill.pay, response, Pi.sub_apply, sub_sub_sub_cancel_right]
  exact a.phase_even b t i

end Kit

/-! ## Regularity -/

section
omit [Casting] [ResetKit]

structure ValidRead (h : Hall) (P : Bill h.S.toBook) : Prop where
  pad : Padded (P.jump 0)
  pay : Lifts (P.pay 0)

/-- DC test. -/
abbrev showAt (h : Hall) (P : Bill h.S.toBook) :=
  h.S.tested h.s h.G 0 (P.jump 0) (P.pay 0)

namespace ValidRead
variable {P Q : Bill h.S.toBook} {v : Ribbon}

theorem smooth (p : Bill.Smooth h.s P) : ValidRead h P :=
  ⟨(p.jump 0).padded, ((LiftsOn.const 0).pair .id).post p.lifts_pay⟩

theorem add (p : ValidRead h P) (q : ValidRead h Q) : ValidRead h (P + Q) :=
  ⟨p.pad.add q.pad, p.pay.add q.pay⟩

theorem sub (p : ValidRead h P) (q : ValidRead h Q) : ValidRead h (P - Q) :=
  ⟨p.pad.sub q.pad, p.pay.sub q.pay⟩

theorem lifts_outlay (p : ValidRead h P) : Lifts (h.outlay P) :=
  ((((LiftsOn.const _).pair .id).post p.pay).sub
    (((LiftsOn.const _).pair .id).post p.pay)).div (.const 2) (fun _ _ => coin.ne_zero)

variable [RoundKit] [GenericTheory]

theorem test_add (p : ValidRead h P) (q : ValidRead h Q) (hv : Padded v) :
    h.showAt (P + Q) v = h.showAt P v + h.showAt Q v :=
  h.S.tested_add h.s h.G 0 _ _ p.pad q.pad hv

theorem test_sub (p : ValidRead h P) (q : ValidRead h Q) (hv : Padded v) :
    h.showAt (P - Q) v = h.showAt P v - h.showAt Q v :=
  h.S.tested_sub h.s h.G 0 _ _ p.pad q.pad hv

end ValidRead
end

namespace Kit

variable [ResetTheory] [ColdTheory] [BookTheory] [GenericTheory]
variable (a : h.Kit w)
include a

theorem valid_response (t : h.Trial ξ r) : ValidRead h (h.response r) := by
  obtain ⟨_, hr⟩ := t.valid
  exact (ValidRead.smooth (voice_smooth a.prism hr a.depth)).sub
    (.smooth (voice_smooth a.prism a.row a.depth))

theorem old_portion (o) :
    ValidRead h (h.S.portion h.s h.G o h.cap h.base) :=
  .smooth (portion_smooth a.prism a.row a.depth o)

variable (b : h.Small ξ)
include b

theorem new_portion (o) :
    ValidRead h (h.S.portion h.s h.G o h.cap (h.half ξ)) :=
  .smooth (portion_smooth a.prism (a.legal b) a.depth o)

theorem valid_lot (o) : ValidRead h (h.lot ξ o) :=
  (a.new_portion b _).sub (a.old_portion _)

theorem valid_pair : ValidRead h (h.pair ξ) :=
  (a.valid_lot b _).add (a.valid_lot b _)

theorem valid_trill : ValidRead h (h.trill ξ) :=
  .smooth ((a.booth_ok.ticket a.row a.depth).smooth (a.cells b))

/-! ## Odd payments -/

theorem outlay_eq (r) (i) :
    h.outlay (h.response r) i = h.outlay (h.modulation ξ r) i := by
  have hf : Bill.Reversible h.s (h.read (h.half ξ)) :=
    voice_rev a.prism (a.legal b) a.depth (a.rev ξ)
  have hb : Bill.Reversible h.s (h.read h.base) :=
    voice_rev a.prism a.row a.depth a.row_rev
  have eq (P : Bill h.S.toBook) (hp : Bill.Reversible h.s P) :
      h.outlay (h.read r - P) i = h.outlay (h.read r) i := by
    have e : P 0 (.pay (-1, i)) = P 0 (.pay (1, i)) := by
      simpa only [neg_zero] using hp.pay 0 (1, i)
    simp only [outlay, Bill.pay, Pi.sub_apply, e, sub_sub_sub_cancel_right]
  exact (eq _ hb).trans (eq _ hf).symm

theorem lock [PrimTheory] (t : h.Trial ξ r) (z) :
    Price h.p' (h.voice (h.response r) z - ξ (.L z)) := by
  rw [← a.trill_voice b z, voice, voice, ← integralZ_sub]
  simp only [← smul_sub]
  refine price_wave a ((((LiftsOn.const _).pair .id).post a.net.lifts_dual).smul
    ((a.valid_response t).lifts_outlay.sub (a.valid_trill b).lifts_outlay)) (fun i => ?_)
  rw [a.outlay_eq b, outlay, outlay, ← sub_div, sub_sub_sub_comm]
  have e (u) := a.phase_trill b t (p := .pay (u, i)) trivial
  exact ((a.net.price_dual _ i).smul (half_price ((e 1).sub (e (-1))))).mono
    (by stamp_price h.s.weight_pos)

end Kit

/-! ## Power echo

Testing the change from the neutral to halfway trial. Source is the
balanced part on each side. In the Mint formula, consider the quadratic
term

`power i * power j * coefficient i / 2`.

We use symmetry of the coefficient across the bond (`j = bond i`) to pool
both legs in its variation, so that the variation of power appears
always on our own leg, with no factor of 1/2.
-/

section
omit [Casting]
variable (h) (v : Ribbon)

def coefficient (i) :=
  (h.S.swapRate h.s h.G i : KC) * h.S.reaction h.s h.G v i

def head (r : Row h.S.toBook) (i) :=
  r.power i * (h.S.response h.s h.G v i +
    h.S.swapRate h.s h.G i • (r.power (h.S.bond i) * h.S.reaction h.s h.G v i / 2))

abbrev report := tonePower h.S h.s h.G h.r.amp v

omit [ResetKit] in
theorem report_eq (i) :
    h.report v i = h.S.response h.s h.G v i + h.U (h.S.bond i) * h.coefficient v i := by
  rw [report, tonePower, KC.smul_def, KC.ofK_mul, KC.ofK_pow, coefficient, mul_assoc,
    mul_left_comm]

variable (ξ)

/-- Second order remainder after pooling. -/
def rest (ξ : Slice h.S.toBook) (v : Ribbon) (i) :=
  (h.changeU ξ i - ξ (.E i)) * h.report v i +
    h.changeU ξ i * h.changeU ξ (h.S.bond i) * h.coefficient v i / 2

end

namespace Kit

variable [Det.Temper] [MintTheory] {v : Ribbon}
variable (a : h.Kit w) (b : h.Small ξ) (hv : Det.Eligible h.s 0 v)
include a

theorem bond_coeff (v) (i) :
    h.coefficient v (h.S.bond i) = h.coefficient v i := by
  rw [coefficient, a.stock.mass.symm, a.benefit.bond_reaction]
  rfl

include hv

theorem lifts_coeff : Lifts (h.coefficient v) :=
  a.stock.mass.lifts.ofK.mul (a.benefit.lifts_reaction v hv)

theorem lifts_report : Lifts (h.report v) := by
  simp only [show h.report v = _ from funext (h.report_eq v)]
  exact (a.stock.lifts_response v hv).add
    ((a.valid.lifts_bond.post a.lifts_U).mul (a.lifts_coeff hv))

theorem price_coeff (hs : Det.Sized h.s h.G 0 v) (i) :
    Price (-h.s.fy 2) (h.coefficient v i) :=
  ((a.swap_price i).mul (a.benefit.price_reaction v hv hs i)).mono
    (by stamp_price h.s.weight_pos)

theorem price_report (hs : Det.Sized h.s h.G 0 v) (i) :
    Price (-h.s.fy 2) (h.report v i) := by
  rw [report_eq]
  refine ((a.benefit.price_response v hv hs i).mono ?_).add
    (((a.unit_price _).mul (a.price_coeff hv hs i)).mono (by rw [zero_add]))
  rw [Det.inkPrice, Params.pole, ite_eq_right (by decide)]
  stamp_price h.s.weight_pos

include b
variable [GenericTheory]

theorem remainder (hs : Det.Sized h.s h.G 0 v) :
    Price h.p' (∫ᶻ i, h.rest ξ v i ∂tabZ h.S.Wave) := by
  have l := a.lifts_changeU b
  refine price_wave a (((l.sub b.lifts_E).mul (a.lifts_report hv)).add
    (((l.mul (a.valid.lifts_bond.post l)).mul (a.lifts_coeff hv)).div (.const 2)
      (fun _ _ => coin.ne_zero))) fun i => ?_
  exact (((a.change_error b i).mul (a.price_report hv hs i)).add
    (half_price (((a.change_token b i).mul (a.change_token b _)).mul
      (a.price_coeff hv hs i)))).mono (by stamp_price h.s.weight_pos)

theorem joint :
    (∫ᶻ i, h.head v (h.half ξ) i - h.head v h.base i ∂tabZ h.S.Wave) -
      (∫ᶻ i, ξ (.E i) * h.report v i ∂tabZ h.S.Wave) =
      ∫ᶻ i, h.rest ξ v i ∂tabZ h.S.Wave := by
  let borrowed i := h.changeU ξ i * h.U (h.S.bond i) * h.coefficient v i / 2
  have lb : Lifts borrowed :=
    (((a.lifts_changeU b).mul (a.valid.lifts_bond.post a.lifts_U)).mul (a.lifts_coeff hv)).div
      (.const 2) (fun _ _ => coin.ne_zero)
  have e := tabInt_comp a.valid.lifts_bond
    (Function.Involutive.bijective a.valid.bond_bond) lb
  refine Eq.trans (b := ∫ᶻ i, h.rest ξ v i + (borrowed (h.S.bond i) - borrowed i)
    ∂tabZ h.S.Wave) ?_ (by rw [integralZ_add, integralZ_sub, e, sub_self, add_zero])
  rw [← integralZ_sub]
  refine integralZ_congr fun i _ => ?_
  simp only [borrowed, a.bond_coeff, a.valid.bond_bond, rest, report_eq, head, KC.smul_def,
    changeU, base_power]
  unfold coefficient
  ring

variable [BookTheory] [ResetTheory] [ColdTheory] [RoundKit]

theorem pool (hs : Det.Sized h.s h.G 0 v) :
    Price h.p'
      (h.showAt (h.pair ξ) v - ∫ᶻ i, ξ (.E i) * h.report v i ∂tabZ h.S.Wave) := by
  have e := a.remainder b hv hs
  rw [← a.joint b hv] at e
  refine Price.sub_trans ?_ e
  rw [pair, (a.valid_lot b _).test_add (a.valid_lot b _) hv.pad.padded]
  refine split_price _ (fun o => h.showAt (h.lot ξ o) v) (fun o => ?_)
  rw [lot, (a.new_portion b o).test_sub (a.old_portion o) hv.pad.padded]
  have f := (a.lip b o).test v hv hs
  rw [Seats.testError, Seats.testError, sub_sub_sub_comm, ← integralZ_sub] at f
  refine Eq.mp (congrArg (Price _) (congrArg (_ - ·) (integralZ_congr fun i _ => ?_)))
    (f.mono (by stamp_calc h.s.weight_pos []))
  split
  · rfl
  · rw [sub_self]

end Kit

/-! ## Phase echo, and full low response -/

namespace Kit

variable [ResetTheory] [ColdTheory] [BookTheory] [GenericTheory] [RoundKit]
variable [ModeTheory] [Test]
variable {v : Ribbon}
variable (a : h.Kit w) (b : h.Small ξ)
include a b

theorem phase_echo [IntegrationTheory] (hv : Det.Eligible h.s 0 v) :
    h.showAt (h.trill ξ) v =
      ∫ᶻ z, ξ (.L z) * toneLock h.S h.s h.G v z ∂tabZ h.S.Lock := by
  have pv := hv.pad.padded
  have tv := Prim.testIn hv
  have hb := a.valid.toStructural
  have k := a.booth_ok.ticket a.row a.depth
  let g z u := h.booth.tested (h.S.dir z u) v
  refine (k.tested_tally (a.cells b) a.isCalm 0 pv (fun _ => tv)).trans
    ((a.trill_rule (g := g)
      (k.cellwise_tested (a.cells b) a.isCalm 0 pv (fun _ => tv)) ?_).trans ?_)
  · intro z u
    simp only [atLock, cue_dir hb, sub_zero]
    exact (event_scale a.booth_ok a.row z u).tested h.G
      (a.booth_ok.splash_pad (dir_shelves hb z u)).padded pv
  · refine integralZ_congr fun z _ => ?_
    unfold g
    rw [← a.booth_ok.tested_rev (dir_shelves hb z (-1)) pv (fun _ => tv),
      Cabin.dir_pos, Cabin.dir_neg, Ink.flip_flip, div_mul_eq_mul_div, mul_div_assoc]
    rfl

variable [Det.Temper] [Det.TemperLaw]

theorem plain_test (t : h.Trial ξ r) (hv : Det.Eligible h.s 0 v) (hs : Det.Sized h.s h.G 0 v) :
    Price h.p'
      (h.showAt (h.response r) v - (h.showAt (h.trill ξ) v + h.showAt (h.pair ξ) v)) := by
  have trill := a.valid_trill b
  have pair := a.valid_pair b
  have res := a.valid_response t
  have l := res.sub (trill.add pair)
  rw [← trill.test_add pair hv.pad.padded, ← res.test_sub (trill.add pair) hv.pad.padded]
  have tv := Prim.testIn hv
  exact ((Book.rules a.isValid a.valid.toValid).tested_price a.isCalm l.pad l.pay tv.pad
    (fun _ => tv) (fun i => a.plain b t (p := .jump i) trivial)
    (fun i => a.plain b t (p := .pay i) trivial)
    (Det.TemperLaw.size a.isValid a.isCalm hv hs).price).mono
    (by stamp_price h.s.weight_pos)

variable [IntegrationTheory] [MintTheory]

theorem low (t : h.Trial ξ r) (hv : Det.Eligible h.s 0 v) (hs : Det.Sized h.s h.G 0 v) :
    Price h.p' (h.showAt (h.response r) v - Tune.D h.S h.s h.G h.r.amp ξ v) := by
  refine (a.plain_test b t hv hs).sub_trans ?_
  rw [a.phase_echo b hv, Tune.D, add_comm _ (h.showAt _ _), add_sub_add_right_eq_sub]
  exact a.pool b hv hs

/-! ## Closing the contracts -/

theorem complete [PrimTheory] (t : h.Trial ξ r) :
    h.Response ξ (h.response r) where
  even := a.even b t
  ward := a.ward b t
  lock := a.lock b t
  high := a.high_price b t
  low _ := a.low b t

end Kit

theorem Ready.kit [BrokerTheory] [Det.Temper] [MintTheory] [BookTheory] [ColdTheory]
    (r : h.Ready) : ∃ w, h.Kit w := by
  obtain ⟨w, _, hp, st⟩ := r.location
  have a := boarding hp r.seats st.aboard
  have b := a.benefit
  refine ⟨w, a, r.net, r.deep, r.depth, st.cleared _ r.deep r.depth, b.booth_valid,
    b.renders.lifts_j, ?_, ?_⟩
  · intro z
    have len := dir_shelves a.valid.toStructural z 1
    rw [Cabin.dir_pos] at len
    exact b.booth_valid.action_conj len
  · intro z
    exact ((b.fees rfl).charge z).2.mono (by stamp_price h.s.weight_pos)

end Hall
end

section

open ZoomCalc Pod Soft

theorem dcTheory [Request] [Design] [Forecast] [Casting] [ResetKit] [Det.Temper]
    [ResetTheory] [BrokerTheory] [MintTheory] [ColdTheory] [BookTheory]
    [GenericTheory] [IntegrationTheory] [RoundKit]
    [ModeTheory] [Test] [Det.TemperLaw] [PrimTheory] :
    DCTheory where
  ticket r := by
    obtain ⟨_, a⟩ := r.kit
    exact a.ticket
  response r b t := by
    obtain ⟨_, a⟩ := r.kit
    exact a.complete b t

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Tune.dcTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune
