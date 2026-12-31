module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Cabin.SysNeutralBoarding
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Cabin.SysNeutralVoyage

/-!
# Pilot changes and changes of the catalog

ADS neutral equations.

For the position in a neutral solve:
* structure of the jump calculation (direct terms versus the aft mask),
* loft (no exposed fruits outside the width),
* voyage bounds for changes as well as static estimates.

Two kinds of transition:
* pilot motion with fixed solver coordinates,
* graft the old data onto new seats with a team pending.

Then we put the estimates to be proved for nonlinear response
into a `Charter` and show how to obtain the trainer alliance.

Finally some economics common to training and DC response:
reindexing and pricing actual lock event readings from the
primitive instruments, and prerequisites for balanced estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Cabin

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Stamp StampCalc

section

open ZoomCalc
open scoped FastAdd
open Pod Pod.Duty Soft
open Anchor (Step)
open Trainer (Eligible)
variable [Zoom] [Request] [Design] [Forecast] [Casting]
variable {s : Stage} {G : Rest} {w : ℝ}
variable {S : Seats} {t : Step} {p : Option Team} {r : S.Dock}

theorem Venue.prism (h : Venue S s G w t) : (S.scene s G).Valid where
  stage := h.isValid
  pilot := h.isCalm
  book := h.valid.toValid
  lifts_rho := h.stock.lifts_carrier
  lifts_delta := h.stock.lifts_micro
  ann := h.stock.ann
  rho := h.stock.price_carrier.mono (by stamp_calc s.weight_pos [])
  delta := h.stock.price_micro

variable {x : ℤˣ → ℝ}
namespace Fares

variable {b : Book} {a a' : Row b}

omit [Casting]

theorem pays (h : Fares s x a) : Pays s x a where
  strike i j := by
    by_cases e : a.strike i j = 0
    · rw [e]; exact .zero
    rw [h.dc.strike _ _ e]
    exact (h.strike i).mono (add_le_add ((wage_strike s i).trans
      (by stamp_calc s.weight_pos [(gross_near s (b.weight i.2)).1])) le_rfl)
  pace i j := by
    by_cases e : a.pace i j = 0
    · rw [e]; exact .zero
    rw [h.dc.pace _ _ e]
    exact (h.pace i).mono (add_le_add
      ((wage_pace s _).trans (by stamp_calc s.weight_pos [])) le_rfl)
  reset o := (h.reset o).mono (add_le_add
    ((wage_reset s).trans (by stamp_calc s.weight_pos [])) le_rfl)
  thru _ := by rw [h.thru]; exact .zero
  needle o j := by
    by_cases e : a.needle j = 0
    · rw [e]; exact .zero
    rw [h.dc.needle _ e]
    exact (h.needle o).mono (add_le_add
      ((wage_needle s).trans (by stamp_calc s.weight_pos [])) le_rfl)

theorem rent (h : Fares s 0 a) : (wage s b).Pays a :=
  pays_iff.mp h.pays

end Fares

omit [Casting] in
theorem capacity (s : Stage) : 10 ≤ s.shelves := by
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_ofNat]
  stamp_price

omit [Casting] in
theorem near_here {b : Book} (π : Prism s b) (d z) : Cold.Near π π d z where
  pilot := ⟨by rw [sub_self]; exact .zero, by rw [sub_self]; exact .zero⟩
  rho := by rw [sub_self]; exact .zero
  delta := by rw [sub_self]; exact .zero
  shift _ := by rw [sub_self]; exact .zero

section
variable [ResetKit]

/-- Jump excluding direct costs. -/
def steerage {b : Book} (s : Stage) (G : Rest) (r : b.Dock) : Ribbon :=
  ((r.tree s G).tally s.shelves (aft b)).jump 0

variable [ResetTheory] [ColdTheory]
variable {r' : S.Dock}

namespace Boarding
variable (h : Boarding S s G w t p r)
include h

theorem row : (r.row s G).Valid s (working s) :=
  h.row_valid (working_width s)

theorem sound : Cold.Sound (S.scene s G) (r.row s G) (working s) :=
  h.prism.sound h.row

theorem harvest {d : D} (hd : d.size ≤ s.shelves) :
    (r.tree s G).Harvest s (r.row s G) (working s) d :=
  h.sound.harvest hd

theorem voyage : Voyage s 0 (r.tree s G) :=
  Cabin.voyage h.prism h.row h.fares.rent

theorem loft {u} (hu : Outside r.width u) :
    Loft s (r.tree s G) u :=
  fun {_ _ _} hd sl he =>
    hu.zero (h.sound.angle (row_dc _) h.stock.reserveWF _ h.width_pos h.width_le
      (isThin h.pilot h.wide) ⟨_, _, span_ok s, h.reset.awake, rfl⟩ _ _ _ hd sl he)

theorem resetJump :
    (r.tree s G).jump (Degree.ofToken .reset) 0 0 = -r.badge := by
  refine (h.sound.jump_reset ?_ ?_ 0).trans ?_
  · rw [Degree.ofToken, MI.size_basis]
    exact le_trans (by decide) (capacity s)
  · rw [Slim, Degree.grade_ofToken]
    exact ⟨MI.basis_ne (by decide), MI.basis_ne (by decide)⟩
  · rw [ite_eq_left ⟨rfl, rfl⟩]
    exact congrArg Neg.neg h.reset_badge

theorem needleJump :
    (r.tree s G).jump (Degree.ofToken .needle) 0 0 = r.script :=
  (h.sound.needle _ (le_trans (by decide) (capacity s))).trans
    (row_needle (s := s) (G := G) r)

theorem jump [GenericTheory] [BookTheory] :
    r.jump s G = steerage s G r - r.badge + r.script := by
  funext u
  rw [sub_eq_add_neg, ← h.resetJump, ← h.needleJump]
  exact h.voyage.toRoutes.direct le_rfl (le_trans (by decide) (capacity s)) 0 (p := .jump u) trivial

end Boarding

theorem Cruise.voyage (h : Cruise S s G w t p x r r') :
    Voyage s x (r'.tree s G - r.tree s G) :=
  voyage_sub h.after.prism h.after.row h.after.fares.rent
    h.before.prism h.before.row h.before.fares.rent h.fares.pays
    (fun _ _ _ => near_here ..)

end

/-! ## Silent regime

In the solo step, if script is zero there is angular suppression
for the **whole jump**. In fact:

* No terms outside Slim.
* No unbalanced terms (no locks) and no high wave colors, so
  every term has the exposure.
-/

section

omit [Casting]

open Classical in
private def filter (b : Book) (p : Option Team) (off : Prop) : Scale b where
  strike i := if p = some (b.team i.2) then 0 else 1
  pace _ := 1
  reset := 1
  thru := 0
  needle := if off then 0 else 1

private theorem lifts_filter {b : Book} (hb : b.Structural s) (p off) :
    Lifts (filter b p off).strike :=
  LiftsOn.id.snd.post (hb.lifts_team.standard fun t =>
    if p = some t then 0 else 1)

end

namespace Boarding

variable [ResetKit]
variable (h : Boarding S s G w t p r)
include h

local notation "σ" => filter S.toBook p (r.script = 0)

private theorem filter_act : (σ).act (r.row s G) = r.row s G := by
  classical
  unfold filter Scale.act
  simp only [one_smul, zero_smul]
  refine Row.ext (funext fun i => ?_) rfl rfl rfl ?_
  · dsimp only
    split
    next e =>
      rw [zero_smul]
      funext j
      by_cases hj : j = 0
      · rw [hj, row_strike, h.zero_amp _ e, KC.ofK_zero]
        rfl
      · exact (dc_strike (row_dc r) i hj).symm
    next => exact one_smul _ _
  · dsimp only
    split
    next e =>
      rw [zero_smul]
      funext j
      by_cases hj : j = 0
      · rw [hj, row_needle, e]
        rfl
      · exact (dc_needle (row_dc r) hj).symm
    next => exact one_smul _ _

variable [ResetTheory] [ColdTheory]

/-- Only paid-for letters arise in a reading. -/
theorem lit_letters {d m i} {q : Path S.toBook}
    (hd : d.size ≤ s.shelves) (hq : q.Allowed s) (ne : (r.tree s G).read d m i q ≠ 0) :
    (∀ a ∈ m, p ≠ some (S.team a.2)) ∧ (r.script = 0 → Slim d) := by
  have e := ((h.sound.natural d m i hd).scale σ (lifts_filter h.valid.toStructural _ _)).read q hq
  rw [h.filter_act] at e
  have pn : (σ).prod d m ≠ 0 := by
    intro z
    rw [z, zero_mul] at e
    exact ne e
  obtain ⟨pw, pt⟩ := mul_ne_zero_iff.mp pn
  have zero t (hz : (σ).token t = 0) : d.grade t = 0 := by
    by_contra ha
    exact pt (Finset.prod_eq_zero (MI.mem_letters t) (by rw [hz, zero_pow ha]))
  exact ⟨fun a ha he => pw (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨a, ha, ite_eq_left he⟩)),
    fun off => ⟨zero _ rfl, zero _ (ite_eq_left off)⟩⟩

end Boarding

namespace Venue

variable (h : Venue S s G w .solo)
include h

theorem solo (i) : BaseTeam (S.team i) := by
  have ha := h.appears i
  cases e : S.team i with
  | soloR => exact .inl rfl
  | soloT => exact .inr rfl
  | _ => simp [e, Appears] at ha

theorem small (i) : ¬ (S.weight i).high ∧ S.weight i ≠ .resHi ∧ S.team i ≠ .tanner := by
  have ha := h.solo i
  unfold Book.team at ha ⊢
  revert ha
  cases S.weight i <;> decide

theorem exposed [BookTheory] {o d m} (hp : Permit s S.toBook o d m) :
    S.Exposure s m := by
  refine ⟨hp.count.card_le.trans hp.size,
    h.valid.decoding.no_clear hp.store_cap hp.pure.1 ?_, ?_⟩
  · exact le_trans (Multiset.countP_eq_zero.mpr (fun i _ => (h.small i.2).1)).le (by decide)
  · rcases Int.units_eq_one_or o with rfl|rfl
    · exact .inr ⟨hp.atom, le_trans
        (Multiset.countP_eq_zero.mpr (fun i _ => (h.small i.2).2.2)).le (by decide)⟩
    · exact .inl ⟨hp.atom, le_trans
        (Multiset.countP_eq_zero.mpr (fun i _ => (h.small i.2).2.1)).le (by decide)⟩

end Venue

theorem Boarding.silent [ResetKit] [ResetTheory] [ColdTheory] [BookTheory]
    (h : Boarding S s G w .solo p r) (off : r.script = 0)
    (u) (hu : Outside r.width u) :
    r.jump s G u = 0 := by
  refine Eq.trans (settle_congr ?_) (settle_zero ..)
  intro d hd m hm
  by_cases e : S.neutralMask d m = 0
  · rw [e, zero_mul]
  have pur := ((neutralGate h.valid.toStructural).mask hd hm e).2
  by_contra ne
  have nt := right_ne_zero_of_mul ne
  obtain ⟨_, hp⟩ := h.voyage.support hd (p := .jump u) trivial nt pur
  exact nt (h.loft hu hd ((h.lit_letters hd (q := .jump u) trivial nt).2 off) (h.exposed hp))

/-! ## Changing pilots

Carry the same data, increasing the width, to a nearby pilot.
The invoice is stable with joint gain. In particular
* in payroll we gain the pilot price (up to small slack),
* in jump also twice the basic Reserve cost,
* outside the new width: pilot price plus **signal** price.

This gives the starting estimates for solving again.
-/

def carried {b : Book} (r : b.Dock) (w' : ℝ) : b.Dock := { r with width := w' }

section

variable [ResetKit]

structure Ferry (S : Seats) (s : Stage) (G H : Rest) (w w' δ : ℝ) (t : Step) (r : S.Dock) : Prop where
  before : Boarding S s G w t none r
  after : Boarding S s H w' t none (carried r w')
  wider : r.width ≤ w'
  floor : t.floor s.toParams - s.fy 1 ≤ δ
  bound : δ ≤ s.fy (s.v 231.98)
  close : G.Close H δ
  carrier : Price (δ - s.fy 10) (S.carrier s H - S.carrier s G)
  quiet : t = .solo → r.script = 0
  tol_jump : Price (tolerance s) (r.jump s G)
  tol_pay : Price (tolerance s) (r.payroll s G)

variable {H : Rest} {w' δ : ℝ}

theorem ferry [BrokerTheory] {j}
    (v : Venue S s G w t) (st : S.Station s G w t j r)
    (hp : Eligible s H w') (hw : 10000 * w ≤ w')
    (hl : t.floor s.toParams - s.fy 1 ≤ δ) (hb : δ ≤ s.fy (s.v 231.98))
    (hc : G.Close H δ) :
    Ferry S s G H w w' δ t r := by
  obtain ⟨ready, carrier⟩ := v.ready.move v.isValid v.isCalm (calm hp) hl hc
  have hw' : r.width ≤ w' := st.aboard.thin.le.trans (by linarith [v.pilot.pos])
  refine ⟨v.board st.aboard, (venue hp ready).board ?_, hw', hl, hb, hc, carrier,
    st.quiet, st.jump, st.pay⟩
  exact { st.aboard with
    wide := le_rfl
    thin := (show w' < _ by linarith [hp.pos])
    badge := st.aboard.badge.wider hw' }

namespace Ferry

abbrev fare (s : Stage) (δ : ℝ) := δ - s.fy (s.v 191)

variable (h : Ferry S s G H w w' δ t r)
include h

theorem near (d) : Cold.Near (S.scene s G) (S.scene s H) d (fare s δ) where
  pilot := by
    have he : fare s δ + overhead s ≤ δ := by stamp_calc s.weight_pos []
    exact ⟨h.close.g.mono he, h.close.lam.mono he⟩
  rho := by
    rw [← neg_sub]
    exact h.carrier.neg.mono (by stamp_calc s.weight_pos [])
  delta := (sub_self (S.micro s) ▸ Price.zero)
  shift _ := (sub_self (S.micro s) ▸ Price.zero)

theorem wider_pilot : w ≤ w' := h.before.wide.trans h.wider

theorem price_ge : Reset.tiny s / 2 ≤ δ :=
  (le_trans (by stamp_calc s.weight_pos []) (step_floor s t)).trans h.floor

local notation "R" => carried r w'

variable [ResetTheory]

theorem flash :
    Anchor.Close (sleeve (100 * w')) (badgePay s + δ - Reset.toll s)
      (r.flash s G) ((R).flash s H) :=
  (h.before.lit.change_pilot h.after.lit h.wider_pilot h.price_ge h.close).1

theorem fares : Fares s (fun _ => fare s δ) (r.row s G - (R).row s H) where
  dc := Fares.dc_sub (row_dc _) (row_dc _)
  thru := sub_zero _
  strike i := by
    change Price _ ((r.row s G).strike i 0 - (r.row s G).strike i 0)
    rw [sub_self]; exact .zero
  pace i := by
    change Price _ ((r.row s G).pace i 0 - (r.row s G).pace i 0)
    rw [sub_self]; exact .zero
  reset _ := (h.before.lit.change_pilot h.after.lit h.wider_pilot h.price_ge h.close).2.mono
    (by stamp_calc s.weight_pos [])
  needle _ := by
    change Price _ ((r.row s G).needle 0 - (r.row s G).needle 0)
    rw [sub_self]; exact .zero

variable [ColdTheory]

theorem voyage : Voyage s (fun _ => fare s δ) (r.tree s G - (R).tree s H) :=
  voyage_sub h.before.prism h.before.row h.before.fares.rent
    h.after.prism h.after.row h.after.fares.rent h.fares.pays
    (fun d _ _ => h.near d)

variable [GenericTheory] [BookTheory]

private theorem jump_diff :
    ((r.tree s G - (R).tree s H).tally s.shelves (aft S.toBook)).jump 0 =
      r.jump s G - (R).jump s H := by
  rw [tally_difference, h.before.jump, h.after.jump]
  change steerage s G r - steerage s H (R) =
    _ - (steerage s H (R) - r.badge + r.script)
  rw [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]

theorem jump : Price (2 * s.rCost + δ - slack s) ((R).jump s H) := by
  have hp := jump_basic h.voyage le_rfl 0
  rw [h.jump_diff] at hp
  rw [← sub_sub_cancel (r.jump s G) ((R).jump s H)]
  exact (h.tol_jump.mono (by stamp_calc s.weight_pos [h.bound])).sub
    (hp.mono (by stamp_calc s.weight_pos []))

theorem upper (u) (hu : Outside w' u) :
    Price (signal s + δ - slack s) ((R).jump s H u) := by
  have hp := h.voyage.jump_loft le_rfl (.flat ..) 0
    (Loft.sub (h.before.loft (hu.smaller h.wider)) (h.after.loft hu))
  rw [h.jump_diff, Pi.sub_apply] at hp
  rw [← sub_sub_cancel (r.jump s G u) ((R).jump s H u)]
  exact ((h.tol_jump _).mono (by stamp_calc s.weight_pos [h.bound])).sub
    (hp.mono (by stamp_calc s.weight_pos []))

theorem pay : Price (δ - slack s) ((R).payroll s H) := by
  intro i
  rw [← sub_sub_cancel (r.payroll s G i) ((R).payroll s H i)]
  refine ((h.tol_pay _).mono (by stamp_calc s.weight_pos [h.bound])).sub ?_
  rw [Book.Dock.payroll, Book.Dock.payroll, show (R).power i = r.power i from rfl,
      ← sub_div, ← KC.sub_re]
  have hp := h.voyage.pay_price le_rfl 0 (1, i)
  rw [tally_difference] at hp
  exact (hp.re.div (h.before.low_payout h.before.valid.toPriced i (by simp))).mono
    (by stamp_calc s.weight_pos [])

end Ferry
end

/-! ## Grafting

Insert an entire team, filling by zero the coordinates on new
waves (pending). The invoice on the old coordinates and jump is
unchanged **exactly**:

* homogeneity restricts readings to ink on the old waves,
* naturality on this ink,
* cue and neutral mask compatibility,
* reindexing.
-/

def graft (S : Seats) (r : S.Dock) (a : Album) (v : S.Update a) : (S.extend a v).Dock where
  amp := Sum.elim r.amp 0
  vel := Sum.elim r.vel 0
  badge := r.badge
  script := r.script
  width := r.width

structure Insertion (S : Seats) (s : Stage) (G : Rest) (w : ℝ)
    (t t' : Step) (r : S.Dock) (a : Album) (v : S.Update a) : Prop where
  next : t.Next t'
  before : Boarding S s G w t none r
  after : Venue (S.extend a v) s G w t'
  valid : a.Valid s
  only : a.Only t'.arrival

variable {t' : Step}

theorem insertion [BrokerTheory] (h : Boarding S s G w t none r) (hn : t.Next t') :
    ∃ a v, Insertion S s G w t t' r a v := by
  obtain ⟨a, v, valid, only, _, ready⟩ := h.ready.advance h.isValid h.isCalm hn
  exact ⟨a, v, hn, h, venue h.pilot ready, valid, only⟩

namespace Insertion

variable {a : Album} {v : S.Update a}
variable (h : Insertion S s G w t t' r a v)
include h

local notation "U" => S.extend a v
local notation "R" => graft S r a v

theorem live : t' ≠ .solo := by cases h.next <;> decide

theorem incoming : Incoming t' t'.arrival := by cases h.next <;> exact rfl

theorem old_team (i) : S.team i ≠ t'.arrival := by
  intro e
  have ha := h.before.appears i
  rw [e] at ha
  cases h.next <;> simp [Appears, Step.arrival] at ha

theorem old_not_tanner (i) : S.team i ≠ .tanner := by
  intro e
  have ha := h.before.appears i
  rw [e] at ha
  cases h.next <;> simp [Appears] at ha

theorem old (i) :
    some t'.arrival ≠ some ((U).team (Sum.inl i)) :=
  fun e => h.old_team _ (Option.some.inj e.symm)

theorem new (i) :
    some t'.arrival = some ((U).team (Sum.inr i)) :=
  congrArg some (h.only _).symm

theorem graft_ann :
    Annihilates (U).toBook (R).vel := by
  have left (l : Word S.Wave) (hl : l.dot r.vel = 0) :
      (l.push Sum.inl).dot (R).vel = 0 :=
    (l.push_dot _ _).trans hl
  have right (l : Word a.Wave) :
      (l.push Sum.inr).dot (R).vel = 0 :=
    (l.push_dot _ _).trans l.dot_zero
  obtain ⟨lock, probe⟩ := ann_iff.mp h.before.ann
  rw [ann_iff]
  constructor
  · rintro (i|i)
    · exact left _ (lock i)
    · exact right (a.lock i)
  · rintro (i|i)
    · exact left _ (probe i)
    · exact right (a.probe i)

theorem admissible :
    (U).toAlbum.Admissible s (some t'.arrival) (R).toGame where
  lifts_amp := lifts_sum_elim h.before.lifts_amp (.const _)
  lifts_vel := lifts_sum_elim h.before.lifts_vel (.const _)
  ann := h.graft_ann
  fixed := by
    rintro (i|i)
    · exact h.before.fixed i
    · exact fun _ => rfl
  price_vel := by
    rintro (i|i)
    · exact h.before.price_vel i
    · exact .zero
  fraction_sq := by
    rintro (i|i) active
    · exact h.before.fraction_sq i (by simp)
    · exact (active (h.new i)).elim
  fraction := by
    rintro (i|i) active
    · exact h.before.fraction i (by simp)
    · exact (active (h.new i)).elim
  zero_amp := by
    rintro (i|i) pending
    · exact (h.old i pending).elim
    · rfl
  zero_vel := by
    rintro (i|i) pending
    · exact (h.old i pending).elim
    · rfl

theorem board :
    Boarding (U) s G w t' (some t'.arrival) (R) :=
  h.after.board
    ⟨h.admissible, h.before.wide, h.before.thin, h.before.badge,
      h.before.price_badge, h.before.script, h.before.high, h.before.price_script⟩

omit h [Casting] [Request] [Design] [Forecast] in
def port (S : Seats) (a : Album) (v : S.Update a) :
    InBook S.toBook (S.extend a v).toBook :=
  .inl ..

local notation "E" => port S a v

omit h [Casting] [Request] [Design] [Forecast] in
theorem respects : (E).Respects := .inl ..

variable [BookTheory]

theorem whole : (E).Whole :=
  fun i => BookTheory.full_inl h.valid.toStructural (fun j e =>
    h.old_team i (e.symm.trans (h.only j)))

theorem restriction : Book.Restriction s (E) :=
  respects.restrict h.whole h.before.valid.toValid h.after.valid.toValid h.before.isValid

theorem mask {m} (hm : m.card ≤ s.shelves) (d) :
    (U).neutralMask d (m.push (E).wave) = S.neutralMask d m := by
  classical
  exact if_congr (and_congr_right' (h.restriction.pure (hm.trans (store s)))) rfl rfl

omit [BookTheory] in
theorem micro (i) : (U).micro s ((E).wave i) = S.micro s i :=
  (h.after.stock.micro_zero ((E).wave i) (h.old_not_tanner i)).trans
    (h.before.stock.micro_zero i (h.old_not_tanner i)).symm

variable [ResetKit]

theorem like (m) :
    Cold.Like (S.scene s G) (r.row s G) m (E)
      ((U).scene s G) ((R).row s G) where
  respects := respects
  whole := h.whole
  pilot := rfl
  rho _ _ := rfl
  delta _ _ := h.micro _
  strike _ _ := rfl
  pace _ _ := rfl
  reset := rfl
  needle := rfl
  thru := rfl

variable [ResetTheory] [ColdTheory]

theorem same (m) {d} (hd : d.size ≤ s.shelves) (i) :
    Cold.Same s (r.tree s G) ((R).tree s G) m (E) d i :=
  (h.before.sound.natural d m i hd).same _ h.after.prism h.board.row (h.like m)

omit [BookTheory] in
theorem back {d m i} {q : Path (U).toBook}
    (hd : d.size ≤ s.shelves) (hq : q.Allowed s)
    (ne : ((R).tree s G).read d m i q ≠ 0) :
    ∃ n : Ink S.Wave, n.push (E).wave = m := by
  refine Book.Seams.unpush m ?_
  rintro ⟨z, j|j⟩ mem
  · exact ⟨j, rfl⟩
  · exact ((h.board.lit_letters hd hq ne).1 _ mem (h.new j)).elim

variable [GenericTheory]

private theorem same_invoice {q : Path S.toBook} {q' : Path (U).toBook} (i)
    (hq : q.Allowed s) (hq' : q'.Allowed s)
    (agree : ∀ d, d.size ≤ s.shelves → ∀ m j,
      ((R).tree s G).read d (m.push (E).wave) j q' = (r.tree s G).read d m j q) :
    (R).invoice s G s.shelves i q' = r.invoice s G s.shelves i q := by
  symm
  refine Finset.sum_congr rfl (fun d hd => ?_)
  replace hd := MI.mem_cap.mp hd
  refine Ink.counts_countZ.reindex Ink.counts_countZ (e := Ink.push (E).wave)
    (h.before.voyage.cellwise le_rfl
      (neutralGate h.before.valid.toStructural).cellwise i hq d hd)
    (LiftsOn.id.ink_push (LiftsOn.id.snd.post respects.lifts_wave)) ?_ ?_ ?_ ?_
  · exact (Multiset.map_injective (E).letter.injective).injOn
  · intro m hm _
    dsimp only
    rw [h.mask hm, agree d hd, h.restriction.cue]

  · intro m hm bad
    apply (bad ?_).elim
    rw [Ink.mem_countZ, Ink.card_push]
    exact hm
  · intro m hm bad
    by_contra ne
    obtain ⟨n, rfl⟩ := h.back hd hq' (right_ne_zero_of_mul ne)
    rw [Ink.mem_countZ, Ink.card_push] at hm
    exact bad ⟨n, hm, rfl⟩

theorem jump : (R).jump s G = r.jump s G :=
  funext fun u => h.same_invoice (q := .jump u) (q' := .jump u) 0 trivial trivial
    (fun _ hd m j => congrFun (h.same m hd j).jump u)

theorem payroll (i) :
    (R).payroll s G (Sum.inl i) = r.payroll s G i :=
  congrArg (fun z : KC => z.re / r.power i) <|
    h.same_invoice (q := .pay (1, i)) (q' := .pay (1, Sum.inl i)) 0 trivial trivial
      (fun _ hd m j => (h.same m hd j).pay (1, i))

end Insertion

end

/-!
# The actual neutral economy and the training conclusion

For ADS “Stationary data and the neutral equations”.
Instantiate the Exchange model with the actual neutral jump and
payroll (on not-yet-active waves use a forecast).

Isolate the necessary estimates for our Treasury, then reduce to
the solver (`Engine`): prove `Trainer.Alliance` assuming these.
-/

section

open ZoomCalc
open scoped FastAdd

open Pod Pod.Duty Soft
open Anchor (Step)
open Trainer (Eligible Report)

variable [Request] [Design] [Forecast]

section
variable [Zoom]

def forecast (S : Seats) (s : Stage) (G : Rest) (i : S.Wave) :=
  S.bias s G i + S.swapRate s G i * S.power (S.bond i)

abbrev payFee (s : Stage) (o : ℤˣ) :=
  sidePower s o - 0.5 * bondFee s

omit [Request] [Design] [Forecast] [Zoom] in
theorem base_iff (g : Team) : BaseTeam g ↔ g.single := by
  cases g <;> decide

variable [ResetKit]

section

variable (S : Seats) (s : Stage) (G : Rest)

/-- Payroll error on active waves, against local velocity
response and exchange with the bond mate. -/
def debt (r : S.Dock) (i : S.Wave) :=
  r.payroll s G i -
    (S.bias s G i + r.vel i + S.swapRate s G i * r.power (S.bond i))

def payroll (p : Option Team) (r : S.Dock) (i : S.Wave) :=
  if p = some (S.team i) then forecast S s G i else r.payroll s G i

theorem current (r : S.Dock) : payroll S s G none r = r.payroll s G :=
  rfl

abbrev Pack (S : Seats) := (S.Lock → K) → Ribbon

/-- Exchange using a given shipment operator. -/
def market (t : Step) (pack : Pack S) : Exchange S.toAlbum where
  jump r := r.jump s G
  pawn := payroll S s G
  mass := S.swapRate s G
  coupon := S.fill
  packet := pack
  carrier := S.carrier s G
  live := t ≠ .solo

variable [Casting]

/-- Estimates needed for the solver, at one venue. -/
structure Charter (w : ℝ) (t : Step) (pack : Pack S) : Prop extends Venue S s G w t where
  lifts {p r} : Boarding S s G w t p r → Lifts (payroll S s G p r)
  data {p r} : Boarding S s G w t p r → JumpData s s.bandN (r.jump s G)
  price_jump {r} : Boarding S s G w t none r → Price (badgePay s) (r.jump s G)
  price_debt {r} : Boarding S s G w t none r →
    ∀ i, Price (payFee s (S.side i)) (debt S s G r i)
  clear {r} : Boarding S s G w t none r →
    Price (tolerance s) (r.jump s G) → Price (tolerance s) (r.payroll s G) →
      ∀ cap, s.m.v 233 ≤ cap → cap ≤ s.shelves → Book.Cleared s (r.invoice s G cap)

  cruise_debt {p x r r'} : Cruise S s G w t p x r r' →
    ∀ i, p ≠ some (S.team i) →
      Price (payFee s (S.side i) + x (S.side i))
        (debt S s G r' i - debt S s G r i)

  cruise_all {p x r r'} : Cruise S s G w t p x r r' →
    Price (4 * s.rCost - slack s / 2 + x (-1)) (steerage s G r' - steerage s G r)
  cruise_upper {p x r r'} : Cruise S s G w t p x r r' →
    ∀ δ, Lifts δ →
    (∀ h, ReserveLock h → turn S.toAlbum r'.toGame h - turn S.toAlbum r.toGame h = δ h) →
    ∀ u, Outside r.width u → Outside r'.width u →
      Price (signal s + slack s / 2 + x (-1))
        ((steerage s G r' - steerage s G r) u - pack δ u)
  ship {p x i k y} :
    Open p x → w < i → i < 10 * w → Boundary i k →
    JumpData s s.bandN y → Price (signal s + bondFee s + x (-1)) y →
    (t = .solo → y = 0) →
    ∃ δ, (market S s G t pack).Shipment s p x k y δ

end

variable [Casting]
variable {S : Seats} {s : Stage} {G : Rest} {w : ℝ} {t : Step}
variable {pack : Pack S} {p : Option Team} {r r' : S.Dock}

omit [ResetKit] [Casting] in
theorem mass_price {a : Book} {m : a.Wave → K} (hb : a.Structural s) (hm : a.Mass s m)
    {i} {v : K}
    (hp : Price (payout s (a.weight (a.bond i)) - s.volume) v) :
    Price (velPay s (a.side i)) (m i * v) := by
  rw [← add_zero (velPay s _)]
  exact mass_power hb hm (by rwa [add_zero])

namespace Venue

variable (h : Venue S s G w t)
omit [ResetKit]
include h

theorem coupons : Coupons s S.toAlbum S.fill where
  lifts := h.stock.lifts_fill
  support j i ne := by
    obtain ⟨a, b, c⟩ := h.stock.support j i ne
    exact ⟨fun e => a ((base_iff _).mp e), (base_iff _).mpr b, c.symm⟩
  price := h.stock.price_fill

theorem solo_bias (i) (hi : BaseTeam (S.team i)) : S.bias s G i = 0 :=
  (h.stock.solo i ((base_iff _).mp hi)).1

theorem forecast_price (i) :
    Price (wageFloor s (S.team i)) (forecast S s G i) := by
  rw [wageFloor]
  split
  next hi =>
    rw [forecast, h.solo_bias i hi, zero_add]
    exact mass_price h.valid.toStructural h.stock.mass (i := i) (h.valid.power_payout _)
  next hi =>
    have hp : Price (sidePower s (S.team i).side - s.ny (s.v 230.47)) (forecast S s G i) :=
      h.stock.tune i (fun e => hi ((base_iff _).mpr e))
    exact hp.mono (by stamp_calc s.weight_pos [])

end Venue

/-! ## Entering payroll -/

namespace Charter

variable (h : Charter S s G w t pack)
include h

theorem solo_pay (hb : Boarding S s G w t none r) (i) (hi : BaseTeam (S.team i)) :
    Price (wageFloor s (S.team i)) (r.payroll s G i) := by
  have hp := h.price_debt hb i
  rw [debt, h.solo_bias i hi, zero_add] at hp
  rw [wageFloor, ite_eq_left hi]

  change Price (velPay s (S.side i)) _
  have hv := (hb.price_vel i).add (mass_price h.valid.toStructural h.stock.mass
    (hb.power_payout h.valid.toPriced (S.bond i)))
  have hsum := (hp.mono (show velPay s (S.side i) ≤ _ by stamp_calc s.weight_pos [])).add hv
  rwa [sub_add_cancel] at hsum

theorem pending_price (i) (hi : p = some (S.team i)) :
    Price (wageFloor s (S.team i)) (payroll S s G p r i) := by
  rw [payroll, ite_eq_left hi]
  exact h.forecast_price i

theorem cruise_pay {x} (c : Cruise S s G w t p x r r') (i) :
    Price (payFee s (S.side i) + x (S.side i))
      (r'.payroll s G i -
        (payroll S s G p r i + (r'.vel i - r.vel i) +
         S.swapRate s G i *
          (r'.power (S.bond i) - (shadow S.toAlbum p r.toGame).power (S.bond i)))) := by
  have ht : S.team (S.bond i) = S.team i :=
    congrArg Weight.team (h.valid.weight_bond i)
  rw [payroll, shadow_power, ht, mul_sub]
  split
  next hi =>
    rw [forecast, c.before.zero_vel i hi, sub_zero]
    have hx : x (S.side i) = 0 := (c.pending _ hi).2
    rw [hx, add_zero]
    convert h.price_debt c.after i using 1
    rw [debt]; abel
  next hi =>
    convert h.cruise_debt c i hi using 1
    rw [debt, debt]; abel

end Charter

variable [ResetTheory] [ColdTheory] [GenericTheory] [BookTheory]

local notation "M" => market S s G t pack

theorem Boarding.out (h : Boarding S s G w t p r) :
    (M).out r = steerage s G r := by
  change r.jump s G + r.badge - r.script = _
  rw [h.jump, add_right_comm, sub_add_cancel, add_sub_cancel_right]

namespace Charter
variable (h : Charter S s G w t pack)
include h

theorem costs {x} (c : (M).Motion s w p x r r') : (M).Costs s p x r r' := by
  have a : Cruise S s G w t p x r r' :=
    ⟨c.toSplit, c.toSteps, h.board c.before, h.board c.after, c.compensates, c.badge, c.script⟩
  refine ⟨h.cruise_pay a, ?_, ?_⟩
  · rw [a.after.out, a.before.out]
    exact h.cruise_all a
  · rw [a.after.out, a.before.out]
    exact h.cruise_upper a

theorem audit : (M).Audit s w where
  stage := h.isValid
  album := h.valid
  narrow := narrow h.pilot
  mass := h.stock.mass
  coupons := h.coupons
  carrier_lifts := h.stock.lifts_carrier
  carrier_zero i hi := by
    change S.carrier s G i = 0
    rw [Book.carrier, hi, ite_eq_right (by decide)]
  carrier_ann := h.stock.ann
  lock_dot ha i _ := (ann_iff.mp ha).1 i

  lifts_pawn hb := h.lifts (h.board hb)
  jump_data hb := h.data (h.board hb)

  silent hb dead off := by
    obtain rfl : t = .solo := of_not_not dead
    exact ⟨(h.data (h.board hb)).pad.lifts, fun u ne =>
      of_not_not fun ho => ne ((h.board hb).silent off u ho)⟩

  costs := h.costs
  ship hx hi hw hb hy hp hdead :=
    h.ship hx hi hw hb hy hp (fun he => hdead (fun live => live he))

omit [GenericTheory] [BookTheory] [ColdTheory] [ResetTheory] in
theorem station (l : (M).Landed s w r) : S.Station s G w t (r.flash s G) r where
  aboard := l.aboard
  flash := rfl
  mesh := l.mesh
  quiet he := l.quiet (fun live => live he)
  jump := l.jump
  pay := l.pay
  cleared := h.clear (h.board l.aboard) l.jump l.pay

end Charter

/-! ## Seed -/

def initial (S : Seats) (w : ℝ) : S.Dock where
  amp := S.amp
  vel := 0
  width := w
  badge := 0
  script := 0

omit [ResetKit] [ResetTheory] [ColdTheory] [GenericTheory] [BookTheory] in
theorem Venue.seed (h : Venue S s G w t) :
    Boarding S s G w t none (initial S w) := by
  have frac (i) : S.fraction (initial S w).toGame i = 1 :=
    div_self (h.valid.amp_pos i).ne'
  exact h.board {
    lifts_amp := h.valid.lifts_amp
    lifts_vel := .const _
    ann := fun m _ => m.word.dot_zero
    fixed := fun _ _ => rfl
    price_vel := fun _ => .zero
    fraction_sq := fun _ _ => by rw [frac, one_pow, sub_self]; exact .zero
    fraction := fun _ _ _ => by rw [frac, sub_self]; exact .zero
    zero_amp := fun _ e => by contradiction
    zero_vel := fun _ _ => rfl
    wide := le_rfl
    thin := (show w < _ by linarith [h.pilot.pos])
    badge := .zero
    price_badge := .zero
    script := .zero
    high := fun _ _ => rfl
    price_script := .zero }

/-! ## Obtaining the neutral alliance -/

-- For readability use the concrete Neutral.

attribute [local instance] neutral

open Trainer (Neutral)

omit [GenericTheory] [BookTheory] [ColdTheory] [ResetTheory] in
theorem Charter.legal (h : Charter S s G w t pack) (l : (M).Landed s w r) :
    Neutral.legal s G w t (r.flash s G) :=
  ⟨S, h.ready, r, h.station l⟩

def Treasury : Prop :=
  ∀ {S s G w t}, Venue S s G w t → ∃ pack, Charter S s G w t pack

namespace Treasury
variable [BrokerTheory] {j : Metric}

omit [GenericTheory] [BookTheory] [ColdTheory] in
theorem report (hp : Eligible s G w) (leg : Neutral.legal s G w t j) :
    Report s G w j := by
  obtain ⟨S, hr, r, st⟩ := leg
  rw [← st.flash]
  exact (boarding hp hr st.aboard).lit.report

variable (money : Treasury)
include money

theorem seed (hp : Eligible s G w) :
    ∃ j, Neutral.legal s G w .solo j ∧
      ∀ y ∈ sleeve (100 * w), Price (Step.solo.insert s.toParams + s.fy 1) (j y) := by
  obtain ⟨S, hr⟩ := BrokerTheory.seed hp.trains.valid (calm hp)
  obtain ⟨pack, h⟩ := money (venue hp hr)
  have hb := h.toVenue.seed
  obtain ⟨r, l, _⟩ := Exchange.seed h.audit hb.toAboard (fun live => live rfl)
    (fun _ => rfl) (fun i => h.solo_pay hb i (h.solo i)) (h.price_jump hb)
  refine ⟨_, h.legal l, fun y hy => ((h.board l.aboard).lit.price_flash y hy).mono ?_⟩
  rw [Step.insert]
  stamp_calc s.weight_pos []

set_option backward.isDefEq.respectTransparency.types false in
theorem advance {t'} (hp : Eligible s G w) (leg : Neutral.legal s G w t j) (hn : t.Next t') :
    ∃ j', Neutral.legal s G w t' j' ∧
      Anchor.Close (sleeve (100 * w)) (t'.insert s.toParams + s.fy 1) j' j := by
  obtain ⟨S, hr, r, st⟩ := leg
  obtain ⟨a, v, c⟩ := insertion (boarding hp hr st.aboard) hn
  obtain ⟨pack, h⟩ := money c.after
  obtain ⟨r', l, change_badge⟩ := Exchange.advance h.audit c.incoming
    c.board.toAboard (fun dead => (dead c.live).elim)
    (by
      rintro (i|i) hi
      · change Price _ (payroll ..)
        rw [payroll, ite_eq_right (c.old i), c.payroll]
        exact st.pay i
      · exact (hi (c.only i)).elim)
    (fun i hi => by
      rw [← hi]
      exact h.pending_price i rfl)
    (by change Price _ ((graft S r a v).jump s G); rw [c.jump]; exact st.jump)
  rw [← st.flash]
  exact ⟨_, h.legal l, fun y hy =>
    ((h.board l.aboard).lit.flash c.board.lit change_badge le_rfl y hy).mono
      (by stamp_calc s.weight_pos [])⟩

theorem move {H w' δ} (hp : Eligible s G w) (leg : Neutral.legal s G w t j)
    (hp' : Eligible s H w') (hw : 10000 * w ≤ w')
    (hl : t.floor s.toParams - s.fy 1 ≤ δ) (hb : δ ≤ s.fy (s.v 231.98))
    (hc : G.Close H δ) :
    ∃ j', Neutral.legal s H w' t j' ∧
      Anchor.Close (sleeve (100 * w')) (δ + s.fy (1.1 * s.cost)) j' j := by
  obtain ⟨S, hr, r, st⟩ := leg
  have c := ferry (venue hp hr) st hp' hw hl hb hc
  obtain ⟨pack, h⟩ := money c.after.toVenue
  obtain ⟨r', l, change_badge⟩ := Exchange.move h.audit hl h.appears
    c.after.toAboard (fun dead => c.quiet (of_not_not dead))
    c.pay (h.solo_pay c.after) c.jump c.upper
  rw [← st.flash]
  refine ⟨_, h.legal l, fun y hy => ?_⟩
  rw [← sub_sub_sub_cancel_right _ _ ((carried r w').flash s H y)]
  exact (((h.board l.aboard).lit.flash c.after.lit change_badge le_rfl y hy).mono
    (by stamp_calc s.weight_pos [])).sub ((c.flash y hy).mono (by stamp_calc s.weight_pos []))

end Treasury
end

attribute [local instance] neutral

theorem alliance [Casting] [ResetKit] [ResetTheory] [ColdTheory]
    [GenericTheory] [BookTheory] [BrokerTheory]
    (money : ∀ [Zoom], Treasury) :
    @Trainer.Alliance _ _ _ neutral where
  report := Treasury.report
  seed := money.seed
  advance := money.advance
  move := money.move

end

/-!
# Pricing and reading the lock events

ADS stationary data. Here we connect event-selected tally readings
to primitive readings on lock directions. Each contribution is
indeed the amplitude product times the primitive reading.

* generic reindexing, using the event support,
* primitive price and scaling formulas,
* lock packets as in the decoder.
-/

section

open ZoomCalc
open scoped FastAdd

open Pod Pod.Duty
open scoped ZoomCalc.Tablet ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]
variable {b : Book} {s : Stage}

/-! ## Reindexing lock events -/

abbrev atLock (f : D → Ink b.Wave → KC) (z : b.Lock) (u : ℤˣ) :=
  f (waves b (b.dir z u)) (b.dir z u)

section

variable [BookTheory]

theorem dir_cap (hb : b.Structural s) (z : b.Lock) (u) :
    (b.dir z u).card ≤ s.m.v 233 := by
  rw [dir_card]
  apply (hb.decoding.lock_len z).2.trans
  apply Nat.cast_le (α := ℝ) |>.mp
  stamp_price

omit [BookTheory] in
theorem cap_shelves (s : Stage) : s.m.v 233 ≤ s.shelves := by
  apply Nat.cast_le (α := ℝ) |>.mp
  stamp_price

theorem dir_shelves (hb : b.Structural s) (z : b.Lock) (u) :
    (b.dir z u).card ≤ s.shelves :=
  (dir_cap hb z u).trans (cap_shelves s)

variable [GenericTheory]

/-- Write the sum of readings supported on events as the sum
over locks, both orientations. -/
theorem settle_events
    (hb : b.Structural s) {k} (hk : s.m.v 233 ≤ k)
    {f : D → Ink b.Wave → KC} (lf : Cellwise b k f)
    (support : ∀ d m, f d m ≠ 0 → Event b d m) :
    settle b k f = ∫ᶻ z, atLock f z 1 + atLock f z (-1) ∂tabZ b.Lock := by
  let : Tabular ℤˣ := Tabular.finite
  let m : b.Lock × ℤˣ → Ink b.Wave := Function.uncurry b.dir
  let d x : D := waves b (m x)
  have lm : Lifts m := hb.decoding.lifts_dir
  have ld : Lifts d := lm.post (lifts_waves hb.lifts_weight)
  have len x : (m x).card ≤ k := (dir_cap hb _ _).trans hk
  have cap x : (d x).size ≤ k := (waves_size _ _).le.trans (len x)
  have inj : Function.Injective m := fun _ _ e =>
    Prod.ext (hb.decoding.dir_inj e).1 (hb.decoding.dir_inj e).2
  rw [settle_rows counts_tabZ lf ld (fun x _ => cap x) lm (fun x _ => len x)
    (fun _ _ _ _ he => inj (congrArg Prod.snd he)) (fun i _ j _ ne =>
      let ⟨h, z, u, e⟩ := support i j ne
      ⟨(z, u), Set.mem_univ _, (congrArg (waves b) e).trans h.symm, e⟩)]
  have l : Lifts (fun x => f (d x) (m x)) :=
    cellwise_eval ld (fun x _ => cap x)
      (fun t ht => (lf t ht).comp lm (fun x _ => len x))
  rw [tabInt_prod l]
  refine tabInt_congr fun z => ?_
  rw [tabInt_finset {1, -1}]
  · rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    rfl
  · intro u hu
    rcases Int.units_eq_one_or u with rfl|rfl <;> simp at hu

end

omit [Request] [Design] [Forecast] in
theorem ticket_support {R d m} (hne : ticketGate b R d m ≠ 0) :
    Event b d m :=
  of_not_not (fun he => hne (ticket_not_event R he))

open Classical in
theorem at_ticket [BookTheory] (hb : b.Structural s) (R) (z : b.Lock) (u : ℤˣ) :
    ticketGate b R (waves b (b.dir z u)) (b.dir z u) =
      if R → b.lockTeam z = .reserve then 1 else 0 :=
  if_congr
    ⟨fun ⟨_, _, _, he, h⟩ => (hb.decoding.dir_inj he).1 ▸ h,
      fun h => ⟨rfl, z, u, rfl, h⟩⟩ rfl rfl

/-! ## Prices in the sandbox -/

/-- Pure primitive reading of one lock direction. -/
abbrev primitive (π : Prism s b) (z : b.Lock) (u : ℤˣ) : Path b → KC :=
  (π.brew (sandbox b)).read (waves b (b.dir z u)) (b.dir z u) 0

/-- Per-wave price without amplitude factors. -/
theorem sandbox_price [ColdTheory] {π : Prism s b} (h : π.Valid)
    (m : Ink b.Wave) (hm : m.card ≤ s.shelves)
    {p : Path b} (hp : p.Allowed s) :
    Price (-(m.card * rent s)) ((π.brew (sandbox b)).read (waves b m) m 0 p) := by
  let W : Wage b := ⟨0, 0, 0, 0, 0⟩
  have pay : W.Pays (sandbox b) := {
    strike i j := by
      simp only [W, Pi.zero_apply, add_zero, sandbox]
      split
      · exact .one
      · exact .zero
    pace i j := by simp [sandbox]
    reset _ _ := .zero
    thru := .zero
    needle := .zero }
  have bill (n) : W.sum s (waves (σ := Empty) b n) n = 0 := by
    induction n using Multiset.induction with
    | empty => rw [waves_zero, W.sum_zero]
    | cons i m ih =>
      rw [← Multiset.singleton_add, waves_add, waves_singleton, W.sum_add, ih, add_zero]
      exact W.sum_strike ..
  have fee := (h.standard.paid (waves b m) m (by rwa [waves_size]) .all W pay).read 0 p hp
  rwa [bill, chargeFee, waves_size, sub_self, zero_mul, add_zero, zero_sub] at fee

section
variable [BookTheory] [ColdTheory] {π : Prism s b} (h : π.Valid)
include h

theorem primitive_price (z u) {p : Path b} (hp : p.Allowed s) :
    Price (-s.fy 1) (primitive π z u p) := by
  have hb := h.book.toStructural
  refine (sandbox_price h _ (dir_shelves hb z u) hp).mono (neg_le_neg ?_)
  exact le_trans (mul_le_mul_of_nonneg_left (by stamp_price s.weight_pos) (Nat.cast_nonneg _))
    (dir_charge hb z u)

omit [BookTheory] in
theorem primitive_routes : Routes s (π.brew (sandbox b)) :=
  routes h (sandbox_valid h.stage h.book (.const _) (working_width _))

theorem lifts_primitive (u) {p : Path b} (hp : p.Allowed s) :
    Lifts (fun z => primitive π z u p) := by
  have hb := h.book.toStructural
  let m (z) := b.dir z u
  let d (z) : D := waves b (m z)
  have lm : Lifts m := (LiftsOn.id.pair (.const _)).post hb.decoding.lifts_dir
  have ld : Lifts d := lm.post (lifts_waves hb.lifts_weight)
  have cap (z) : (d z).size ≤ s.shelves :=
    (waves_size _ _).le.trans (dir_shelves hb z u)
  exact cellwise_eval ld (fun z _ => cap z)
    (fun t ht => (lm.pair (.const 0)).post ((primitive_routes h).lifts ht hp))

end

/-! ## Scaling for actual amplitudes -/

theorem event_scale [ResetKit] [BookTheory] [ColdTheory]
    {π : Prism s b} (h : π.Valid) {r : b.Dock} {G w} (hr : (r.row s G).Valid s w) (z u) :
    Proportional s (π.brew (sandbox b)) (π.brew (r.row s G))
      (waves b (b.dir z u)) (b.dir z u) 0 (principal b r.amp z : KC) := by
  have hb := h.book.toStructural
  have hs : (((b.dir z u).map fun i => (r.row s G).strike i 0).prod) =
      (principal b r.amp z : KC) := by
    simp only [row_strike]
    rw [support_prod hb (fun i => (r.amp i : KC)), principal, KC.ofK_prod]
  rw [← hs]
  exact h.pure_strikes hr (row_dc r).strike (dir_shelves hb z u) 0

theorem cue_dir [BookTheory] (hb : b.Structural s) (z u) : b.cue (b.dir z u) = 0 :=
  hb.decoding.cue_pure (hb.decoding.pure_dir z u)

/-! ## Primitive shipments in the neutral solve -/

open Soft

/-- One primitive contribution, on the nominal setting and
weighted by the lock amount. -/
def cargo (S : Seats) (s : Stage) (G : Rest) (a : S.Lock → K)
    (z : S.Lock) (u : ℤˣ) (i : Soft.Mark) : KC :=
  if ReserveLock z then a z • principal S.toBook S.amp z •
    primitive (S.scene s G) z u (.jump i)
  else 0

/-- Shipment computed via primitive returns. -/
def parcel (S : Seats) (s : Stage) (G : Rest) : Pack S :=
  fun a i => ∫ᶻ z, cargo S s G a z 1 i + cargo S s G a z (-1) i ∂tabZ S.Lock

variable {S : Seats} {G : Rest} {a : S.Lock → K}

theorem parcel_plus (a a' : S.Lock → K) :
    parcel S s G (a + a') = parcel S s G a + parcel S s G a' := by
  funext i
  rw [Pi.add_apply, parcel, parcel, parcel, ← integralZ_add]
  refine integralZ_congr (fun z _ => ?_)
  simp only [cargo, Pi.add_apply, add_smul]
  split
  · exact add_add_add_comm ..
  · simp only [add_zero]

theorem parcel_zero : parcel S s G 0 = 0 :=
  (left_eq_add ..).mp (by rw [← parcel_plus, zero_add])

theorem parcel_delta {a' δ : S.Lock → K}
    (hq : ∀ z, ReserveLock z → a' z - a z = δ z) :
    parcel S s G a' - parcel S s G a = parcel S s G δ := by
  rw [sub_eq_iff_eq_add, ← parcel_plus]
  funext i
  refine integralZ_congr (fun z _ => ?_)
  simp only [cargo, Pi.add_apply]
  split
  next hz => rw [← hq z hz, sub_add_cancel]
  next => rfl

variable [BookTheory] [ColdTheory] [GenericTheory] [Casting]
variable {w : ℝ} {t : Anchor.Step} {p : Option Team}

theorem Venue.parcel_price (h : Venue S s G w t)
    (la : Lifts a) {q} (price : ∀ z, ReserveLock z → Price q (a z)) :
    Price (signal s - freight s + q) (parcel S s G a) := by
  intro i
  have hb := h.valid.toStructural
  have lp := lifts_principal hb h.valid.lifts_amp
  have lc (u) : Lifts (fun z => cargo S s G a z u i) :=
    (hb.lifts_lockTeam.eq (.const _)).if_then_else
      (la.smul (lp.smul (lifts_primitive h.prism u (p := .jump i) trivial))) (.const _)
  refine (price_tabInt (q := q + (signal s - s.fy 1 + -s.fy 1))
    hb.lock_card ((lc 1).add (lc (-1))) ?_).mono (by stamp_calc s.weight_pos [])
  intro z
  unfold cargo
  split
  next =>
    have pc (u) := (price z ‹_›).smul
      (((price_principal h.valid z).mono
        (sub_le_sub (deposit_minimum s _) le_rfl)).smul
        (primitive_price h.prism z u (p := .jump i) trivial))
    exact (pc 1).add (pc (-1))
  next => rw [zero_add]; exact .zero

variable [ResetKit] [ResetTheory] {r r' : S.Dock}

set_option backward.isDefEq.respectTransparency.types false in
/-- The event-selected tally agrees with the shipment for
weights given by actual turns. -/
theorem Boarding.columns (h : Boarding S s G w t p r) :
    ((r.tree s G).tally s.shelves (ticketGate S.toBook True)).jump 0 =
      parcel S s G (turn S.toAlbum r.toGame) := by
  funext i
  have hb := h.valid.toStructural
  have cells := h.voyage.cellwise le_rfl (eventGate hb True).cellwise 0
    (p := .jump i) trivial
  refine (settle_events hb (cap_shelves s) cells
    (fun _ _ ne => ticket_support (left_ne_zero_of_mul ne))).trans ?_
  refine integralZ_congr (fun z _ => ?_)
  have eq (u) :
      atLock (fun d m => ticketGate S.toBook True d m *
        ((S.scene s G).brew (r.row s G)).read d m (0 - S.cue m) (.jump i)) z u =
        cargo S s G (turn S.toAlbum r.toGame) z u i := by
    simp only [atLock, at_ticket hb, true_implies, cue_dir hb, sub_zero, cargo, ReserveLock]
    split
    · rw [one_mul, (event_scale h.prism h.row z u).read (.jump i) trivial,
        ← mul_smul, principal_turn h.valid.toPriced, KC.smul_def]
    · exact zero_mul _
  exact congrArg₂ (· + ·) (eq 1) (eq (-1))

theorem Cruise.upper {x} (h : Cruise S s G w t p x r r')
    {δ} (eq : ∀ z, ReserveLock z →
      turn S.toAlbum r'.toGame z - turn S.toAlbum r.toGame z = δ z)
    (i : Soft.Mark) (hi : Outside r.width i) (hi' : Outside r'.width i) :
    Price (signal s + slack s / 2 + x (-1))
      ((steerage s G r' - steerage s G r) i - parcel S s G δ i) := by
  rw [← parcel_delta eq, ← h.after.columns, ← h.before.columns]
  have hp := h.voyage.beyond le_rfl h.spread 0
    (Loft.sub (h.after.loft hi') (h.before.loft hi))
  rw [tally_difference, tally_difference] at hp
  exact hp

end

/-!
# Seats in the mint

Here we enter the mint range (at fixed positions) from DC fares,
and record common symmetry and regularity lemmas.
-/

open ZoomCalc Soft Pod Pod.Duty
open scoped FastAdd ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {w : ℝ}

theorem speed_le (s : Stage) (o) : Mint.speed s o ≤ velPay s o := by
  rw [Mint.speed, Params.pole, ite_eq_right (by decide)]
  stamp_calc s.weight_pos []

theorem purse_le (s : Stage) (w : Weight) :
    Mint.purse s w.side ≤ payout s w - s.volume := by
  stamp_calc s.weight_pos [payout_ge s w]

theorem Fares.range {a : Row b} (h : Fares s 0 a)
    (hr : a.Valid s w) (hc : CoreFare s 0 a) (o) :
    Mint.Range s o a where
  valid := ⟨_, hr⟩
  dc := h.dc
  thru := h.thru
  power i he := by
    rw [← he]
    refine ((h.strike (1, i)).mul (h.strike (-1, i))).mono
      ((purse_le s (b.weight i)).trans ?_)
    simp only [Pi.zero_apply]
    stamp_calc s.weight_pos []
  pace i he := by
    rw [← he]
    exact ((h.pace i).mono ((speed_le _ _).trans (by simp)))
  core y _ hy := (hc y hy).mono (by rw [add_zero]; exact le_rfl)
  global _ := (h.reset o).mono (by rw [Pi.zero_apply, add_zero]; exact le_rfl)
  needle := (h.needle o).mono (by rw [Pi.zero_apply, add_zero])

variable {G : Rest}

theorem row_power [ResetKit] (r : b.Dock) (i) :
    (r.row s G).power i = (r.power i : KC) := by
  rw [Row.power, row_strike, row_strike, Book.Game.power, sq, KC.ofK_mul]

section

variable [ColdTheory] [BookTheory] [GenericTheory] {k : ℕ}
variable {π : Prism s b} {a : Row b}
variable (h : π.Valid) (hr : a.Valid s w) (hk : k ≤ s.shelves)
include h hr hk

theorem voice_smooth :
    Bill.Smooth s ((π.brew a).tally k b.neutralMask) :=
  (h.ticket hr hk).smooth ((neutralGate h.book.toStructural).cells hk)

theorem portion_smooth (o) :
    Bill.Smooth s ((π.brew a).tally k (b.foil o)) :=
  (h.ticket hr hk).smooth ((foilGate h.book.toStructural o).cells hk)

theorem voice_real (hl : a.Real) :
    Bill.Real s ((π.brew a).tally k b.neutralMask) := by
  have hb := h.book.toStructural
  refine (h.ticket hr hk).real ((neutralGate hb).cells hk)
    id (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro d _ m hm
    rw [neutral_flip hb _ (hm.trans hk), id_eq, Book.neutralMask]
    split
    · rw [map_one]
    · rw [map_zero]
  · intro d hd m i
    have e := ((h.sound hr).natural d m i (hd.trans hk)).conjugate
    rwa [show a.conjugate = a from hl] at e

theorem voice_rev (hl : a.rev = a) :
    Bill.Reversible s ((π.brew a).tally k b.neutralMask) := by
  have hb := h.book.toStructural
  refine (h.ticket hr hk).reversible ((neutralGate hb).cells hk)
    (fun d _ m hm => neutral_flip hb d (hm.trans hk)) ?_
  intro d hd m i
  have e := ((h.sound hr).natural d m i (hd.trans hk)).reverse
  rwa [hl] at e

end

variable [Casting] {S : Seats} {t : Anchor.Step}

theorem Venue.benefit [Det.Temper] [MintTheory] (h : Venue S s G w t) :
    S.Benefits s G t :=
  h.ready.benefit h.isValid h.isCalm

variable [ResetKit] [ResetTheory] [ColdTheory]
variable {p : Option Team} {r : S.Dock}

theorem Boarding.range (h : Boarding S s G w t p r) (o) :
    Mint.Range s o (r.row s G) :=
  h.fares.range h.row h.core_fare o

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Cabin
