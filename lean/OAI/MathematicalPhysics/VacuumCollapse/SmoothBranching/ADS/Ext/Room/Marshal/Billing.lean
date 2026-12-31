module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.MarshalCoupon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Receipt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.RSiloInvoiceTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Wealth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Underwriting
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Comparing calls by ledger edits

All synthetic calls can be billed. We can use a joint world
for comparison despite a change of governing year; we can
even bill a single call at different rates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Ultra ZoomCalc Radial Crown Counter

open Invoice hiding Theory Difference
open Raw
open Score (World Q)

/-! ## Complexification of the bare pieces -/

section
variable [Zoom]

public theorem slice_width {g : Sheet} {w} (h : UniformZ w g) (v) :
    UniformZ w (slice g v) :=
  h.comp ((UniformZ.const v).pair .id) (fun _ _ hy => by
    rw [disc_prod]
    exact ⟨mem_disc_self, hy⟩)

-- As in `Q_castBed` in Peel.Shine.

public theorem quad_eq (g : MetricSlice K) (z : K4 × K4) (h : (g z.1).det < 0) :
    Q (Crew.complexify g) z = (quadForm (g z.1) z.2 : KC) := by
  unfold Q Crew.complexify KC.ofK
  have hmap := congrArg (algebraMap K KC).mapMatrix
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.ne))
  rw [map_mul, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at hmap
  rw [Matrix.inv_eq_right_inv hmap]
  simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum, map_sum, map_mul,
    Score.form, Matrix.map_apply, KC.ofK, ← mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    congrArg (· * _) (mul_comm _ _)

end

variable [Request] [Design] [Forecast] [Zoom]
variable {d d' : Docket} {g g' : Sheet} {i i' : Ink} {v v' : K}

namespace Docket.Trusted

theorem back (h : d.Trusted g) (v x) :
    Logic.Background 0 (Crew.complexify (slice g v) x) where
  symmetric := (h.symm _).map _
  price := by rw [neg_zero]; exact fun _ _ => (h.bound _ _ _).ofK
  negative := by unfold Crew.complexify; rw [Roster.det_re]; exact h.det_neg _
  lower := by unfold Crew.complexify; rw [Roster.det_re]; exact (h.det_price _).low

theorem vacuum_cast [Crew.Theory] (h : d.Trusted g) (v) :
    Raw.E d.lam (Crew.complexify (slice g v)) =
      Crew.complexify (ein d.lam (slice g v)) :=
  (Crew.complexify_ein _ (slice_width h.width v) (fun _ => h.det_neg _)).symm

variable [Pen.Press] [Pen.Chief]

public theorem re_load [Crew.Theory] (h : d.Trusted g) (i v x a b) :
    (((d.film i g v).1 - Raw.E d.lam (Crew.complexify (slice g v))) x a b).re =
      (d.ticket i v g).load x a b := by
  rw [Pi.sub_apply, Matrix.sub_apply, h.vacuum_cast, KC.sub_re,
    Crew.complexify, Matrix.map_apply, KC.ofK_re]
  rfl

public theorem re_wave (h : d.Trusted g) (i v z) :
    (((d.film i g v).2 - Q (Crew.complexify (slice g v))) z).re =
      (d.ticket i v g).wave z := by
  rw [Pi.sub_apply, KC.sub_re, quad_eq _ _ (h.det_neg _), KC.ofK_re]
  rfl

end Docket.Trusted

/-! ## Billing rates -/

def cube (L : K) (z : Year) : World :=
  ⟨L, phase, z.x * c 191, z.reserve, z.cap, z.spin⟩

variable {L : K} {z : Year} {U : Set K4} {q : ℝ}

structure Rates (W : World) (y : Year) : Prop where
  width : y.B0 ≤ W.w
  tax : 10000 * W.w ≤ y.crewTax
  win : y.crewWin ≤ W.gain
  cut : y.crewCut ≤ W.e
  margin : y.crewCut + 10^6 * W.w ≤ W.e

theorem rates (L : K) {y : Year} (long : Mileage.Long ⟨y,z⟩) :
    Rates (cube L z) y := by
  have f : z.x = y.f := long.2
  have fund (a) : y.f * (y.menu.v a : ℝ) ≤ z.x * (z.menu.v a : ℝ) := by
    rw [← f]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast long.1.le a) z.pos.le
  constructor <;> dsimp only [cube]
  · rw [f]; eprice [y.pos]
  · rw [f]; eprice [y.pos]
  · exact (fund _).trans (by eprice [z.pos])
  · exact (fund _).trans (by eprice [z.pos])
  · exact (add_le_add_left (fund _) _).trans (by eprice [z.pos])

omit [Request] [Design] [Forecast] in
theorem expand {a b} (h : Avg.Wide a U) (e : a ≤ b) : Avg.Wide b U :=
  fun x hx _ hy => h x hx (disc_anti e hy)

theorem out_wide (L : K) (h : Avg.Wide z.B0 U) : (cube L z).Wide U :=
  expand h (by dsimp only [cube]; eprice [z.pos])

/-! ## Issuing the invoice -/

namespace Docket

abbrev run (d : Docket) (i : Ink) (v : K) (s : Stand) : Ledger :=
  Ledger.cells (d.cells s) fun a _ => .pen (d.panel i v s a)

def ledger (d : Docket) (i : Ink) (v : K) : Ledger :=
  d.run i v .ahead ++ d.run i v .now

theorem forall_ledger {P : Entry → Prop} :
    (∀ e ∈ d.ledger i v, P e) ↔
      ∀ s, ∀ a ∈ d.cells s, P (.pen (d.panel i v s a)) := by
  simp only [ledger, List.mem_append, or_imp, forall_and, run, Ledger.forall_cells]
  exact ⟨fun h s => by cases s; exact h.1; exact h.2, fun h => ⟨h _, h _⟩⟩

theorem run_nil {s} (h : d.cells s = ∅) :
    d.run i v s = [] := by
  unfold run
  rw [h]
  exact sortedMap.empty

def absent (d : Docket) : Visit d.plan := fun h => (d.cells.no_guest h).elim

theorem ledger_eq {W} (h : d.Valid) (b : d.Bills z) :
    d.absent.screenLedger (d.relay z W) (d.screenplay i g) (here v) =
      d.ledger i v := by
  unfold Visit.screenLedger Ledger.card Ledger.collection Ledger.visit ledger
  rw [dite_eq_right d.cells.no_guest, List.append_nil]
  refine congrArg₂ (· ++ ·) (Ledger.cells_congr rfl ?_) (Ledger.cells_congr rfl ?_)
  all_goals
    intro a ha _
    refine congrArg Entry.pen (Panel.ext ?_ rfl rfl rfl)
    exact b.year h ⟨a, ha⟩

variable [Pen.Press] [Pen.Chief]

/-- Answer issued at the chosen rates. -/
structure Issue (d : Docket) (i : Ink) (g : Sheet) (v L : K) (z : Year) : Prop where
  lam : d.lam = L
  trust : d.Trusted g
  ans : Answer (d.ledger i v) (cube L z) (Crew.complexify (slice g v))
    (d.film i g v).1 (d.film i g v).2

section
variable [Crown.Theory] [ReceiptTheory]

public theorem Ready.prepare (h : d.Ready) (v : K) {s a} (ha : a ∈ d.cells s) :
    (d.snap v s a).Ready ((d.year s).key a) := by
  obtain ⟨u, c⟩ := h.check h.toValid.bills
  exact c.license.approved.ready (Cells.leaf ha) (here v)

theorem Ready.issue [Invoice.Theory] [RawTheory] (h : d.Ready) (b : d.Bills z)
    (hi : d.Usable i) (hg : d.Trusted g) (v) (e : d.lam = L) :
    d.Issue i g v L z := by
  subst L
  obtain ⟨u, c⟩ := h.check b
  obtain ⟨G, k⟩ := c.booking.build c.license (Agency.allows_zero _)
  have vis : d.absent.Fits u (here v) := .absent d.cells.no_guest
  have ans := vis.answer d.cells.no_tone k (c.buy hi hg)
    (.ordinary (hg.wellPaid h.toValid b hi u _)) .badge
  rw [ledger_eq h.toValid b, (d.screenplay i g).screen d.cells.no_tone
    .badge u (here v)] at ans
  refine ⟨rfl, hg, ?_⟩
  rw [film_reply h.toValid b u]
  exact ans

end

namespace Issue
variable (s : d.Issue i g v L z)
include s

theorem valid {r a} (ha : a ∈ d.cells r) :
    (d.panel i v r a).Valid (cube L z) :=
  forall_ledger.mp s.ans.valid r a ha

/-! ## Using an alignment -/

variable [Crew.Theory] [Guarantee] [RawTheory]

theorem absolute [RawTune] (wide : (cube L z).Wide U) (cut : q ≤ (cube L z).e)
    (skip : ∀ r, ∀ a ∈ d.cells r,
      Entry.Skip ((cube L z).loc U q) U (.pen (d.panel i v r a))) :
    Light U q (d.ticket i v g) := by
  obtain ⟨e, t⟩ := (s.ans.loc wide cut).absolute wide
    ((cube L z).loc_views ..) (forall_ledger.mpr skip)
  constructor
  · intro x hx i' j
    rw [← s.trust.re_load, s.lam]
    exact (e x hx i' j).re
  · intro x hx
    rw [← s.trust.re_wave]
    exact (t x hx).re

theorem compare (t : d'.Issue i' g' v' L z)
    (rate : Rates (cube L z) d.y)
    (wide : (cube L z).Wide U) (cut : q ≤ d.y.crewCut)
    (align : Align ((cube L z).loc U q) U (d.ledger i v) (d'.ledger i' v')) :
    Compare U q d.y.crewWin d.y.crewTax (d.ticket i v g) (d'.ticket i' v' g') := by
  intro p hp
  have cmp : PriceOn U p
      (Crew.complexify (slice g v) - Crew.complexify (slice g' v')) := by
    rw [← Crew.complexify_sub, Crew.priceOn_complexify]; exact hp
  have k := s.ans.compare_loc t.ans wide (cut.trans rate.cut) align cmp
  apply Difference.weaken _ le_rfl rate.win rate.tax le_rfl
  constructor
  · intro x hx i' j
    rw [Pi.sub_apply, Matrix.sub_apply, ← s.trust.re_load, ← t.trust.re_load, s.lam, t.lam, ← KC.sub_re]
    exact (k.vac x hx i' j).re
  · intro x hx
    rw [Pi.sub_apply, ← s.trust.re_wave, ← t.trust.re_wave, ← KC.sub_re]
    exact (k.opt x hx).re
  · intro x hx a b
    change Price _ (((d.film i g v).1 x a b).re - ((d'.film i' g' v').1 x a b).re)
    rw [← KC.sub_re]
    exact (k.density x hx a b).re
  · intro x hx
    change Price _ (((d.film i g v).2 x).re - ((d'.film i' g' v').2 x).re)
    rw [← KC.sub_re]
    apply Price.re
    have ho := k.opt x hx
    rw [sub_sub_sub_comm, Pi.sub_apply] at ho
    have hr := Score.Q_price_sub (z := x) (le_refl 0)
      (s.trust.back v _) (t.trust.back v' _)
      (by rw [neg_zero]; exact (show ExactPrice 0 _ from hx.1).price)
      (cmp _ hx.2)
    rw [mul_zero, sub_zero] at hr
    simpa only [Pi.sub_apply, sub_add_cancel] using! (ho.mono (min_le_min le_rfl
      (le_add_of_nonneg_right s.ans.ok.gain_pos.le))).add (hr.mono (min_le_right ..))

end Issue
end Docket

/-! ## High price tests -/

omit [Zoom] in
theorem fund_mono {m : Mileage} (h : m.OK) :
    m.y.crewFund ≤ m.z.crewFund := by
  have hf : m.y.f ≤ m.z.f := by
    rcases h with e|k
    · rw [e]
    · rw [← k.2]
      exact le_mul_of_one_le_right m.z.pos.le (by exact_mod_cast m.z.menu.one_lt_ratio.le)
  exact mul_le_mul hf (by exact_mod_cast h.next.le _) (Nat.cast_nonneg _) m.z.f_pos.le

theorem Docket.panel_fund (h : d.Valid) (i v r a) :
    d.y.crewFund ≤ 0.99 * (d.panel i v r a).cheap := by
  have hy : d.y.crewFund ≤ (d.year r).crewFund := by
    cases r
    · exact fund_mono h.bills.mileage
    · exact le_rfl
  refine hy.trans (show _ ≤ _ * (d.year r).cheap a.rank from ?_)
  eprice [(d.year r).pos]

section
variable {p : Panel}

theorem Dear.each (h : Dear p q) (l : p.staff.Lane) :
    q ≤ 0.99 * p.cost l ∨ (p.staff.muted l = true ∧ p.ink l = 0) := by
  rcases h with h|h
  · exact .inl (h.trans (mul_le_mul_of_nonneg_left (fare_ge ..) (by norm_num)))
  · exact h l

variable [Pen.Press] [Pen.Chief] [Guarantee]

theorem Dear.expensive (h : Dear p q) (k : p.Good) {t : ℝ} (ht : t ≤ q + 0.001 * p.cheap) :
    p.Expensive t := by
  refine Panel.Hushed.expensiveOn (.global (fun l => ?_)) k
  rcases h.each l with hv | ⟨mute, zero⟩
  · have fee : p.fee ≤ 0.001 * p.cheap :=
      (p.year.width_bounds ..).2.le.trans
        (show _ ≤ _ * p.year.cheap p.cell.rank by eprice [p.year.pos])
    have fare : p.cheap ≤ p.cost l := fare_ge ..
    exact .inl (by linarith only [ht, hv, fee, fare, show 0 < p.fee from p.key.pos _])
  · exact .inr ⟨mute, fun _ _ _ => by rw [zero]; exact Price.zero⟩

theorem Omittable.skip {W : World} (h : Omittable p U W.e)
    (k : p.Good) (wide : Avg.Wide (p.w 0) U) : Entry.Skip W U (.pen p) := by
  rcases h with e|e
  · have hush : p.Hushed U W.e :=
      fun _ _ _ hx hf => (e _ _ _ hf hx).elim
    exact .gated (show p.Gated U from ⟨wide, Expired.stable e⟩) (hush.expensiveOn k)
  · have nn : 0 ≤ 0.001 * p.year.cheap p.cell.rank := by eprice [p.year.pos]
    exact .expensive (e.expensive k (le_add_of_nonneg_right nn))

theorem Pristine.pure {W : World} {y : Year} (h : Pristine p U q)
    (k : p.Good) (wide : Avg.Wide (p.w 0) U)
    (rate : Rates W y) (cut : q ≤ y.crewCut)
    (fund : y.crewFund ≤ 0.99 * p.cheap) :
    (Entry.pen p).Pure W U q := by
  rcases h with h|h
  · exact .inl (show p.Clean U q from ⟨wide, h⟩)
  · have margin : 10^6 * W.w ≤ 0.001 * p.cheap := by
      have v : 10^6 * y.crewTax ≤ y.crewFund := by eprice [y.pos]
      have pos : 0 ≤ y.crewFund := by eprice [y.pos]
      linarith only [v, pos, rate.tax, fund]
    exact .inr ⟨(add_le_add_left cut _).trans rate.margin,
      h.expensive k (add_le_add_right margin _)⟩

end

/-! ## Ledger alignment by edits -/

namespace Docket

theorem slot_wide (h : d.Valid) (wide : Avg.Wide d.top U) (i v r a) :
    Avg.Wide ((d.panel i v r a).w 0) U :=
  expand wide (h.snap_width ..)

public theorem Peers.bills (peers : d.Peers d') (h : d.Valid) (h' : d'.Valid) :
    ∃ z, d.Bills z ∧ d'.Bills z ∧ Mileage.Long ⟨d.y,z⟩ := by
  by_cases a : d.ahead.isSome
  · exact ⟨_, h.bills, ⟨by rw [← peers.year]; exact h.bills.mileage,
      peers.ifBoth a⟩, h.long a⟩
  · obtain ⟨z, b, k⟩ := h'.exists_long
    rw [← peers.year] at k
    exact ⟨z, ⟨.inr k, fun t => (a t).elim⟩, b, k⟩

variable [Pen.Press] [Pen.Chief]

theorem pair {p p' : Panel} (same : Identical p p')
    (wide : Avg.Wide (p.w 0) U) (stable : p.snap.Stable U) :
    Entry.Pair ((cube L z).loc U q) U (.pen p) (.pen p') :=
  have v : p.Visible (cube L z) :=
    fun x hx _ hy => phase_wide x hx (disc_anti (p.key.pos _).le hy)
  .pen (same.toSame.pair same.ink ⟨wide, stable⟩ (v.loc wide q))

variable [Guarantee] {cs : Cells}

theorem Issue.skip (s : d.Issue i g v L z) (h : d.Valid) (wide : Avg.Wide d.top U)
    {r a} (ha : a ∈ d.cells r) (o : Omittable (d.panel i v r a) U q) :
    Entry.Skip ((cube L z).loc U q) U (.pen (d.panel i v r a)) :=
  o.skip (s.valid ha).toGood (slot_wide h wide i v r a)

theorem Edit.align (e : d.Edit d' i i' v v' U q cs)
    (h : d.Valid) (h' : d'.Valid)
    (s : d.Issue i g v L z) (t : d'.Issue i' g' v' L z) :
    Align ((cube L z).loc U q) U (d.ledger i v) (d'.ledger i' v') := by
  have w : Avg.Wide d'.top U := by unfold Roster.top; rw [← e.peers.year]; exact e.wide
  suffices ∀ r, Align ((cube L z).loc U q) U (d.run i v r) (d'.run i' v' r) from
    (this _).append (this _)
  intro r
  have lft a ha no := s.skip h e.wide ha (e.erase r a ha no)
  have rgt a ha no := t.skip h' w ha (e.erase' r a ha no)
  refine Align.cells
    (fun a ha no => lft a ha (fun hb => no (e.right r hb)))
    (fun a ha no => rgt a ha (fun hb => no (e.left r hb))) ?_
  intro a ha ha'
  by_cases b : a ∈ cs r
  · exact .pair (pair (e.identical r a b) (slot_wide h e.wide i v r a) (e.stable r a b))
  · exact .skip (lft a ha b) (rgt a ha' b)

variable [Crew.Theory] [RawTheory] [Invoice.Theory] [ReceiptTheory] [Crown.Theory]

public theorem Ready.adjust (h : d.Ready) (h' : d'.Ready)
    (hi : d.Usable i) (hi' : d'.Usable i')
    (cut : q ≤ d.y.crewCut) (e : d.Edit d' i i' v v' U q cs) :
    d.Bridges d' i i' v v' U q := by
  intro g g' p hg hg' hp
  obtain ⟨z, b, b', long⟩ := e.peers.bills h.toValid h'.toValid
  have s := h.issue b hi hg v rfl
  have t := h'.issue b' hi' hg' v' e.peers.lam.symm
  have r := rates d.lam long
  exact s.compare t r (expand e.wide r.width) cut
    (e.align h.toValid h'.toValid s t) hp

public theorem Ready.constant (h : d.Ready) (hi : d.Usable i)
    (wide : Avg.Wide d.top U) (stable : d.Stable v U) :
    d.Bridges d i i v v U d.y.crewCut := by
  have e : d.Erasure i v U d.y.crewCut d.cells :=
    ⟨le_rfl, stable, fun _ _ ha no => (no ha).elim⟩
  exact h.adjust h hi hi le_rfl (e.edit wide)

/-! ## Advancing

Work on a larger region to erase old cells; then on the
requested region (possibly too thin for old apertures) advance
the calendar by matching the remaining cells at their own width.
-/

public theorem Ready.step (h : d.Ready) (h' : d'.Ready)
    (hi : d.Usable i) (hi' : d'.Usable i')
    (cut : q ≤ d.y.crewCut) (k : d.Advance d' i i' v v' U q) :
    d.Bridges d' i i' v v' U q := by
  intro g g' p hg hg' hp
  obtain ⟨V, sub, wide, stable, erase⟩ := k.platform
  let keep : Cells
    | .now => ∅
    | .ahead => d.cells .ahead
  have e : d.Erasure i v V q keep := {
    sub := fun
      | .now => Finset.empty_subset _
      | .ahead => le_rfl
    stable := fun
      | .now, _, ha => (Finset.notMem_empty _ ha).elim
      | .ahead, _, ha => stable _ ha
    omit_cell := fun
      | .now, _, ha, _ => erase _ ha
      | .ahead, _, ha, no => (no ha).elim }
  have h₀ := h.sparse e.sub
  have hi₀ := hi.sparse e.sub
  have hg₀ := hg.sparse e.sub
  have a := h.adjust h₀ hi hi₀ cut (e.edit wide)
  refine (((a.compare hg hg₀).congr (fun _ _ => rfl) p).restrict sub).trans ?_
  have z : d.z = d'.y := by unfold Roster.z; rw [k.future]; rfl
  have long := h.long (by rw [k.future]; rfl)
  change Mileage.Long ⟨d.y, d.z⟩ at long
  rw [z] at long
  have b : (d.sparse keep).Bills d'.y := z ▸ h₀.toValid.bills
  have b' : d'.Bills d'.y := ⟨.inl rfl, by simp [k.solo]⟩
  have s := h₀.issue b hi₀ hg₀ v k.lam
  have t := h'.issue b' hi' hg' v' rfl
  refine s.compare t (rates _ long) (out_wide _ k.wide) cut ?_ hp
  have empty : d'.cells .ahead = ∅ := by
    by_contra he
    have some := h'.presence (Finset.nonempty_iff_ne_empty.mpr he)
    simp [k.solo] at some
  rw [ledger, ledger,
    run_nil (show (d.sparse keep).cells .now = ∅ from rfl), run_nil empty,
    List.append_nil, List.nil_append]
  change Align _ U (d.run i v .ahead) _
  unfold run
  rw [← k.cells]
  refine Align.cells_pair (fun a ha => pair (k.identical a ha) ?_ (k.stable a ha))
  exact expand k.wide (by
    change d'.y.B0 ≤ (d.z.key a).w 0
    rw [z]; exact (d'.y.width_bounds ..).1)

section
variable [RawTune]

public theorem Ready.light (h : d.Ready) (hi : d.Usable i)
    (cut : q ≤ d.y.crewCut) (wide : Avg.Wide d.top U)
    (o : ∀ r, ∀ a ∈ d.cells r, Omittable (d.panel i v r a) U q)
    (hg : d.Trusted g) :
    Light U q (d.ticket i v g) := by
  obtain ⟨_, b, long⟩ := h.toValid.exists_long
  have s := h.issue b hi hg v rfl
  have r := rates d.lam long
  exact s.absolute (expand wide r.width) (cut.trans r.cut)
    (fun _ _ ha => s.skip h.toValid wide ha (o _ _ ha))

public theorem Ready.fund (h : d.Ready) (hi : d.Usable i) (hg : d.Trusted g) (v) :
    Light Set.univ d.y.crewFund (d.ticket i v g) :=
  h.light hi (by eprice [d.y.pos]) (fun _ _ => Set.subset_univ _)
    (fun _ _ _ => .inr (.inl (panel_fund h.toValid ..))) hg

end

/-! ## Recovery -/

public theorem Ready.recovery [Marshal.Theory] [Peel.DirtyTheory] [SkipTheory]
    {x} (h : d.Ready) (beds : d.Bedside) (hi : d.Charged i)
    (cut : q ≤ d.y.crewCut)
    (pure : ∀ r, ∀ a ∈ d.cells r, Pristine (d.panel i v r a) (disc d.top x) q)
    (one : ∀ y ∈ disc d.top x, d.alpha (v, y) = 1) :
    (d.office i).FreeAt v x q := by
  obtain ⟨z, b, long⟩ := h.toValid.exists_long
  have rate := rates d.lam long
  apply Crew.free_of_rec (h.strong beds hi).toOK
  intro g hg
  have t := beds.patch hg
  have s := h.issue b hi.toUsable t v rfl
  have wide : Avg.Wide d.top (disc d.top x) := fun _ hy _ hz => High.sub_trans hz hy
  have u : (d.ledger i v).Pure (cube d.lam z) (disc d.top x) q := by
    refine forall_ledger.mpr fun r a ha => (pure r a ha).pure
      (s.valid ha).toGood (slot_wide h.toValid wide i v r a) rate cut (panel_fund h.toValid ..)
  refine ⟨slice (d.patch g) v, _, fun _ hy => (patch_eq (one _ hy) _).symm, ?_,
    ((u.purified s.ans.valid s.ans.ok).recovers s.ans.ok
      (cut.trans rate.cut)).weaken le_rfl rate.win⟩
  have layer := s.ans.layer
  rw [(h.paid hi t).film_estate] at layer
  rw [load_eq]
  exact Crew.backed_of_real d.lam (slice_width t.width v) (fun _ => t.det_neg _) layer

end Docket

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal
