module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.StudioCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Eval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# A studio at the prices of one year

Monetary interface for a studio. We run all solves at a single calendar
(in station usage: the *next* one). One layer has the cheapest rates:
in a typical usage the program acts using its packets. Unless specified
otherwise, budgets don't rely on the presence of any more expensive layers.

Variations on the use of programs:
* a silent studio (no program slots; `Studio.Silent`);
* allowing, in addition to the 24-species transactions, pair controls
  (as in a private disk); program stamps of this latter kind are
  recorded in `drive`;
* acting using a more expensive layer (private disk, combined stack).
  See `Fancy`.

Cost (lower bounds):
* `y.p j` each transaction wave;
* `y.cheap j` each isolated wave;
* program inputs pay an additional price (see `offer`).

This additional price is an assumption (as in `Bid`), when needed. Just like
the preceding qualitative laws, the structural counting law in `Mint` is
for arbitrary fine performances (not paying this price).

There will be other laws that go with this usage, in particular about
optics, covariance, and specific control of the response, not covered
by the charges alone.

Here, see e.g. `Mint.price_drop` (accuracy of forgetting higher
powers of program use), `Mint.price_program` (price for a step of
the program), `Mint.F_diff` and `Mint.F1_diff` (premium, beyond
the bare equation, on general warm calls).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Classical

variable [Zoom] (s : Studio)

/-! ## Frozen across different skies

Generalize the station freeze to pairs of skies that are related at
some points.
-/

variable {σ β ρ : Type}

def Still (Twin : Sky → Sky → K4 → Prop)
    (π : Seat β ρ → Sky) (P : Tape (s.Tag σ) β ρ) (d : MI (s.Tag σ))
    (G : s.Grammar σ β ρ) : Prop :=
  ∀ ⦃i j x⦄, Twin (π i) (π j) x →
    (∀ ⦃f⦄, P d f → f i.1 (i.2,x) = f j.1 (j.2,x)) →
    ∀ ⦃f⦄, G.sliced d f → ∀ θ, f i (θ,x) = f j (θ,x)

structure Frost (Twin : Sky → Sky → K4 → Prop) : Prop where
  box {σ β ρ : Type} [Finite σ] [Finite ρ] {π} {P : Tape (s.Tag σ) β ρ}
      {d : MI (s.Tag σ)} :
    s.Deck π P → d.size ≤ s.cap → s.count s.txn d ≤ 22 →
    ∃ G, s.Record π P {d' | d' ≤ d} G ∧ s.Still Twin π P d G

theorem Frost.frozen {s : Studio} {Twin} (h : s.Frost Twin) (hr : ∀ a x, Twin a a x) :
    s.Frozen where
  box deck hd ht := by
    obtain ⟨G,R,H⟩ := h.box deck hd ht
    refine ⟨G, R, fun _ _ he x => H ?_⟩
    rw [he]
    exact hr _ _

theorem Frozen.frost {s : Studio} (h : s.Frozen) :
    s.Frost (fun a b _ => a = b) where
  box deck hd ht := by
    obtain ⟨G,R,H⟩ := h.box deck hd ht
    exact ⟨G, R, fun _ _ _ he => H he _⟩

/-! ## Markers -/

/-- Stamps for isolated waves. -/
def solo : Set s.Stamp := s.wave \ s.txn

/-- Marker stamps outside the drives (transaction marker stamps). -/
def mark (drive : Set s.Stamp) : Set s.Stamp := s.marker \ drive

/-- Cost in waves when the program is used. In particular, two
transaction markers require at least twice the wave count (we won't
need sharper rules when there are three or more). -/
structure Flesh (drive rich : Set s.Stamp) [Finite σ] (d : MI (s.Tag σ)) : Prop where
  one : 0 < s.count (s.mark drive) d → 24 ≤ s.count rich d
  two : s.count (s.mark drive) d = 2 → 48 ≤ s.count rich d
  solo : 0 < s.count drive d → 2 ≤ s.count s.solo d

abbrev Fat (drive : Set s.Stamp) [Finite σ] := s.Flesh (σ := σ) drive s.txn

/-! ## Year amounts -/

variable [Request] [Design] [Forecast] (y : Year) (j : Year.Rank)

abbrev hot : ℝ := y.x * y.menu.v 220
abbrev cool : ℝ := 0.9 * hot y
abbrev slope : ℝ := hot y / 2
abbrev gain : ℝ := 0.99 * y.cheap j

structure Mint (drive : Set s.Stamp) : Prop extends s.Works, s.Recordable where
  frozen : s.Silent → s.Frozen
  clear {β ρ : Type} [Finite ρ] {π : Seat β ρ → Sky} : Mild π → s.air.Clear π
  cap : s.cap = y.depth
  room : s.room = y.x * c 80
  w : s.w = y.x * c 190
  fee : s.fee = y.x * c 195
  txn_cost {i} : i ∈ s.txn → y.p j ≤ s.cost i
  solo_cost {i} : i ∈ s.solo → y.cheap j ≤ s.cost i
  drive_marker : drive ⊆ s.marker
  flip_drive (i) : s.flipStamp i ∈ drive ↔ i ∈ drive
  fat {a g f} : (s.single a g f).Fine →
    ∀ {d}, d.size ≤ s.cap → (s.single a g f).eff d ≠ 0 → s.Fat drive d

def offer (drive : Set s.Stamp) (i : s.Stamp) : ℝ :=
  if i ∈ drive then 36 * y.p j else 13 * y.p j

/-- Bid prices (above warm rates). -/
structure Bid (drive : Set s.Stamp) (a : Sky) (g : MF) (f : s.Program) : Prop where
  g : Price (hot y) (g - s.venue a)
  f (i) : Price (s.offer y j drive (s.stamp i)) (f i)

variable {s} in
/-- Lower prices, also for multiple tags. This is just the qualification
for seeking recovery; take the sky and program into account when asking
for a window of recovery. -/
structure Take.Warm [Finite σ] (t : s.Take σ) : Prop where
  g {d} : d.size ≤ s.cap → d ≠ 0 → Price (cool y * d.size) (t.g d)
  f (i) : Price (cool y) (t.f i)

/-- At a sky/program, a window of recovery. -/
structure Window (a : Sky) (f : s.Program) (U : Set K4) (q : ℝ) : Prop where
  recover {σ : Type} [Finite σ] (t : s.Take σ) :
    t.sky = a → t.f = f → t.Fine → s.Symm t.g → t.Warm y →
    t.Rec U q (gain y j)

variable (k : Year.Rank) (drive rich : Set s.Stamp)

/-- In addition to `Mint`, a distinguished expensive layer at rank `k` is the
only target of transaction markers. The waves expensive at that rank include
`rich`. For example, this allows using the program of an expensive layer even
when cheaper layers are present.

There is a trivial choice (`rich = txn`, `k=j`) when this isn't needed.
-/
structure Fancy : Prop where
  txn : rich ⊆ s.txn
  cost {i} : i ∈ rich → y.p k ≤ s.cost i
  flesh {a g f} : (s.single a g f).Fine →
    ∀ {d}, d.size ≤ s.cap → (s.single a g f).eff d ≠ 0 → s.Flesh drive rich d

/-! ## Grading helpers -/

variable [Finite σ]

section
omit [Request] [Design] [Forecast]

theorem count_split {A B : Set s.Stamp} (h : A ⊆ B) (d : MI (s.Tag σ)) :
    s.count B d = s.count (B \ A) d + s.count A d := by
  induction d using MI.induction with
  | zero => simp only [count_zero, add_zero]
  | step d i ih =>
    rw [count_add, count_add, count_add, ih, add_add_add_comm]
    cases i with
    | inl => simp
    | inr i =>
      by_cases hi : i ∈ A
      · simp [count_basis_inr, hi, h hi]
      · simp [count_basis_inr, hi]

theorem count_mono_set {A B : Set s.Stamp} (h : A ⊆ B) (d : MI (s.Tag σ)) :
    s.count A d ≤ s.count B d := by
  rw [s.count_split h d]; exact Nat.le_add_left ..

theorem count_bound {A B : Set s.Stamp} (h : Disjoint A B) (d : MI (s.Tag σ)) :
    s.count A d + s.count B d ≤ d.size := by
  have ha : A ⊆ Set.univ \ B := fun _ hi => ⟨trivial,h.notMem_of_mem_left hi⟩
  calc
    _ ≤ _ := Nat.add_le_add_right (s.count_mono_set ha d) _
    _ = _ := (s.count_split (Set.subset_univ B) d).symm
    _ ≤ _ := s.count_le_size ..

variable {s} in
theorem Specs.distinct (h : s.Specs) : Disjoint s.wave s.marker :=
  Set.disjoint_left.mpr (by rintro _ hw ⟨i,rfl⟩; exact h.not_wave i hw)

end

/-! ## Size tariff

Use `slope` times the size of a degree for the budget; in particular
the warm conditions suffice.
-/

def base (d : MI (s.Tag σ)) : ℝ := slope y * d.size

variable {s y j k drive rich}
variable {t t' : s.Take σ}
variable {a : Sky} {g g' : MF} {f f' : s.Program}

section
omit [Zoom]
variable (y j)

theorem hot_pos : 0 < hot y := by eprice [y.pos]

theorem cool_hot : cool y ≤ hot y := by unfold cool; linarith only [hot_pos y]

theorem cool_slope : cool y = 1.8 * slope y := by unfold cool slope; ring

theorem slope_pos : 0 < slope y := half_pos (hot_pos y)

theorem hot_cheap : 100000 * hot y ≤ y.cheap j := by eprice [y.pos, j.isLt]

theorem cheap_p : y.cheap j ≤ y.p j := by eprice [y.pos, j.isLt]

end

theorem offer_bound (i) : hot y ≤ s.offer y j drive i := by
  unfold offer
  split <;> linarith only [hot_cheap y j, cheap_p y j, hot_pos y]

theorem warm_single (hg : Price (cool y) (g - s.venue a))
    (hf : ∀ i, Price (cool y) (f i)) :
    (s.single a g f).Warm y where
  g {d} _ hd := by
    by_cases he : d = MI.basis (.inl ())
    · rw [he, single_entry, MI.size_basis, Nat.cast_one, mul_one]; exact hg
    rw [single_other _ _ _ _ hd he]
    exact Price.zero
  f := hf

theorem Bid.warm (bid : s.Bid y j drive a g f) :
    (s.single a g f).Warm y :=
  warm_single (bid.g.mono (cool_hot y)) fun i => (bid.f i).mono ((cool_hot y).trans (offer_bound _))

theorem Specs.fine_bid [RawTheory] (h : s.Specs) (bid : s.Bid y j drive a g f)
    (gu : UniformZ s.room g) (fu : ∀ i, UniformZ s.room (f i)) :
    (s.single a g f).Fine :=
  h.fine_single gu
    ⟨_,sub_add_cancel g (s.venue a) ▸
      (bid.g.mono (min_le_left _ _)).add ((h.venue_price a).mono (min_le_right _ _))⟩
    fu fun i => ⟨_,bid.f i⟩

theorem base_basis (i : s.Tag σ) : s.base y (MI.basis i) = slope y := by
  rw [base, MI.size_basis, Nat.cast_one, mul_one]

variable (m : s.Mint y j drive)

namespace Mint
include m

theorem fancy : s.Fancy y j drive s.txn :=
  ⟨le_rfl, m.txn_cost, m.fat⟩

theorem fee_pos : 0 < s.fee := by
  linarith only [m.fee_bound, m.w_pos]

theorem slope_big : 100000 * s.fee ≤ slope y := by
  rw [m.fee]; eprice [y.pos]

theorem cost {i} (hi : i ∈ s.wave) : y.cheap j ≤ s.cost i := by
  by_cases ht : i ∈ s.txn
  · exact (cheap_p y j).trans (m.txn_cost ht)
  exact m.solo_cost ⟨hi,ht⟩

theorem premium : s.Premium (σ := σ) (s.base y) (0.999 * y.cheap j) := by
  intro i hi
  rw [base_basis]
  linarith only [m.cost hi, hot_cheap y j, m.slope_big, m.fee_pos, show slope y = hot y / 2 from rfl]

theorem budget : s.Budget (σ := σ) (s.base y) where
  add _ _ _ := by unfold base; rw [MI.size_add, Nat.cast_add, mul_add]
  wave hi := by
    have h := m.premium (σ := σ) hi
    linarith only [h, hot_cheap y j, hot_pos y]

theorem paid (wt : t.Warm y) : t.Paid (s.base y) where
  budget := m.budget
  g hd he := (wt.g hd he).mono (by
    unfold base
    have := mul_le_mul_of_nonneg_right
      (Nat.one_le_cast.mpr (MI.size_pos.mpr he)) (slope_pos y).le
    rw [cool_slope]
    linarith only [this, m.slope_big, m.fee_pos])
  f i := (wt.f i).mono (by
    rw [base_basis, cool_slope]
    linarith only [m.slope_big, m.fee_pos])

theorem cut : Logic.Cutoff (slope y) s.fee s.w :=
  (m.budget (σ := Unit) |>.valid m.toSpecs).cutoff (slope_pos y).le

theorem depth :
    y.cap ≤ slope y * (s.cap + 1) + s.fee - 90 * s.w := by
  have d : y.cap ≤ slope y * s.cap := by rw [m.cap]; eprice [y.pos]
  linarith only [d, m.fee_bound, m.w_pos, slope_pos y]

end Mint

/-! ## Evaluation and bare error -/

section
omit [Request] [Design] [Forecast]

theorem Take.freeze_meter (t : s.Take σ) (θ) :
    freeze (t.meter.eval s.cap) θ = t.g0 := by
  funext x
  unfold freeze g0
  rw [Series.eval, Series.eval, Finset.sum_apply, Finset.sum_apply]
  rfl

theorem Take.freeze_bare (t : s.Take σ) :
    freeze ((Logic.dens s.Λ t.meter).eval s.cap) 0 = t.bare.eval s.cap := by
  funext x
  unfold freeze
  rw [Series.eval, Series.eval, Finset.sum_apply, Finset.sum_apply]
  rfl

theorem Take.F1_eq (t : s.Take σ) :
    t.F1 = t.bare.eval s.cap + t.bill.eval s.cap := Series.eval_add ..

end

namespace Mint

variable [RawTheory]
variable (ht : t.Fine) (wt : t.Warm y)
include m ht wt

theorem meter_lit :
    Logic.Lit (Logic.Tariff.cap s.cap (slope y) s.fee) s.w t.meter where
  uniform hd := uniform_inert ((ht.g_uniform hd).mono m.room_le)
  star z := by rw [Take.meter_apply, ht.head]; exact m.venue_background _ _
  paid _ hd hn := by rw [add_zero]; exact fun z => (m.paid wt |>.g hd hn).apply z.2

theorem patch (hs : s.Symm t.g) (x) : Raw.Patch s.w t.g0 x := by
  have sym z : ((t.meter.eval s.cap) z).IsSymm := by
    change (freeze (t.meter.eval s.cap) z.1 z.2).IsSymm
    rw [Take.freeze_meter]
    exact hs.eval _
  rw [← t.freeze_meter 0]
  exact (m.meter_lit ht wt).eval_patch m.cut sym ..

theorem bare [ArcTheory] :
    Price y.cap (t.bare.eval s.cap - Raw.E s.Λ t.g0) := by
  rw [← Take.freeze_bare, ← t.freeze_meter 0]
  exact ((m.meter_lit ht wt).eval_dens m.cut m.price_Λ _).mono m.depth

variable [Logic.Theory]

theorem h_lit :
    Logic.Lit (Logic.Tariff.cap s.cap (slope y) s.fee) s.w t.h := by
  obtain ⟨F,sess⟩ := m.toWorks.solo σ t.sky
  rw [← sess.w]
  have ready := sess.ready_solo ht
  exact ready.fabric_lit (m.funds ht (m.paid wt) sess.degrees sess.w ready.works ((),0))

theorem patch_h (hs : s.Symm t.g) (θ x) : Raw.Patch s.w (freeze (t.h.eval s.cap) θ) x :=
  (m.h_lit ht wt).eval_patch m.cut (m.symm ht hs).h.eval ..

theorem restored [ArcTheory] (θ) :
    Price y.cap (freeze t.E θ - Raw.E s.Λ (freeze (t.h.eval s.cap) θ)) :=
  ((m.h_lit ht wt).eval_dens m.cut m.price_Λ _).mono m.depth

end Mint

/-! ## Wave discrepancy

Premium estimates with no degree weights. For a difference, it is
enough to know even a uniform price on each coefficient. -/

section
omit [Request] [Design] [Forecast]

variable {A : Type} [Prices A]

/-- Price on all coefficients through the cap. -/
def Full (s : Studio) (p : ℝ) (f : Series (s.Tag σ) A) : Prop :=
  ∀ ⦃d⦄, d.size ≤ s.cap → Price p (f d)

theorem Pays.full [AddCommGroup A] [PriceGroup A] {e : ℝ}
    {p} {f : Series (s.Tag σ) A} {r} (h : s.Pays p e f)
    (hz : f 0 = 0) (hr : ∀ d, r ≤ p d + s.fee + e) :
    s.Full r f := by
  intro d hd
  by_cases he : d = 0
  · rw [he, hz]; exact Price.zero
  exact (h hd he).mono (hr d)

theorem Full.eval [AddCommGroup A] [PriceGroup A] {r : ℝ}
    {f : Series (s.Tag σ) A} (h : s.Full r f) :
    Price r (f.eval s.cap) := Price.sum fun _ hd => h (MI.mem_cap.mp hd)

namespace Take

/-- Uniform price on differences. -/
structure Step (t t' : s.Take σ) (p : ℝ) : Prop where
  sky : t.sky = t'.sky
  g : s.Full p (t.g - t'.g)
  f (i) : Price p (t.f i - t'.f i)

/-- Coefficient prices on wave discrepancies. -/
structure Gap (t : s.Take σ) (p : ℝ) : Prop where
  y (a : _) : s.Full p (t.y a)
  corr : s.Full p t.corr
  bill : s.Full p t.bill

structure Delta (t t' : s.Take σ) (p : ℝ) : Prop where
  y (a : _) : s.Full p (t.y a - t'.y a)
  corr : s.Full p (t.corr - t'.corr)
  bill : s.Full p (t.bill - t'.bill)

variable {p : ℝ}

theorem Gap.h (g : t.Gap p) : s.Full p (t.h - t.meter) := by
  let := Fintype.ofFinite s.tune.Note
  intro d hd
  rw [h_stitch, Series.sub_apply, Logic.stitch_apply, add_sub_cancel_left]
  exact Price.sum fun a _ => g.y a hd

theorem Delta.h (g : t.Delta t' p) :
    s.Full p ((t.h - t.meter) - (t'.h - t'.meter)) := by
  let := Fintype.ofFinite s.tune.Note
  intro d hd
  simp only [h_stitch, Series.sub_apply, Logic.stitch_apply, add_sub_cancel_left]
  rw [← Finset.sum_sub_distrib]
  exact Price.sum fun a _ => g.y a hd

theorem Step.shift (h : t.Step t' p) : t.Shift t' 0 (p - s.fee) where
  sky := h.sky
  g := fun _ hd _ => by rw [Pi.zero_apply, zero_add, add_sub_cancel]; exact h.g hd
  f i := by rw [Pi.zero_apply, zero_add, add_sub_cancel]; exact h.f i

end Take

theorem step_single {p : ℝ} (hg : Price p (g - g')) (hf : ∀ i, Price p (f i - f' i)) :
    (s.single a g f).Step (s.single a g' f') p where
  sky := rfl
  g := by
    intro d _
    rw [Series.sub_apply]
    by_cases he : d = 0
    · rw [he, single_head, single_head, sub_self]; exact Price.zero
    by_cases hd : d = MI.basis (.inl ())
    · rw [hd, single_entry, single_entry, sub_sub_sub_cancel_right]
      exact hg
    rw [single_other _ _ _ _ he hd, single_other _ _ _ _ he hd, sub_self]
    exact Price.zero
  f := hf

end

namespace Mint

omit [Zoom] in
theorem cap_reserve : 0.999 * y.cheap j ≤ y.cap := by
  eprice [y.pos, j.isLt]

include m

theorem paid_zero (wt : t.Warm y) : t.Paid 0 := by
  have h := m.paid wt
  have low (d : MI (s.Tag σ)) : 0 ≤ s.base y d :=
    mul_nonneg (slope_pos y).le (Nat.cast_nonneg _)
  exact {
    budget := {
      add := by intros; exact (zero_add _).symm.le
      wave := fun hi => le_trans (add_le_add_left (low _) _) (h.budget.wave hi) }
    g := fun hd hn => (h.g hd hn).mono (add_le_add_left (low _) _)
    f := fun i => (h.f i).mono (add_le_add_left (low _) _) }

private theorem premium_zero :
    s.Premium (σ := σ) 0 (0.999 * y.cheap j + s.w) := by
  intro i hi
  have h := m.premium (σ := σ) hi
  rw [base_basis] at h
  rw [Pi.zero_apply]
  linarith only [h, m.slope_big, m.fee_bound, m.w_pos]

variable [BonusTheory] (ht : t.Fine) (wt : t.Warm y)
include ht wt

theorem gap : t.Gap (0.999 * y.cheap j) := by
  obtain ⟨hy,hc⟩ := m.bonus ht (m.paid_zero wt) m.premium_zero
  refine ⟨fun a => (hy a).full (t.y_zero _) ?_, hc.full t.corr_zero ?_,
    (Take.pays_bill hc).full t.bill_zero ?_⟩ <;>
    (intro; rw [Pi.zero_apply]; linarith only [m.fee_bound, m.w_pos])

section

variable [RawTheory] [Logic.Theory] [ArcTheory]

theorem F_price : Price (0.999 * y.cheap j) (t.F - Raw.E s.Λ t.g0) := by
  rw [m.F_eq ht, Series.eval_add, add_sub_right_comm]
  exact ((m.bare ht wt).mono cap_reserve).add (m.gap ht wt).corr.eval

omit [Logic.Theory] in
theorem F1_price : Price (0.999 * y.cheap j) (t.F1 - Raw.E s.Λ t.g0) := by
  rw [t.F1_eq, add_sub_right_comm]
  exact ((m.bare ht wt).mono cap_reserve).add (m.gap ht wt).bill.eval

end

variable (ht' : t'.Fine) (wt' : t'.Warm y) {p} (step : t.Step t' p)
include ht' wt' step

theorem delta : t.Delta t' (p + 0.999 * y.cheap j) := by
  obtain ⟨hy,hc⟩ := m.bonus_lip ht ht' (m.paid_zero wt) (m.paid_zero wt') step.shift m.premium_zero
  refine ⟨fun a => (hy a).full (by simp) ?_, hc.full (by simp) ?_,
    (Take.pays_bill_sub hc).full (by simp) ?_⟩ <;>
    (intro; rw [Pi.zero_apply]; linarith only [m.fee_bound, m.w_pos])

variable [RawTheory] [ArcTheory]

theorem F_diff [Logic.Theory] :
    Price (min y.cap (p + 0.999 * y.cheap j))
      ((t.F - Raw.E s.Λ t.g0) - (t'.F - Raw.E s.Λ t'.g0)) := by
  rw [m.F_eq ht, m.F_eq ht', Series.eval_add, Series.eval_add,
    add_sub_right_comm _ _ (Raw.E _ _), add_sub_right_comm _ _ (Raw.E _ _), add_sub_add_comm]
  apply Price.add (((m.bare ht wt).sub (m.bare ht' wt')).mono (min_le_left ..))
  rw [← Series.eval_sub]
  exact (m.delta ht wt ht' wt' step).corr.eval.mono (min_le_right ..)

theorem F1_diff :
    Price (min y.cap (p + 0.999 * y.cheap j))
      ((t.F1 - Raw.E s.Λ t.g0) - (t'.F1 - Raw.E s.Λ t'.g0)) := by
  rw [t.F1_eq, t'.F1_eq,
    add_sub_right_comm _ _ (Raw.E _ _), add_sub_right_comm _ _ (Raw.E _ _), add_sub_add_comm]
  apply Price.add (((m.bare ht wt).sub (m.bare ht' wt')).mono (min_le_left ..))
  rw [← Series.eval_sub]
  exact (m.delta ht wt ht' wt' step).bill.eval.mono (min_le_right ..)

end Mint

/-! ## Freedom in budgeting

Arbitrarily large payments give exact qualitative statements.
-/

section
omit [Request] [Design] [Forecast]

open Filter

/-- There are always (low) tariffs for a fine call. -/
theorem Take.Fine.eventual (ht : t.Fine) :
    ∀ᶠ q : ℝ in atBot, t.Paid (fun d => q * d.size) := by
  have hg : ∀ᶠ q : ℝ in atBot,
      ∀ d ∈ (MI.cap (σ := s.Tag σ) s.cap : Set _), Price (q + s.fee) (t.g d) := by
    rw [eventually_all_finite (MI.cap s.cap).finite_toSet]
    intro d hd
    obtain ⟨r,h⟩ := ht.g_bounded (MI.mem_cap.mp hd)
    exact (eventually_le_atBot _).mono fun _ hq => h.mono (le_sub_iff_add_le.mp hq)
  have hf : ∀ᶠ q : ℝ in atBot, ∀ i, Price (q + s.fee) (t.f i) := by
    rw [eventually_all]
    intro i
    obtain ⟨r,h⟩ := ht.f_bounded i
    exact (eventually_le_atBot _).mono fun _ hq => h.mono (le_sub_iff_add_le.mp hq)
  have hc : ∀ᶠ q : ℝ in atBot, ∀ i, q + 2*s.fee ≤ s.cost i :=
    eventually_all.mpr fun _ => (eventually_le_atBot _).mono fun _ => le_sub_iff_add_le.mp
  refine ((eventually_le_atBot 0).and (hg.and (hf.and hc))).mono ?_
  rintro q ⟨hq,gg,ff,cc⟩
  exact {
    budget := {
      add := fun _ _ _ => by rw [MI.size_add, Nat.cast_add, mul_add]
      wave := fun _ => by rw [MI.size_basis, Nat.cast_one, mul_one]; exact cc _ }
    g := fun hd hn => (gg _ (MI.mem_cap.mpr hd)).mono (by
      have h := Nat.one_le_cast (α := ℝ) |>.mpr (MI.size_pos.mpr hn)
      exact add_le_add_left
        ((mul_le_mul_of_nonpos_left h hq).trans_eq (mul_one q)) _)
    f := fun _ => by rw [MI.size_basis, Nat.cast_one, mul_one]; exact ff _ }

/-- A budget surcharge for a set of stamps (or discount if negative). -/
def plus (s : Studio) (p : MI (s.Tag σ) → ℝ) (A : Set s.Stamp) (e : ℝ)
    (d : MI (s.Tag σ)) : ℝ :=
  p d + s.count A d * e

variable {p : MI (s.Tag σ) → ℝ} {A : Set s.Stamp} {e : ℝ}

theorem plus_of_zero {d} (hz : s.count A d = 0) : s.plus p A e d = p d := by
  rw [plus, hz, Nat.cast_zero, zero_mul, add_zero]

theorem plus_le (he : e ≤ 0) (d) : s.plus p A e d ≤ p d :=
  add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) he)

theorem plus_gain {d} (hz : 0 < s.count A d) (he : 0 ≤ e) :
    p d + e ≤ s.plus p A e d :=
  add_le_add_right (le_mul_of_one_le_left he (Nat.one_le_cast.mpr hz)) _

theorem plus_basis_of_mem {i} (hi : i ∈ A) :
    s.plus p A e (MI.basis (.inr i)) = p (MI.basis (.inr i)) + e := by
  rw [plus, count_basis_inr, ite_eq_left hi, Nat.cast_one, one_mul]

theorem plus_basis_of_notMem {i} (hi : i ∉ A) :
    s.plus p A e (MI.basis (.inr i)) = p (MI.basis (.inr i)) :=
  plus_of_zero (by rw [count_basis_inr, ite_eq_right hi])

theorem Budget.plus (b : s.Budget p)
    (h : ∀ ⦃i⦄, i ∈ s.wave → i ∈ A → p (MI.basis (.inr i)) + 2*s.fee + e ≤ s.cost i) :
    s.Budget (s.plus p A e) where
  add hd hn hn' := by
    unfold Studio.plus
    rw [count_add, Nat.cast_add, add_mul, add_add_add_comm _ (_*_) _ (_*_)]
    exact add_le_add_left (b.add hd hn hn') _
  wave {i} hi := by
    by_cases ha : i ∈ A
    · rw [plus_basis_of_mem ha, add_right_comm]
      exact h hi ha
    rw [plus_basis_of_notMem ha]
    exact b.wave hi

theorem Take.Paid.discount (pay : t.Paid p) (he : 0 ≤ e) (A) :
    t.Paid (s.plus p A (-e)) where
  budget := pay.budget.plus fun _ hi _ =>
    (add_le_of_nonpos_right (neg_nonpos.mpr he)).trans (pay.budget.wave hi)
  g hd hn := (pay.g hd hn).mono (add_le_add_left (plus_le (neg_nonpos.mpr he) _) _)
  f i := (pay.f i).mono (add_le_add_left (plus_le (neg_nonpos.mpr he) _) _)

variable {d : MI (s.Tag Unit)}
variable (ht : (s.single a g f).Fine) (ht' : (s.single a g f').Fine)
include ht

/-- If some marker slots are blank, arbitrarily large prices on
any degree involving their stamps. -/
theorem pay_blank (hA : Disjoint s.wave A) (hf : ∀ i, s.stamp i ∈ A → f i = 0)
    (hz : 0 < s.count A d) (q : ℝ) :
    ∃ p, (s.single a g f).Paid p ∧ q ≤ p d := by
  obtain ⟨p,pay⟩ : ∃ p, (s.single a g f).Paid p := let ⟨_,hp⟩ := ht.eventual.exists; ⟨_,hp⟩
  let e := max (q - p d) 0
  refine ⟨s.plus p A e, {
    budget := pay.budget.plus fun _ hi ha => (hA.notMem_of_mem_left hi ha).elim
    g := ?_
    f := ?_ }, ?_⟩
  · intro k hk hn
    by_cases h : k = MI.basis (.inl ())
    · subst k
      rw [plus_of_zero (s.count_basis_inl A _)]
      exact pay.g hk hn
    rw [single_other _ _ _ _ hn h]
    exact Price.zero
  · intro i
    by_cases hi : s.stamp i ∈ A
    · change Price _ (f i)
      rw [hf i hi]
      exact Price.zero
    rw [plus_basis_of_notMem hi]
    exact pay.f i
  · exact (sub_le_iff_le_add'.mp (le_max_left _ _)).trans (plus_gain hz (le_max_right _ _))

include ht'

/-- A change confined to some slots: arbitrarily large prices for
the difference on a degree *not* involving their stamps. -/
theorem pay_change (hf : ∀ i, s.stamp i ∉ A → f i = f' i)
    (hz : s.count A d = 0) (q : ℝ) :
    ∃ p e, (s.single a g f).Paid p ∧ (s.single a g f').Paid p ∧
      (s.single a g f).Shift (s.single a g f') p e ∧ q ≤ p d + e := by
  obtain ⟨p,pay,pay'⟩ : ∃ p, (s.single a g f).Paid p ∧ (s.single a g f').Paid p :=
    let ⟨_,hp⟩ := (ht.eventual.and ht'.eventual).exists; ⟨_,hp⟩
  let e := max (q - p d) 0
  have he : 0 ≤ e := le_max_right ..
  refine ⟨_,e,pay.discount he A,pay'.discount he A,
    shift_single (by rw [sub_self]; exact Price.zero) ?_,?_⟩
  · intro i
    by_cases hi : s.stamp i ∈ A
    · rw [plus_basis_of_mem hi, add_right_comm _ s.fee, neg_add_cancel_right]
      exact (pay.f i).sub (pay'.f i)
    rw [hf i hi, sub_self]
    exact Price.zero
  · rw [plus_of_zero hz]
    exact sub_le_iff_le_add'.mp (le_max_left _ _)

variable [Logic.Theory]

omit ht' in
theorem Works.corr_blank (ws : s.Works)
    (hA : Disjoint s.wave A) (hf : ∀ i, s.stamp i ∈ A → f i = 0)
    (hd : d.size ≤ s.cap) (hz : 0 < s.count A d) :
    (s.single a g f).corr d = 0 := by
  have hn : d ≠ 0 := fun h => hz.ne ((congrArg _ h).trans (s.count_zero A)).symm
  refine zero_of_price fun q => ?_
  obtain ⟨p,pay,hq⟩ := pay_blank ht hA hf hz q
  exact ((ws.payoff ht pay).corr hd hn).mono (by linarith only [hq, ws.fee_bound, ws.w_pos])

theorem Works.corr_change (ws : s.Works) (hf : ∀ i, s.stamp i ∉ A → f i = f' i)
    (hd : d.size ≤ s.cap) (hz : s.count A d = 0) :
    (s.single a g f).corr d = (s.single a g f').corr d := by
  by_cases hn : d = 0
  · rw [hn, Take.corr_zero, Take.corr_zero]
  refine eq_of_price fun q => ?_
  obtain ⟨p,e,pay,pay',shift,hq⟩ := pay_change ht ht' hf hz q
  exact ((ws.lip ht ht' pay pay' shift).corr hd hn).mono
    (by linarith only [hq, ws.fee_bound, ws.w_pos])

omit ht' in
theorem Works.eff_blank [RawTheory] (ws : s.Works)
    (hA : Disjoint s.wave A) (hf : ∀ i, s.stamp i ∈ A → f i = 0)
    (hd : d.size ≤ s.cap) (hz : 0 < s.count A d) :
    (s.single a g f).eff d = 0 := by
  rw [ws.eff_eq ht hd, ws.bare_single A _ _ _ hz, zero_add]
  exact ws.corr_blank ht hA hf hd hz

theorem Works.eff_change (ws : s.Works) (hf : ∀ i, s.stamp i ∉ A → f i = f' i)
    (hd : d.size ≤ s.cap) (hz : s.count A d = 0) :
    (s.single a g f).eff d = (s.single a g f').eff d := by
  rw [ws.eff_eq ht hd, ws.eff_eq ht' hd, ws.corr_change ht ht' hf hd hz]; rfl

end

/-! ## Surrogate at a single call -/

section
omit [Request] [Design] [Forecast]
variable [Logic.Theory] [RawTheory]

theorem Works.single_F1 (ws : s.Works) (ht : (s.single a g f).Fine) :
    (s.single a g f).F1 = ∑ d ∈ MI.cap s.cap,
      if s.Keep d then (s.single a g f).eff d else 0 := by
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Series.add_apply]
  split
  next hk => rw [Take.bill_keep _ hk, ws.eff_eq ht (MI.mem_cap.mp hd)]
  next hk =>
    have hz : 0 < s.count s.marker d := by unfold Keep at hk; omega
    rw [Take.bill_kill _ hk, add_zero, ws.bare_single _ _ _ _ hz]

theorem Works.single_F1_zero (ws : s.Works) (ht : (s.single a g 0).Fine) :
    (s.single a g 0).F1 = (s.single a g 0).F := by
  rw [ws.single_F1 ht]
  refine Finset.sum_congr rfl fun d hd => ?_
  split
  · rfl
  next hk =>
    have hz : 0 < s.count s.marker d := by unfold Keep at hk; omega
    exact (ws.eff_blank ht ws.distinct (fun _ _ => rfl) (MI.mem_cap.mp hd) hz).symm

end

/-! ## A counting tariff

To price a degree use an additive budget:

* default weight `slope` (warm rate);
* `y.p k` less two fees on rich transaction waves;
* `y.cheap j` less two fees on solo waves;
* `u` (resp. `v`) less one fee on transaction (resp. drive)
  markers.
-/

section
variable (s y j k drive rich)

def quote (u v : ℝ) (d : MI (s.Tag σ)) : ℝ :=
  slope y * d.size +
  s.count rich d * (y.p k - 2*s.fee - slope y) +
  s.count s.solo d * (y.cheap j - 2*s.fee - slope y) +
  s.count (s.mark drive) d * (u - s.fee - slope y) +
  s.count drive d * (v - s.fee - slope y)

/-- Two-price program charge. -/
def ask (u v : ℝ) (i : s.Slot) : ℝ :=
  if s.stamp i ∈ drive then v else u

end

variable {u v : ℝ}

theorem quote_add (d d' : MI (s.Tag σ)) :
    s.quote y j k drive rich u v (d+d') =
      s.quote y j k drive rich u v d + s.quote y j k drive rich u v d' := by
  simp only [quote, count_add, MI.size_add, Nat.cast_add, add_mul, mul_add]
  ac_rfl

theorem quote_inl (i : σ) :
    s.quote y j k drive rich u v (MI.basis (.inl i)) = slope y := by
  simp only [quote, count_basis_inl, MI.size_basis, Nat.cast_zero, Nat.cast_one, zero_mul,
    add_zero, mul_one]

variable (r : s.Fancy y k drive rich)

namespace Mint
include m r

theorem quote_wave {i} (hi : i ∈ s.wave) :
    s.quote (σ := σ) y j k drive rich u v (MI.basis (.inr i)) + 2*s.fee ≤ s.cost i := by
  have hn := m.distinct.notMem_of_mem_left hi
  have h1 : i ∉ s.mark drive := fun h => hn h.1
  have h2 : i ∉ drive := fun h => hn (m.drive_marker h)
  simp only [quote, MI.size_basis, count_basis_inr, ite_eq_right h1, ite_eq_right h2, Nat.cast_zero,
    zero_mul, add_zero, Nat.cast_one, mul_one]
  by_cases hr : i ∈ rich
  · have hs : i ∉ s.solo := fun h => h.2 (r.txn hr)
    rw [ite_eq_left hr, ite_eq_right hs, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul,
      add_sub_cancel, sub_add_cancel]
    exact r.cost hr
  rw [ite_eq_right hr, Nat.cast_zero, zero_mul, add_zero]
  split
  · rw [Nat.cast_one, one_mul, add_sub_cancel, sub_add_cancel]
    exact m.cost hi
  rw [Nat.cast_zero, zero_mul, add_zero]
  simpa only [base_basis] using m.budget (σ := Unit) |>.wave hi

theorem quote_budget : s.Budget (σ := σ) (s.quote y j k drive rich u v) where
  add _ _ _ := (quote_add ..).le
  wave hi := m.quote_wave r hi

theorem quote_stamp (i : s.Slot) :
    s.quote (σ := σ) y j k drive rich u v (MI.basis (.inr (s.stamp i))) + s.fee =
      s.ask drive u v i := by
  have hr : s.stamp i ∉ rich := fun h => m.not_wave i (m.txn_wave (r.txn h))
  have hs : s.stamp i ∉ s.solo := fun h => m.not_wave i h.1
  simp only [quote, MI.size_basis, count_basis_inr, ite_eq_right hr, ite_eq_right hs, Nat.cast_zero,
    zero_mul, add_zero, Nat.cast_one, mul_one, ask]
  by_cases hd : s.stamp i ∈ drive
  · have hm : s.stamp i ∉ s.mark drive := fun h => h.2 hd
    rw [ite_eq_right hm, ite_eq_left hd, ite_eq_left hd, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one,
      one_mul, add_sub_cancel, sub_add_cancel]
  have hm : s.stamp i ∈ s.mark drive := ⟨⟨_,rfl⟩,hd⟩
  rw [ite_eq_left hm, ite_eq_right hd, ite_eq_right hd, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one,
    one_mul, add_sub_cancel, sub_add_cancel]

theorem quote_paid (hg : Price (cool y) (g - s.venue a))
    (hf : ∀ i, Price (s.ask drive u v i) (f i)) :
    (s.single a g f).Paid (s.quote y j k drive rich u v) := by
  refine paid_single (m.quote_budget r) ?_ ?_
  · rw [quote_inl]
    exact hg.mono (by
      rw [cool_slope]
      linarith only [m.slope_big, m.fee_pos])
  · intro i; rw [m.quote_stamp r]; exact hf i

theorem quote_bid (bid : s.Bid y k drive a g f) :
    (s.single a g f).Paid (s.quote y j k drive rich (13*y.p k) (36*y.p k)) :=
  m.quote_paid r (bid.g.mono (cool_hot y)) bid.f

theorem quote_shift {e : ℝ} (hg : Price (slope y + s.fee + e) (g - g'))
    (hf : ∀ i, Price (s.ask drive u v i + e) (f i - f' i)) :
    (s.single a g f).Shift (s.single a g' f') (s.quote y j k drive rich u v) e := by
  apply shift_single
  · rw [quote_inl]; exact hg
  · intro i; rw [m.quote_stamp r]; exact hf i

end Mint

/-! ## Counting bonuses -/

omit [Zoom] in
theorem slope_twice (y : Year) : slope y + slope y = hot y := add_halves _

omit [Zoom] in
theorem slope_p (y : Year) (k : Year.Rank) : 200000 * slope y ≤ y.p k := by
  linarith only [slope_twice y, hot_cheap y k, cheap_p y k]

namespace Mint
include m

theorem rich_margin (k : Year.Rank) : 0 ≤ y.p k - 2*s.fee - slope y := by
  linarith only [slope_p y k, m.slope_big, m.fee_pos]

theorem solo_margin : 0 ≤ y.cheap j - 2*s.fee - slope y := by
  linarith only [slope_twice y, hot_cheap y j, m.slope_big, m.fee_pos]

private theorem reduced {x : ℝ} {a b : ℕ} (h : a = b ∨ (cool y ≤ x ∧ a ≤ b)) :
    a * (x - s.fee - slope y) ≤ b * (x - s.fee - slope y) := by
  rcases h with rfl | ⟨hx,hab⟩
  · exact le_rfl
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (by
    linarith only [hx, cool_slope y, m.slope_big, m.fee_pos])

variable {d : MI (s.Tag σ)}

/-- A lower bound also allowing unbounded marker prices if their
counts are exact. -/
theorem quote_lower (k : Year.Rank) (u v : ℝ) (n c b h l : ℕ)
    (hn : n ≤ d.size) (hc : c ≤ s.count rich d) (hb : b ≤ s.count s.solo d)
    (hh : h = s.count (s.mark drive) d ∨ (cool y ≤ u ∧ h ≤ s.count (s.mark drive) d))
    (hl : l = s.count drive d ∨ (cool y ≤ v ∧ l ≤ s.count drive d)) :
    slope y * n +
      c * (y.p k - 2*s.fee - slope y) + b * (y.cheap j - 2*s.fee - slope y) +
      h * (u - s.fee - slope y) + l * (v - s.fee - slope y) ≤
      s.quote y j k drive rich u v d :=
  add_le_add
    (add_le_add
      (add_le_add
        (add_le_add
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (slope_pos y).le)
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (m.rich_margin k)))
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) m.solo_margin))
      (m.reduced hh))
    (m.reduced hl)

theorem quote_base (hu : cool y ≤ u) (hv : cool y ≤ v) :
    s.base y d ≤ s.quote y j k drive rich u v d := by
  simpa only [base, Nat.cast_zero, zero_mul, add_zero] using
    m.quote_lower k u v d.size 0 0 0 0 le_rfl (Nat.zero_le (s.count rich d)) (Nat.zero_le _)
      (.inr ⟨hu, Nat.zero_le _⟩) (.inr ⟨hv, Nat.zero_le _⟩)

theorem quote_mark (hu : cool y ≤ u) (hv : cool y ≤ v)
    (hf : s.Flesh drive rich d) (hz : 0 < s.count (s.mark drive) d) :
    s.base y d + u + 23.999 * y.p k ≤ s.quote y j k drive rich u v d := by
  refine le_trans ?_ (m.quote_lower k u v d.size 24 0 1 0 le_rfl (hf.one hz) (Nat.zero_le _)
    (.inr ⟨hu,hz⟩) (.inr ⟨hv,Nat.zero_le _⟩))
  rw [base]
  linarith only [slope_p y k, m.slope_big, m.fee_pos]

theorem quote_drive (hu : cool y ≤ u) (hv : cool y ≤ v)
    (hf : s.Flesh drive rich d) (hz : 0 < s.count drive d) :
    s.base y d + v + 1.999 * y.cheap j ≤ s.quote y j k drive rich u v d := by
  refine le_trans ?_ (m.quote_lower k u v d.size 0 2 0 1 le_rfl (Nat.zero_le _) (hf.solo hz)
    (.inr ⟨hu,Nat.zero_le _⟩) (.inr ⟨hv,hz⟩))
  rw [base]
  linarith only [slope_twice y, hot_cheap y j, m.slope_big, m.fee_pos]

private theorem weighted (hf : s.Flesh drive rich d) (hk : ¬ s.Keep d) :
    6000 ≤ s.count rich d * 99 + s.count (s.mark drive) d * 1299 +
      s.count drive d * 3599 := by
  unfold Keep at hk
  rw [s.count_split m.drive_marker d] at hk
  change ¬ s.count (s.mark drive) d + s.count drive d ≤ 1 at hk
  have := hf.one
  have := hf.two
  omega

omit m [Zoom] [Request] [Design] [Forecast] in
private theorem annual {p f s c b h l e : ℝ}
    (fp : 0 < f) (fs : 100000*f ≤ s) (sp : 200000*s ≤ p)
    (he : 0 ≤ b)
    (hc : 0 ≤ c) (hh : 0 ≤ h) (hl : 0 ≤ l)
    (count : 6000 ≤ c * 99 + h * 1299 + l * 3599) :
    e + 60*p ≤ e + c*(p-2*f-s) + b + h*(13*p-f-s) + l*(36*p-f-s) := by
  have z : 0 ≤ p := by linarith only [fp,fs,sp]
  have q : 0 ≤ p*0.01 - 2*f - s := by linarith only [fp,fs,sp]
  have v : 0 ≤ p*0.01 - f - s := by linarith only [fp,q]
  linarith only [mul_le_mul_of_nonneg_right count z, he, mul_nonneg hc q,
    mul_nonneg hh v, mul_nonneg hl v]

/-- The multiple-marker budget bonus at a bid. -/
theorem quote_high (hf : s.Flesh drive rich d) (hk : ¬ s.Keep d) :
    s.base y d + 60 * y.p k ≤ s.quote y j k drive rich (13*y.p k) (36*y.p k) d := by
  refine annual m.fee_pos m.slope_big (slope_p y k)
    (mul_nonneg (Nat.cast_nonneg _) m.solo_margin)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_
  exact_mod_cast m.weighted hf hk

end Mint

/-! ## Single-call prices with markers -/

namespace Mint

variable [Logic.Theory] [RawTheory]
variable (ht : (s.single a g f).Fine)

include m r ht

theorem price_high (bid : s.Bid y k drive a g f)
    {d} (hd : d.size ≤ s.cap) (hk : ¬ s.Keep d) :
    Price (s.base y d + 60 * y.p k) ((s.single a g f).eff d) := by
  by_cases h : (s.single a g f).eff d = 0
  · rw [h]; exact Price.zero
  have hn : d ≠ 0 := fun hz => hk (hz.symm ▸ s.keep_zero)
  exact (((m.payoff ht (m.quote_bid r bid)).eff (m.upright ht)) hd hn).mono
    ((m.quote_high (r.flesh ht hd h) hk).trans (by linarith only [m.w_pos, m.fee_bound]))

theorem price_drop (bid : s.Bid y k drive a g f) :
    Price (60 * y.p k) ((s.single a g f).F - (s.single a g f).F1) := by
  rw [m.single_F1 ht, Take.F, Series.eval, ← Finset.sum_sub_distrib]
  refine Price.sum fun d hd => ?_
  split
  · rw [sub_self]; exact Price.zero
  next hk =>
    rw [sub_zero]
    exact (m.price_high r ht bid (MI.mem_cap.mp hd) hk).mono (le_add_of_nonneg_left
      (mul_nonneg (slope_pos y).le (Nat.cast_nonneg _)))

variable (wt : (s.single a g f).Warm y)

include wt

omit ht [Logic.Theory] [RawTheory] in
theorem quote_warm :
    (s.single a g f).Paid (s.quote y j k drive rich (cool y) (cool y)) := by
  apply m.quote_paid r
  · have hd : (MI.basis (σ := s.Tag Unit) (.inl ())).size ≤ s.cap := by
      rw [MI.size_basis]; exact m.cap_pos
    simpa only [single_entry, MI.size_basis, Nat.cast_one, mul_one] using
      wt.g hd (MI.basis_ne_zero _)
  · intro i; rw [ask, ite_self]; exact wt.f i

variable (ht' : (s.single a g f').Fine) (wt' : (s.single a g f').Warm y)
include ht' wt'

private theorem group {p bonus : ℝ} {A : Set s.Stamp}
    (same : ∀ i, s.stamp i ∉ A → f i = f' i)
    (delta : ∀ i, s.stamp i ∈ A → Price (p - bonus) (f i - f' i))
    {d} (hd : d.size ≤ s.cap)
    (wage : s.Flesh drive rich d → 0 < s.count A d →
      s.base y d + cool y + bonus ≤ s.quote y j k drive rich (cool y) (cool y) d) :
    Price (s.base y d + p) ((s.single a g f).eff d - (s.single a g f').eff d) := by
  by_cases h : (s.single a g f).eff d = (s.single a g f').eff d
  · rw [h, sub_self]; exact Price.zero
  have hz : 0 < s.count A d := Nat.pos_of_ne_zero fun e => h (m.eff_change ht ht' same hd e)
  have hn : d ≠ 0 := by rintro rfl; exact hz.ne (s.count_zero A).symm
  have hf : s.Flesh drive rich d := by
    by_cases hf : (s.single a g f).eff d = 0
    · exact r.flesh ht' hd (fun e => h (hf.trans e.symm))
    exact r.flesh ht hd hf
  have shift : (s.single a g f).Shift (s.single a g f')
      (s.quote y j k drive rich (cool y) (cool y)) (p - bonus - cool y) := by
    apply m.quote_shift r (by rw [sub_self]; exact Price.zero)
    intro i
    rw [ask, ite_self, add_sub_cancel]
    by_cases hi : s.stamp i ∈ A
    · exact delta i hi
    rw [same i hi, sub_self]; exact Price.zero
  have low := m.lip ht ht' (m.quote_warm r wt) (m.quote_warm r wt') shift
  exact (low.eff (m.upright ht) (m.upright ht') hd hn).mono
    (by linarith only [wage hf hz, m.w_pos, m.fee_bound])

variable {p : ℝ}
variable (delta : ∀ i, Price (p - s.ask drive (23.999*y.p k) (1.999*y.cheap j) i) (f i - f' i))
include delta

/-- Program premium, using separate prices for the two kinds of slots. -/
theorem price_program_coeff {d} (hd : d.size ≤ s.cap) :
    Price (s.base y d + p) ((s.single a g f).eff d - (s.single a g f').eff d) := by
  let u : s.Program := fun i => if s.stamp i ∈ drive then f' i else f i
  have wu : (s.single a g u).Warm y := {
    g := wt.g
    f := by
      intro i; change Price _ (if _ then _ else _)
      split
      · exact wt'.f i
      · exact wt.f i }
  have hu : (s.single a g u).Fine := {
    head := ht.head
    g_uniform := ht.g_uniform
    g_bounded := ht.g_bounded
    f_bounded := fun i => ⟨_,wu.f i⟩
    f_uniform := by
      intro i; change UniformZ _ (if _ then _ else _)
      split
      · exact ht'.f_uniform i
      · exact ht.f_uniform i }
  rw [← sub_add_sub_cancel _ ((s.single a g u).eff d)]
  apply Price.add
  · refine m.group r ht wt hu wu (fun i hi => (ite_eq_right hi).symm) ?_ hd
      (m.quote_drive le_rfl le_rfl)
    intro i hi
    simpa only [u, ask, ite_eq_left hi] using delta i
  · refine m.group r hu wu ht' wt' ?_ ?_ hd (m.quote_mark le_rfl le_rfl)
    · intro i hi
      exact ite_eq_left (by_contra fun h => hi ⟨⟨_,rfl⟩,h⟩)
    · intro i hi
      simpa only [u, ask, ite_eq_right hi.2] using delta i

theorem price_program :
    Price p ((s.single a g f).F - (s.single a g f').F) ∧
      Price p ((s.single a g f).F1 - (s.single a g f').F1) := by
  have low d (hd : d ∈ MI.cap s.cap) :
      Price p ((s.single a g f).eff d - (s.single a g f').eff d) :=
    (m.price_program_coeff r ht wt ht' wt' delta (MI.mem_cap.mp hd)).mono
      (le_add_of_nonneg_left (mul_nonneg (slope_pos y).le (Nat.cast_nonneg _)))
  constructor
  · rw [Take.F, Take.F, Series.eval, Series.eval, ← Finset.sum_sub_distrib]
    exact Price.sum low
  · rw [m.single_F1 ht, m.single_F1 ht', ← Finset.sum_sub_distrib]
    refine Price.sum fun d hd => ?_
    split
    · exact low d hd
    rw [sub_self]
    exact Price.zero

end Mint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio
