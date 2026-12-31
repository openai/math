module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloInvoiceOrder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Eval
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawTuner

/-!
# Ledger comparison theorem

A comparison guarantee for ledgers of ordinary waves. We will be
able to price differences and to erase waves, including across
different order plans and formal solves.

We package some results in `Guarantee`. This file also shows how to
obtain answers from a formal score evaluation, and applies the
comparison theorem to answers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set ZoomCalc Pen Score Raw

/-! ## Statement -/

variable [Request] [Design] [Forecast] [Press] [Chief]

section
variable [Zoom]

/-- Static estimates to determine cost of a panel (its hard seed).
Depend only on `Panel.Good`.

* A priori, never cheaper than a little below the cheap wave price.
* More generally, one can estimate price on a spacetime region
lane by lane. Muting can raise it further.
* Also on a region, we can pay for ink differences (looking
at all actual glyph reads).
-/
structure Pricing : Prop where
  cheap {p : Panel} : p.Good → p.Expensive (p.cheap - p.fee)
  cheap99 {p : Panel} : p.Good → p.Expensive (0.99 * p.cheap)
  hushed {p : Panel} {U q} : p.Good → p.Hushed U q → p.ExpensiveOn U q
  glyph {p p' : Panel} {U q} : p.Good → p.HushedDiff p' U q → p.GlyphDiff p' U q
  diff {p p' : Panel} {U q} :
    p.Good → p'.Good → p.Same p' → p.GlyphDiff p' U q → p.SeedDiff p' U q

/-- Credentials at one packet.

A firm pilot lets us compare the receipt locally, including
between different orders, in a region closed under the roll. For
recovery instead, the region need not be closed under the roll;
we pay for cleanliness instead. -/
structure Credentials : Prop where
  firm {p : Panel} {W U} : p.Valid W → p.Gated U →
    p.All (fun _ r => r.pilot.Firm W U)
  recInv {p : Panel} {W U q} : p.Valid W → p.Clean U q →
    p.All (fun _ r => (r.step W).RecInv U q W.w)

end

/-- Comparison theorem. A flexible alignment of two valid ledgers
suffices for comparison of vacuum **and optical** answers, locally
in a spacetime region wide at world width; we assume the aperture
lies over the region. See also `Answer.compare`. -/
class Guarantee : Prop where
  pricing [Zoom] : Pricing
  credentials [Zoom] : Credentials
  matchBills [Zoom] {l r : Ledger} {W U} : Align W U l r →
    W.OK → W.Wide U → W.Views U → l.Valid W → r.Valid W →
    l.bill.Match r.bill W U

variable [Zoom]
variable {U : Set K4} {W : World} {q : ℝ} {l r : Ledger}

/-! ## Consequences for entries -/

theorem Credentials.entry_firm (cred : Credentials) {e : Entry}
    (h : e.Valid W) (g : e.Gated W U) :
    e.All (fun _ r => r.pilot.Firm W U) := by
  cases e with
  | pen => exact cred.firm h g
  | guest => exact g

theorem Credentials.ledger_firm (cred : Credentials) (h : l.Valid W) :
    l.bill.Firm W univ :=
  Ledger.bill_all fun _ he => cred.entry_firm (h _ he) (h _ he).gated

section
variable [Guarantee]

namespace Panel

variable {p p' : Panel}

theorem Good.expensive (h : p.Good) : p.Expensive (p.cheap - p.fee) :=
  Guarantee.pricing.cheap h

theorem Good.expensive99 (h : p.Good) : p.Expensive (0.99 * p.cheap) :=
  Guarantee.pricing.cheap99 h

theorem Hushed.expensiveOn (h : p.Hushed U q) (g : p.Good) :
    p.ExpensiveOn U q :=
  Guarantee.pricing.hushed g h

theorem HushedDiff.glyphDiff (h : p.HushedDiff p' U q) (g : p.Good) :
    p.GlyphDiff p' U q :=
  Guarantee.pricing.glyph g h

theorem GlyphDiff.seedDiff (h : p.GlyphDiff p' U q)
    (g : p.Good) (g' : p'.Good) (s : p.Same p') :
    p.SeedDiff p' U q :=
  Guarantee.pricing.diff g g' s h

theorem HushedDiff.seedDiff (h : p.HushedDiff p' U q)
    (g : p.Good) (g' : p'.Good) (s : p.Same p') :
    p.SeedDiff p' U q :=
  (h.glyphDiff g).seedDiff g g' s

theorem Valid.firm (h : p.Valid W) (g : p.Gated U) :
    p.All (fun _ r => r.pilot.Firm W U) :=
  Guarantee.credentials.firm h g

theorem Valid.recInv (h : p.Valid W) (c : p.Clean U q) :
    p.All (fun _ r => (r.step W).RecInv U q W.w) :=
  Guarantee.credentials.recInv h c

end Panel

theorem Entry.Valid.firm {e : Entry} (h : e.Valid W) (g : e.Gated W U) :
    e.All (fun _ r => r.pilot.Firm W U) :=
  Guarantee.credentials.entry_firm h g

theorem Entry.Valid.recInv {e : Entry} (h : e.Valid W) (c : e.Clean W U q) :
    e.All (fun _ r => (r.step W).RecInv U q W.w) := by
  cases e with
  | pen => exact Panel.Valid.recInv h c
  | guest => exact c

theorem Ledger.Valid.firm (h : l.Valid W) : l.bill.Firm W univ :=
  Guarantee.credentials.ledger_firm h

theorem Align.matchBills (h : Align W U l r)
    (hw : W.OK) (hu : W.Wide U) (hv : W.Views U)
    (hl : l.Valid W) (hr : r.Valid W) :
    l.bill.Match r.bill W U :=
  Guarantee.matchBills h hw hu hv hl hr

end

/-! ## Comparing answers -/

/-- Differences of densities, with and without the bare part removed. -/
structure DensityDifference (W : World) (U : Set K4) (q : ℝ) (g F g' F' : MF) : Prop where
  vac :
    PriceOn U (min W.e (q + W.gain)) ((F - E W.Λ g) - (F' - E W.Λ g'))
  density :
    PriceOn U (min W.e (q - 10000 * W.w)) (F - F')

/-- Differences of densities and Hamiltonians. -/
structure Difference (W : World) (U : Set K4) (q : ℝ)
    (g F : MF) (H : OH) (g' F' : MF) (H' : OH) : Prop
    extends DensityDifference W U q g F g' F' where
  opt :
    PriceOn W.Ω (min W.e (q + W.gain)) ((H - Q g) - (H' - Q g'))
  action :
    PriceOn W.Ω (min W.e (q - 10000 * W.w)) (H - H')

namespace Answer

variable {g F g' F' : MF} {H H' : OH}

theorem bare [RawTune] (hw : W.OK) (patch : ∀ x, Patch W.w g x) :
    Answer [] W g (E W.Λ g) (Q g) :=
  ⟨hw, by simp [Ledger.Valid], patch, by
    rw [Ledger.bill_nil, Bill.layer_base]
    exact bare_exact fun x _ => ⟨_, patch x⟩⟩

variable (h : Answer l W g F H) (k : Answer r W g' F' H')

include h

theorem background (x) : Logic.Background W.w (g x) where
  symmetric := (h.patch x).symm _ mem_disc_self
  price := (h.patch x).price _ mem_disc_self
  negative := by simpa only [KC.neg_re, neg_pos] using (h.patch x).pos
  lower := by simpa only [KC.neg_re, neg_neg] using (h.patch x).low.neg

omit h [Request] [Design] [Forecast] [Press] [Chief] in
private theorem restore {X Y : Type} [Prices Y] [AddCommGroup Y] [PriceGroup Y]
    {S : Set X} {A B a b : X → Y} (hw : W.OK)
    (rem : PriceOn S (min W.e (q + W.gain)) ((A - a) - (B - b)))
    (base : PriceOn S (q - 10000 * W.w) (a - b)) :
    PriceOn S (min W.e (q - 10000 * W.w)) (A - B) := by
  rw [sub_sub_sub_comm] at rem
  rw [← sub_add_cancel (A - B) (a - b)]
  exact (rem.mono (min_le_min_left _ (by linarith only [hw.pos, hw.gain_pos]))).add
    (base.mono (min_le_right ..))

variable [RawTheory]

section
include k

theorem difference_vac (hu : W.Wide U) (m : l.bill.VacMatch r.bill W U)
    (hd : PriceOn U q (g - g')) :
    DensityDifference W U q g F g' F' := by
  have d := m h.layer k.layer hd
  exact ⟨d, restore h.ok d fun x hx =>
    E_sub (h.patch x) (k.patch x) h.ok.lambda (hd.subset (hu x hx))⟩

theorem difference (hu : W.Wide U) (hv : W.Views U) (m : l.bill.Match r.bill W U)
    (hd : PriceOn U q (g - g')) :
    Difference W U q g F H g' F' H' := by
  have d := m.light h.layer k.layer hd
  refine ⟨h.difference_vac k hu m.lip hd, d, restore h.ok d fun z hz => ?_⟩
  have e := Q_price_sub h.ok.pos.le (h.background _) (k.background _)
    (z := z) (h.ok.momentum z hz) (hd _ (hv hz))
  exact e.mono (by linarith only [h.ok.pos])

end

variable [Guarantee]

section
include k

/-- Main comparison of answers by aligning ledgers. -/
theorem compare (hu : W.Wide U) (hv : W.Views U) (m : Align W U l r)
    (hd : PriceOn U q (g - g')) :
    Difference W U q g F H g' F' H' :=
  h.difference k hu hv (m.matchBills h.ok hu hv h.valid k.valid) hd

/-- Agreement (to world threshold) for metrics sufficiently close. -/
theorem agree (hu : W.Wide U) (hv : W.Views U) (m : Align W U l r)
    (hd : PriceOn U (W.e + 10000 * W.w) (g - g')) :
    PriceOn U W.e (F - F') ∧ PriceOn W.Ω W.e (H - H') := by
  have d := h.compare k hu hv m hd
  simpa only [add_sub_cancel_right, min_self] using And.intro d.density d.action

theorem agree_of_eq (hu : W.Wide U) (hv : W.Views U) (m : Align W U l r)
    (e : g = g') :
    PriceOn U W.e (F - F') ∧ PriceOn W.Ω W.e (H - H') :=
  h.agree k hu hv m (by rw [e, sub_self]; exact .zero)

theorem compare_loc {p} (hu : W.Wide U) (hp : p ≤ W.e) (m : Align (W.loc U p) U l r)
    (hd : PriceOn U q (g - g')) :
    Difference (W.loc U p) U q g F H g' F' H' :=
  (h.loc hu hp).compare (k.loc hu hp) hu (W.loc_views ..) m hd

theorem compare_dark {p} (hu : W.Wide U) (hp : p ≤ W.e) (m : Align (W.dark p) U l r)
    (hd : PriceOn U q (g - g')) :
    DensityDifference (W.dark p) U q g F g' F' :=
  ((h.dark hp).compare (k.dark hp) hu (W.dark_views ..) m hd).toDensityDifference

end

/-- Global comparison on the same ledger, if visible. -/
theorem self (k : Answer l W g' F' H') (v : l.Visible W)
    (hd : Price q (g - g')) :
    Difference W univ q g F H g' F' H' :=
  h.compare k W.wide_univ W.views_univ (.univ h.valid (.inl v))
    (priceOn_of_price hd)

/-- Global vacuum comparison on the same ledger (unconditional). -/
theorem self_vac (k : Answer l W g' F' H') (hd : Price q (g - g')) :
    DensityDifference W univ q g F g' F' :=
  h.difference_vac k W.wide_univ (.refl h.ok W.wide_univ h.valid.firm)
    (priceOn_of_price hd)

variable [RawTune]

/-- Compare with the empty ledger: estimate deviation from bare
operators where one can skip every entry. -/
theorem absolute (hu : W.Wide U) (hv : W.Views U) (s : ∀ e ∈ l, Entry.Skip W U e) :
    PriceOn U W.e (F - E W.Λ g) ∧ PriceOn W.Ω W.e (H - Q g) :=
  h.agree_of_eq (.bare h.ok h.patch) hu hv (.delete s) rfl

/-- Estimate unconditionally if all entries are expensive. -/
theorem expensive (hq : q ≤ W.e) (s : ∀ e ∈ l, e.Expensive q) :
    Price q (F - E W.Λ g) ∧ PriceOn W.Ω q (H - Q g) := by
  have x := (h.changeE hq).absolute W.wide_univ W.views_univ
    (fun _ he => .expensive (s _ he))
  exact ⟨priceOn_univ.mp x.1, x.2⟩

end Answer

/-! ## Answers from an audit -/

namespace Order.Valid

variable [RawTheory]
variable {σ : Type} [Finite σ]
variable {p : Crown.Plan} {o : Order p}
variable {s : Score p.tune} {k : Score.Ink p.tune σ} {m : ℕ}
variable (h : o.Valid W) (a : s.Audit k m o.receipts W)
include h a

theorem answer_take {u} (hu : p.FullCut u) (θ) :
    Answer (o.take u θ) W
      (s.metric k m (p.tune.cut u) θ)
      (s.eff k m (p.tune.cut u) θ)
      (s.action k m (p.tune.cut u) θ) := by
  have low := Tune.cut_lower hu.1
  exact ⟨a.ok, h.take _ _, a.patch low _, by rw [← h.stable.bill hu]; exact a.layer low θ⟩

theorem answer_bare (θ) :
    Answer (o.ledger θ) W
      (s.metric k m (p.tune.cut p.bare) θ)
      (s.eff k m (p.tune.cut p.bare) θ)
      (s.action k m (p.tune.cut p.bare) θ) := by
  rw [← take_bare]
  exact h.answer_take a p.bare_bare θ

theorem answer (hn : ¬p.rings) (θ) :
    Answer (o.ledger θ) W (k.base m) (s.eff k m univ θ) (s.action k m univ θ) := by
  have d := h.answer_bare a θ
  rwa [p.bare_univ hn, Tune.cut_univ, a.terminal] at d

end Order.Valid

namespace Order

variable {p : Crown.Plan} {o : Order p}

/-- Lighting all receipts by ledger visibility (including any
guest) plus a check for tone receipts. -/
theorem Valid.lit (v : o.Valid W) (hw : W.OK) {θ} (bare : (o.ledger θ).Visible W)
    (tone : ∀ h j, (o.tone h j θ).pilot.Lit W) (a) :
    (o.receipts a θ).pilot.Lit W := by
  cases a using p.noteCases with
  | pen i =>
    have vis := bare _ (mem_ledger.mpr (.inl ⟨i, rfl⟩))
    exact o.receipts_pen_test ((v.panel ..).lit hw vis) _
  | guest h =>
    rw [receipts_guest]
    exact bare _ (mem_ledger.mpr (.inr ⟨h, rfl⟩))
  | tone =>
    rw [receipts_tone]
    exact tone _ _

end Order

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice
