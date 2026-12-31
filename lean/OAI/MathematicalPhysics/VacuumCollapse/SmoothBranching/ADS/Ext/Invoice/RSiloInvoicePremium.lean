module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.RSiloInvoiceGuarantee
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BPeelDirty

/-!
# Erasing expensive waves and comparison

Here we:

* Learn how to put a block of expensive notes around a bill.
* Show how to skip them even in local comparisons.
* Prove ledger comparison (from single-packet credentials).
* Give the recovery theorem for ledgers: divergence gain.
* Prove premium criteria for peeling, including after cuts.

The key point: a globally expensive receipt, with compatible inner
branches, gives a high price for its response even **without** a
global price for the density. This helps locally: the step already
comes with the price on that response, so recovery or inversion
can be cheap or even automatic. See also `Peel.DirtyTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set ZoomCalc Pen Score Raw

variable [Zoom]
variable {W : World} {p q : ℝ} {U : Set K4}
variable {b b' c : Bill} {n : ℕ}
variable {r : Receipt (Fin n)} {f : Clock (Fin n) → Bill}

/-! ## Expensive wrappers -/

/-- Receipt is firm, with expensive seed. -/
structure Toll (W : World) (p : ℝ) {n} (r : Receipt (Fin n)) : Prop where
  firm : r.pilot.Firm W univ
  seed : Price p r.seed

/-- Wrap a fixed bill with any number of expensive receipts.
The bill is constant but the added subtree can depend on all
the new clocks. -/
inductive Wrap (W : World) (p : ℝ) (c : Bill) : Bill → Prop
  | start : Wrap W p c c
  | push {n : ℕ} {r : Receipt (Fin n)} {f : Clock (Fin n) → Bill} : Toll W p r → (∀ z, Wrap W p c (f z)) →
      Wrap W p c (.push n r f)

section
variable [RawTheory]

/-- Do comparisons through the toll, by reducing the world
threshold. Can skip the receipt in the reduced world. -/
theorem Toll.skippable (h : Toll W p r) (hw : W.OK) :
    r.Skippable (W.changeE p) univ :=
  Receipt.skippable (hw.changeE p) W.wide_univ h.firm (priceOn_of_price h.seed)

variable [SkipTheory]

/-- A wrapper maintains global comparisons. In particular we can
compare two arbitrary wrappers as long as the core is comparable
with itself. -/
theorem Wrap.vac (h : Wrap W p c b) (hw : W.OK)
    (hc : c.VacMatch b' (W.changeE p) univ) :
    b.VacMatch b' (W.changeE p) univ := by
  induction h with
  | start => exact hc
  | push hr _ ih => exact .skip (hr.skippable hw) ih

theorem Wrap.opt [Avg.PassageTheory] (h : Wrap W p c b) (hw : W.OK)
    (hc : c.Match b' (W.changeE p) univ) :
    b.Match b' (W.changeE p) univ := by
  induction h with
  | start => exact hc
  | push hr _ ih => exact .skip (hw.changeE p) W.views_univ (hr.skippable hw) ih

/-- When wrapping, each new receipt is costly — even when
the inner wrappers depend on the outer clocks.
Compare the inner wrappers through the toll. -/
theorem Toll.costly (hr : Toll W p r) (hf : ∀ z, Wrap W p c (f z))
    (hw : W.OK) (hp : p ≤ W.e) (firm : c.Firm W univ) :
    r.Costly W p (fun z => (f z).layer W) where
  firm := hr.firm
  seed := hr.seed
  lip z z' := by
    have k := W.refines_changeE hp
    have m := Bill.VacMatch.refl (hw.changeE p) W.wide_univ (firm.weaken k)
    have n := (hf z).vac hw ((hf z').vac hw m).symm
    exact Layer.Lip.smaller n ((f z).weaken k) ((f z').weaken k)

theorem Toll.premium [Avg.PassageTheory] (hr : Toll W p r)
    (hf : ∀ z, Wrap W p c (f z))
    (hw : W.OK) (hp : p ≤ W.e) (firm : c.Firm W univ)
    (lit : c.Lit W) :
    r.Premium W p (fun z => (f z).layer W) where
  toCostly := hr.costly hf hw hp firm
  light z z' := by
    have k := W.refines_changeE hp
    have lit' : c.Lit (W.changeE p) := lit
    have m := Bill.Match.refl (hw.changeE p) W.wide_univ W.views_univ
      (firm.weaken k) lit'
    have n := (hf z).opt hw ((hf z').opt hw m).symm
    exact n.light.smaller ((f z).weaken k) ((f z').weaken k)

/-- When wrapping at a sufficiently high price, the recovery
criterion propagates, even if none of the new receipts is clean. -/
theorem Wrap.purified (h : Wrap W (q + 10^6 * W.w) c b)
    (hw : W.OK) (hq : q + 10^6 * W.w ≤ W.e)
    (firm : c.Firm W univ) (hc : c.Purified W U q) :
    b.Purified W U q := by
  induction h with
  | start => exact hc
  | push hr hf ih =>
    rw [Bill.purified_push]
    exact ⟨.inr ⟨hq, hr.costly hf hw hq firm⟩, ih⟩

variable [Avg.PassageTheory] [Peel.DirtyTheory]

/-! ### Erasure in local comparisons -/

/-- Skip a globally costly receipt even locally.

We can strengthen the vacuum clause in its step: require a high
price on the wave. Indeed we have this at every use in the layer
with these inner branches. So the inversion estimate for skipping
the step becomes entirely trivial. -/
theorem skip_costly (hr : r.Costly W W.e (fun z => (f z).layer W))
    (hw : W.OK) (hu : W.Wide U) (hv : W.Views U)
    (h : ∀ z, (f z).Match b W U) :
    (Bill.push n r f).Match b W U := by
  let s : Step (Fin n) := { r.step W with
    vac := fun g Y B => r.Vac W g Y B ∧ Price (W.e - W.w) Y }
  have sub : (Bill.push n r f).layer W ≤ more s (fun z => (f z).layer W) := by
    rw [Bill.layer_push]
    rintro _ _ _ ⟨Y, A, J, pass⟩
    exact ⟨Y, A, J, { pass with
      vac := ⟨pass.vac, (hr.price_wave hw le_rfl pass).1⟩ }⟩
  have hs : s.LipSkip W.Λ U W.e W.gain W.w :=
    Step.lipSkip_of_small hw.gain_pos hw.lt (fun _ hx => ⟨hu _ hx, hw.lambda⟩)
      (fun _ _ _ v => r.small hw U v.1)
      (fun _ _ _ _ v ht _ _ => priceOn_of_price (v.2.mono (by gcongr)))
  have ht : s.LightSkip U W.Ω Q W.e W.gain :=
    fun _ _ _ _ _ _ v => r.lightSkip hw hv v.1
  constructor
  · exact Layer.Lip.smaller (lip_more_skip hs (fun z => (h z).lip)) sub le_rfl
  · exact Layer.Light.smaller
      (light_more_skip ht (fun z => (h z).light) hs (fun z => (h z).lip))
      sub le_rfl

/-- Any expensive wrapper preserves local comparison,
even on regions too narrow for the pilot. -/
theorem Wrap.erase (h : Wrap W W.e c b)
    (hw : W.OK) (hu : W.Wide U) (hv : W.Views U)
    (firm : c.Firm W univ) (hc : c.Match b' W U) :
    b.Match b' W U := by
  induction h with
  | start => exact hc
  | push hr hf ih => exact skip_costly (hr.costly hf hw le_rfl firm) hw hu hv ih

end

/-! ## Wrapping and skipping whole packets -/

variable [Request] [Design] [Forecast] [Press] [Chief]

namespace Entry

variable {d d' : Entry}

/-- Propagate through receipts of one packet. -/
theorem All.pushInduction {P : Bill.Test} (h : d.All P)
    {motive : Bill → Prop} (start : motive b)
    (step : ∀ {i : ℕ} {s : Receipt (Fin i)} {g : Clock (Fin i) → Bill},
      P s → (∀ z, motive (g z)) → motive (.push i s g)) :
    motive (d.push b) := by
  cases d with
  | pen x =>
    change x.All P at h
    exact step h.tile fun _ => step (h.mask _) fun _ => step (h.hard ..) fun _ => start
  | guest => exact step h fun _ => start

theorem All.imp₂ {P P' R : Bill.Test} (h : d.All P) (k : d.All P')
    (m : ∀ ⦃i⦄ ⦃s : Receipt (Fin i)⦄, P s → P' s → R s) :
    d.All R := by
  cases d with
  | pen x =>
    change x.All P at h
    change x.All P' at k
    exact ⟨m h.tile k.tile, fun _ => m (h.mask _) (k.mask _), fun _ _ => m (h.hard ..) (k.hard ..)⟩
  | guest => exact m h k

theorem Expensive.toll (h : d.Expensive p) (cred : Credentials) (v : d.Valid W) :
    d.All (fun _ s => Toll W p s) :=
  (cred.entry_firm v v.gated).imp₂ h.all
    (fun _ _ firm price => ⟨firm, fun _ => price _ (mem_univ _)⟩)

theorem Expensive.wrap (h : d.Expensive p) (cred : Credentials) (v : d.Valid W) :
    Wrap W p b (d.push b) :=
  (h.toll cred v).pushInduction .start (fun hs => .push hs)

variable [RawTheory] [Avg.PassageTheory]

/-- Pair two packets. Propagate the comparison at each note. -/
theorem Pair.propagate (h : Entry.Pair W U d d')
    (cred : Credentials) (v : d.Valid W)
    (hw : W.OK) (hu : W.Wide U) (hv : W.Views U)
    (m : b.Match b' W U) :
    (d.push b).Match (d'.push b') W U := by
  cases h with
  | @pen x x' h =>
    have firm := cred.firm v h.gated
    have lit := Panel.Valid.lit v hw h.visible
    have tile : x.tile.Match x'.tile W U :=
      Receipt.match_of_pilot hw hu hv firm.tile lit.tile h.pilots.tile
        (by change Above _ _ ((0 : MP _) - 0); rw [sub_self]; exact .zero)
    have mask (t) : (x.mask t).Match (x'.mask t) W U :=
      Receipt.match_of_pilot hw hu hv (firm.mask t) (lit.mask t) (congrFun h.pilots.mask t)
        (by change Above _ _ ((0 : MP _) - 0); rw [sub_self]; exact .zero)
    have hard (t a) : (x.hard t a).Match (x'.hard t a) W U :=
      Receipt.match_of_pilot hw hu hv (firm.hard t a) (lit.hard t a)
        (congrFun (congrFun h.pilots.hard t) a) (h.diff t a)
    exact .push tile fun _ => .push (mask _) fun _ => .push (hard ..) fun _ => m
  | guest firm lit e price =>
    refine .push ⟨Receipt.vacMatch_of_pilot hw hu firm e price, ?_⟩ fun _ => m
    rcases lit with l|l
    · exact Receipt.optMatch_of_pilot hw hv l e
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z hz
      rw [l] at hz
      exact hz.elim
  | matched pair => exact .push pair fun _ => m

variable [SkipTheory] [Peel.DirtyTheory]

theorem Skip.propagate (h : Entry.Skip W U d)
    (cred : Credentials) (v : d.Valid W)
    (hw : W.OK) (hu : W.Wide U) (hv : W.Views U)
    (firm : b.Firm W univ) (m : b.Match b' W U) :
    (d.push b).Match b' W U := by
  cases h with
  | expensive e => exact (e.wrap cred v).erase hw hu hv firm m
  | gated g e =>
    have skip : d.All (fun _ s => s.Skippable W U) :=
      (cred.entry_firm v g).imp₂ e.all fun _ _ => Receipt.skippable hw hu
    exact skip.pushInduction (motive := fun z => z.Match b' W U)
      m (fun hs => .skip hw hv hs)
  | guest skip => exact .skip hw hv skip fun _ => m

end Entry

/-! ## Main comparison -/

variable [RawTheory] [SkipTheory]

theorem Align.propagate [Avg.PassageTheory] [Peel.DirtyTheory]
    (cred : Credentials) {l l' : Ledger} (h : Align W U l l')
    (hw : W.OK) (hu : W.Wide U) (hv : W.Views U)
    (v : l.Valid W) (v' : l'.Valid W) :
    l.bill.Match l'.bill W U := by
  induction h with
  | nil => exact .base
  | append_left _ skip ih =>
    obtain ⟨v, s⟩ := Ledger.valid_append.mp v
    rw [Ledger.bill_append]
    exact skip.propagate cred (s _ (by simp)) hw hu hv (cred.ledger_firm v) (ih v v')
  | append_right _ skip ih =>
    obtain ⟨v', s⟩ := Ledger.valid_append.mp v'
    rw [Ledger.bill_append]
    exact (skip.propagate cred (s _ (by simp)) hw hu hv
      (cred.ledger_firm v') (ih v v').symm).symm
  | append_pair _ e ih =>
    obtain ⟨v, s⟩ := Ledger.valid_append.mp v
    obtain ⟨v', s'⟩ := Ledger.valid_append.mp v'
    rw [Ledger.bill_append, Ledger.bill_append]
    rcases e with pair|pair
    · exact pair.propagate cred (s _ (by simp)) hw hu hv (ih v v')
    · exact (pair.propagate cred (s' _ (by simp)) hw hu hv (ih v v').symm).symm

/-! ## Recovery -/

variable [Guarantee]

theorem Entry.Pure.purified {d : Entry} (h : d.Pure W U q)
    (v : d.Valid W) (hw : W.OK)
    (firm : b.Firm W univ) (pur : b.Purified W U q) :
    (d.push b).Purified W U q := by
  rcases h with clean | ⟨hq, exp⟩
  · apply (v.recInv clean).pushInduction pur
    intro _ _ _ inv inner
    rw [Bill.purified_push]
    exact ⟨.inl inv, inner⟩
  · exact (exp.wrap Guarantee.credentials v).purified hw hq firm pur

variable {l : Ledger}

/-- Recovery criterion: combine clean and expensive packets. -/
theorem Ledger.Pure.purified (h : l.Pure W U q)
    (v : l.Valid W) (hw : W.OK) :
    l.bill.Purified W U q := by
  induction l using List.reverseRecOn with
  | nil => rw [bill_nil]; exact Bill.purified_base
  | append_singleton l d ih =>
    obtain ⟨h, s⟩ := pure_append.mp h
    obtain ⟨v, t⟩ := valid_append.mp v
    rw [bill_append]
    exact (s d (by simp)).purified (t d (by simp)) hw v.firm (ih h v)

theorem Answer.div [Peel.DirtyTheory] {g F : MF} {H : OH}
    (h : Answer l W g F H) (pur : l.Pure W U q) (hq : q ≤ W.e)
    (hp : PriceOn U p F) :
    PriceOn U (min q (p + W.gain)) (Raw.div g F) :=
  (pur.purified h.valid h.ok).recovers h.ok hq h.layer hp

/-! ## Through tone packets -/

omit [RawTheory] [SkipTheory] [Request] [Design] [Forecast] [Press] [Chief] [Guarantee] in
/-- Reason across a suffix of notes. -/
private theorem suffixInduction {t : Tune} {rs : Receipts t} {u v}
    (hu : IsLowerSet u) (hv : IsLowerSet v) (sub : u ⊆ v)
    {P : Bill → Prop} (start : ∀ θ, P (rs.bill u θ))
    (step : ∀ a ∉ u, ∀ θ, ∀ g : Clock (t.key a) → Bill, (∀ z, P (g z)) →
      P (.push _ (rs a θ) g))
    (θ) :
    P (rs.bill v θ) := by
  induction v, hv, sub using Peel.inductionFrom hu generalizing θ with
  | base => exact start θ
  | step a ha ih =>
    rw [Receipts.bill_Iic]
    exact step a (fun h => lt_irrefl a (ha h)) θ _ fun _ => ih _

namespace Order

variable {t : Crown.Plan} {o : Order t} {s : Set t.tune.Packet}

omit [RawTheory] [SkipTheory] [Guarantee] in
theorem ledger_pure {θ} (pens : ∀ i, Entry.Pure (.pen (o.panel i θ)) W U q)
    (guest : ∀ h, Entry.Pure (.guest _ (o.guest h)) W U q) :
    (o.ledger θ).Pure W U q := by
  intro e he
  rcases mem_ledger.mp he with ⟨i, rfl⟩ | ⟨h, rfl⟩
  · exact pens i
  · exact guest h

omit [RawTheory] [SkipTheory] [Guarantee] [Press] [Chief] in
theorem ledger_visible {θ} (pens : ∀ i, (o.panel i θ).Visible W)
    (guest : ∀ h, (o.guest h).pilot.Lit W) :
    (o.ledger θ).Visible W := by
  intro e he
  rcases mem_ledger.mp he with ⟨i, rfl⟩ | ⟨h, rfl⟩
  · exact pens i
  · exact guest h

/-- Recovery of final bill (through tones). -/
theorem Valid.purified (v : o.Valid W) (hw : W.OK)
    (pur : ∀ θ, (o.ledger θ).Pure W U q)
    (tone : ∀ h j θ, ((o.tone h j θ).step W).RecInv U q W.w)
    (θ) :
    (o.receipts.bill univ θ).Purified W U q := by
  refine suffixInduction (Tune.cut_lower t.lower_bare) isLowerSet_univ (subset_univ _)
    (P := Bill.Purified W U q) ?_ ?_ θ
  · intro θ'
    rw [v.stable.bill_bare]
    exact (pur θ').purified (v.ledger _) hw
  · intro a ha θ' g ih
    rw [Bill.purified_push]
    refine ⟨.inl ?_, ih⟩
    cases a using t.noteCases with
    | pen i => exact (ha (t.pen_bare i)).elim
    | guest h => exact (ha (t.guest_bare h)).elim
    | tone => rw [receipts_tone]; exact tone _ _ _

/-! ### Premium for peeling a suffix -/

/-- Checkable price conditions for peeling the suffix after
a bare cut.

* Entries before the cut are independent of all clocks.
* Those afterwards are expensive.
* Those before the cut have visibility.
* The same firm, expensive checks extend to tones.
-/
structure CanPeel (o : Order t) (W : World) (s : Set t.tune.Packet) (p : ℝ) : Prop where
  constant : o.Constant s
  visible (θ) : (o.take s θ).Visible W
  pens (i : t.Leaf) : i.seat.packet ∉ s → ∀ θ, (o.panel i θ).Expensive p
  guest (h) : (t.guestSeat h).packet ∉ s → Price p (o.guest h).seed
  tone_firm (h j θ) : (o.tone h j θ).pilot.Firm W univ
  tone_price (h j θ) : Price p (o.tone h j θ).seed

omit [RawTheory] [SkipTheory] in
private theorem CanPeel.toll (pay : o.CanPeel W s p) (v : o.Valid W)
    {a} (ha : a ∉ t.tune.cut s) (θ) :
    Toll W p (o.receipts a θ) := by
  cases a using t.noteCases with
  | pen i =>
    have exp : Entry.Expensive (.pen (o.panel i θ)) p := pay.pens i ha _
    exact o.receipts_pen_test (exp.toll Guarantee.credentials (v.panel ..)) _
  | guest h => rw [receipts_guest]; exact ⟨v.guest h, pay.guest h ha⟩
  | tone => rw [receipts_tone]; exact ⟨pay.tone_firm _ _ _, pay.tone_price _ _ _⟩

omit [RawTheory] [SkipTheory] [Guarantee] [Press] [Chief] in
theorem take_visible {θ} (v : (o.ledger θ).Visible W) (s) : (o.take s θ).Visible W :=
  fun _ h => v _ (take_subset h)

omit [RawTheory] [SkipTheory] in
private theorem CanPeel.wrap (pay : o.CanPeel W s p) (v : o.Valid W) (hs : t.FullCut s)
    {u} (hu : IsLowerSet u) (sub : t.tune.cut s ⊆ u) (θ θ') :
    Wrap W p (o.take s θ).bill (o.receipts.bill u θ') := by
  refine suffixInduction (Tune.cut_lower hs.1) hu sub ?_
    (fun _ ha z _ => .push (pay.toll v ha z)) θ'
  intro z
  rw [v.stable.bill hs, pay.constant.take z θ]
  exact .start

/-- After the cut, every receipt has premium, with actual
inner bills as the family on which this note acts. -/
theorem Valid.premium [Avg.PassageTheory] (v : o.Valid W) (hw : W.OK)
    (hp : p ≤ W.e) (hs : t.FullCut s) (pay : o.CanPeel W s p)
    {a} (ha : a ∉ t.tune.cut s) (θ) :
    (o.receipts a θ).Premium W p (o.receipts.previous W a θ) := by
  have sub : t.tune.cut s ⊆ Iio a :=
    fun x hx => lt_of_not_ge (fun h : a ≤ x => ha (Tune.cut_lower hs.1 h hx))
  exact (pay.toll v ha θ).premium
    (fun _ => pay.wrap v hs (isLowerSet_Iio _) sub θ _) hw hp
    (v.take s θ).firm ((v.take s θ).lit hw (pay.visible θ))

end Order

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice
