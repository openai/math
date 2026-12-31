module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.CampaignEraseLease
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Next
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Mix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderFan
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Funding the sessions

ADS dann. Here we establish the inexpensive trial claims
of `Part` and build a variety of other trial sessions for use
in the proof of `Lease`. These are vertical estimates informed
by the earlier stage payments. The prices for our cheap trials
serve also to freeze them to the required accuracy for later
horizontal comparisons. We also prepare some of the allowances,
accounting, and the policy casework for those comparisons.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Erase

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

section
open ZoomCalc Silo Stage

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
variable [T.Glide.Early] [AlmanacTables] [Script]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

local notation "y" => nowTicket.slip
local notation "z" => nextTicket.slip
local notation "a" => Scenario.hall

namespace EraRates

theorem x_step : (z).x = (y).f := by
  let := Scenario.calendar
  exact (Calendar.f_eq 0).symm

theorem prices : (z).dialPrices = (y).nextDialPrices := by
  refine Slip.dialPrices_step _ _ ?_ rfl rfl x_step
  let := Scenario.calendar
  have h : (z).age.val = min ((y).age.val + 1) 31 :=
    (Calendar.run (le_refl 0)).age_next
  omega

theorem dial_step : (z).dial = (y).nextDial :=
  congrArg _ prices

omit [Bell] [T.Glide.Early] [AlmanacTables] in
theorem lambda : Price 0 (a).lam := by
  let := Scenario.calendar
  have h : (a).Coins Calendar.dw := arenaK_coins _ _
  exact h.lam.price.mono (mul_nonneg (mul_nonneg Calendar.dw_nonneg (Nat.cast_nonneg _))
    (by norm_num))

theorem berth_eq : berth = 2.15 * (z).dialPrices.δ := by
  rw [prices]
  rfl

/-- Cheap trials close enough for high tolerance relative to next year's nom. -/
theorem cheap_slack : (z).x * (z).page.v 225 ≤ (y).year.cheap 0 / 3 := by
  rw [x_step]
  let := Scenario.calendar
  change (Calendar.slip 0).f * (Calendar.slip 1).page.v 225 ≤ (Calendar.slip 0).year.cheap 0 / 3
  eprice [(Calendar.slip 0).pos]

private theorem min_mix : (y).year.cheap 0 / 3 ≤ 3 * (y).year.P 31 := by
  generalize (31 : Year.Rank) = j
  generalize (y).year = s
  unfold Year.cheap Year.P Year.p
  have h : 0 ≤ s.f * s.menu.v 234.5 := by eprice [s.pos]
  have k : 1 ≤ (10^32 : ℝ)^j.val := one_le_pow₀ (by norm_num)
  rw [show (0 : Year.Rank).val = 0 from rfl, pow_zero]
  linarith only [h, mul_le_mul_of_nonneg_left k h]

omit [T.Glide.Early] in
theorem toll_pos : 0 < (z).year.tol := by eprice [(z).pos]

theorem cheap_width : (y).x * c 160 ≤ (z).year.B0 := by
  change _ ≤ (z).x * c 100
  rw [x_step]
  eprice [(y).pos]

theorem warm_size :
    6 * (y).nextDial.W ≤ 10000 * ((y).X ^ 10)⁻¹ := by
  have xval : ExactPrice (-(y).x) (y).X := ExactPrice.mon _
  have xpos : 0 < (y).X := mon_pos _
  ezprice +sign [(y).nextScale.W, (y).nextW_price, xval, xpos, (y).pos]

omit [T.Glide.Early] in
theorem slack_toll : (z).year.tol ≤ (z).x * (z).page.v 225 := by
  eprice [(z).pos]

theorem toll_warm : (y).f ≤ (z).year.tol := by
  rw [← x_step]
  eprice [(z).pos]

end EraRates

open EraRates

variable [Cast] [Hand]

variable [TrayBed]

theorem cheap_mix [MixBed] [Warden.Mix] [RawTheory] :
    Cheap MixBed.g where
  symm := Warden.Mix.paid.symm
  width := Warden.Mix.paid.width.mono (by
    change (y).x * _ ≤ _
    eprice [(y).pos])
  price _ _ := by rw [sub_self]; exact .zero

variable [NomNext] [Warden.Next]

theorem cheap_close [MixBed] [Warden.Mix] {g} (h : Cheap g) (v x) :
    Price ((z).x * (z).page.v 225) (g v x - NomNext.g v x) := by
  have stage := (h.price v x).add ((Warden.Mix.price v x).mono min_mix)
  rw [sub_add_sub_cancel] at stage
  rw [← sub_sub_sub_cancel_right _ _ (TrayBed.g v x)]
  exact (stage.mono cheap_slack).sub (Warden.Next.pair v x)

theorem Cheap.primer [MixBed] [Warden.Mix] [RawTheory] {g} (h : Cheap g) (v) :
    Primer v (g v) where
  symm := h.symm v
  width := (h.width.freeze v).mono cheap_width
  price x := (cheap_close h v x).mono slack_toll

theorem primer_nom [RawTheory] (v) : Primer v (NomNext.g v) where
  symm := Warden.Next.paid.symm v
  width := (Warden.Next.paid.width.freeze v).mono
    (le_trans (by change (y).x * _ ≤ _; eprice [(y).pos]) cheap_width)
  price _ := by rw [sub_self]; exact .zero

omit [T.Glide.Early] in
theorem Primer.healthy [Warden.LowTheory] {v g} (h : Primer v g) (x) : Healthy (g x) :=
  (Warden.Next.paid.healthy v x).transfer (h.symm x) ((h.price x).high toll_pos)

theorem Primer.warm {v g} (h : Primer v g) :
    G.Warm a y (Call.tint g) := by
  intro x hx
  have eq : NomNext.g v x = (a).ann.gCart x := by
    refine Warden.Next.near v x (le_trans ?_ warm_size)
    have size := hx.2 2 (by norm_num)
    rw [map_ofNat, show (4 + 2 : K) = 6 by norm_num] at size
    exact size
  rw [← eq]
  refine Price.mono ?_ toll_warm
  rw [price_matrix_iff]
  intro i j
  change Price _ ((g x i j : KC) - (NomNext.g v x i j : KC))
  rw [← KC.ofK_sub]
  exact (price_matrix_iff.mp (h.price x) i j).ofK

/-! ## Vertical awards -/

variable [RSky.Lamp] [Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [E.Size] [G.Maker]

section Half

variable [NomNow] [MixBed] [Warden.Mix]

omit [Pen.Press] [Pen.Chief] [E.Size] [G.Maker] in
theorem Cheap.ready [RawTheory] [Warden.LowTheory] {g} (h : Cheap g) :
    (half g).Ready true where
  slow := Finset.empty_subset _
  fast := fun _ hm => hm
  empty _ := rfl
  lambda := EraRates.lambda
  healthy v := (h.primer v).healthy
  width := h.width
  coat _ hi := (Finset.notMem_empty _ hi).elim
  now no := (no.ne_empty rfl).elim
  ahead _ v := (h.primer v).price
  warm _ v := (h.primer v).warm

theorem award_half [RawTheory] [Warden.LowTheory] [Foyer.Seal] [TwoTable]
    {g} (h : Cheap g) :
    (half g).Quote id (y).time (z).year :=
  TwoTable.duo ⟨.inl rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩ rfl h.ready

end Half

/-- For auxiliary sessions we need to vary the set of cells
and whether to take full or lite. The constant bundle with full set
and full lobby is `blank`. -/
abbrev sample (v : K) (g : Cloth K) (q : Survey) (cells : Finset Year.Cell) : Bundle :=
  { blank v g with q := q, slow := cells }

omit [T.Glide.Early] [Pen.Press] [Pen.Chief] [E.Size] [G.Maker] in
theorem Primer.ready [RawTheory] [Warden.LowTheory]
    {v g q} {S} (h : Primer v g) (sub : S ⊆ cells (a).lane q) :
    (sample v g q S).Ready false where
  slow := sub
  fast := Finset.empty_subset _
  empty h := Bool.noConfusion h
  lambda := EraRates.lambda
  healthy _ := h.healthy
  width := h.width.inert
  coat _ _ := .zero ..
  now _ _ := h.price
  ahead _ _ := h.price
  warm h := Bool.noConfusion h

variable [RawTheory] [Warden.LowTheory] [Foyer.Seal] [NextTable]

theorem Primer.sample_quote {v g q S} (h : Primer v g) (sub : S ⊆ cells (a).lane q)
    (what : q = .full ∨ q = .lite) :
    (sample v g q S).Quote (fun _ => v) (y).time (z).year := by
  have form : (sample v g q S).Form (fun _ => v) ahead ahead :=
    ⟨.inr ⟨v, rfl⟩, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  rcases what with eq | eq
  · exact NextTable.annual.short form eq rfl (h.ready sub) rfl
  · exact (NextTable.lite form eq rfl (h.ready sub) rfl).2

theorem award_blank {v g} (h : Primer v g) :
    (blank v g).Quote (fun _ => v) (y).time (z).year :=
  h.sample_quote (Finset.Subset.refl _) (.inl rfl)

end

section

open ZoomCalc

/-! ## Fees -/

section

variable [Request] [Design] [Forecast]

namespace Fee

variable (z : Year)

private theorem below (i : Year.Rank) :
    100 * z.P i + 10^6 * (z.x * c 191) ≤ z.cap := by
  eprice [z.pos, i.isLt]

private theorem margin (i j : Year.Rank) (h : i.val < j.val) :
    100 * z.P i + 10^6 * (z.x * c 191) ≤ 0.99 * z.cheap j := by
  have hi : z.p i * 10^32 ≤ z.p j := by eprice [z.pos, h]
  have hw : 10^6 * (z.x * c 191) ≤ z.p i := by eprice [z.pos]
  have pos : 0 ≤ z.p i := by eprice [z.pos]
  unfold Year.cheap Year.P
  linarith only [hi, hw, pos]

theorem pure (f : Fee) :
    f.amount z + 10^6 * (z.x * c 191) ≤ z.cap := by
  cases f <;> exact below z _

private theorem nonneg : 0 ≤ 10^6 * (z.x * c 191) := by eprice [z.pos]

theorem authorized (f : Fee) : f.amount z ≤ z.cap :=
  le_trans (le_add_of_nonneg_right (nonneg z)) (f.pure z)

theorem ward_pure {j : Year.Rank} (h : 3 ≤ j.val) :
    ward.amount z + 10^6 * (z.x * c 191) ≤ 0.99 * z.cheap j :=
  margin z _ _ h

theorem ward_skip {j : Year.Rank} (h : 3 ≤ j.val) :
    ward.amount z ≤ 0.99 * z.cheap j :=
  le_trans (le_add_of_nonneg_right (nonneg z)) (ward_pure z h)

private theorem ordered {i j : Year.Rank} (h : i.val < j.val) :
    100 * z.P i ≤ 100 * z.P j := by eprice [z.pos, h]

theorem royal_max (f : Fee) : f.amount z ≤ royal.amount z := by
  cases f with
  | ward => exact ordered z (by decide)
  | royal => exact le_rfl

end Fee

theorem loss (z : Year) :
    10000 * (z.x * c 191) ≤ debit z := by eprice [z.pos]

end

open Silo Stage

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
variable [T.Glide.Early] [AlmanacTables] [Script]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

local notation "y" => nowTicket.slip
local notation "z" => nextTicket.slip
local notation "a" => Scenario.hall

abbrev target := (y).f * (y).page.v 234

namespace EraRates

private theorem target_ratio : target ≤ (z).year.f := by
  let := Scenario.calendar
  change (Calendar.slip 0).f * (Calendar.slip 0).page.v 234 ≤
    (Calendar.slip 1).f
  eprice [(Calendar.slip 0).pos]

theorem target_cheap (j : Year.Rank) :
    target ≤ 0.99 * (z).year.cheap j :=
  target_ratio.trans (by eprice [(z).pos])

theorem cushion_target : cushion ≤ target := by eprice [(y).pos]

theorem target_cap : target ≤ (z).year.cap :=
  target_ratio.trans (by eprice [(z).pos])

theorem target_fee (f : Fee) : target ≤ f.amount (z).year := by
  refine target_ratio.trans ?_
  suffices ∀ (s : Year) (j : Year.Rank), s.f ≤ 100 * s.P j from by
    cases f <;> exact this _ _
  intro s j
  eprice [s.pos]

theorem target_debit :
    target ≤ (y).year.cheap 0 / 3 - debit (z).year := by
  change _ ≤ _ - (z).x * c 192
  rw [x_step]
  eprice [(y).pos]

end EraRates

/-! ## Width and visibility -/

open Invoice Score

/-- Width we ask for main user-specified regions. -/
abbrev base := (z).x * c 90

theorem berth_base : berth ≤ base := by
  unfold base
  rw [EraRates.x_step]
  eprice [(y).pos]

section
omit [T.Glide.Early]
theorem base_deskw (Ω) : base ≤ (desk Ω).w := by
  change _ ≤ (z).x * c 191
  eprice [(z).pos]

theorem base_panel (p : Panel) (h : p.year = (z).year) : base ≤ p.w 0 := by
  change _ ≤ p.year.pen p.cell 0
  rw [h]
  refine le_trans ?_ ((z).year.width_bounds _ _).1
  eprice [(z).pos]

/-- Cashbox for an optical region, including visibility width. -/
structure Venue (Ω : Avg.Port) : Prop where
  ok : (desk Ω).OK
  wide : Avg.Wide base Ω

variable {U : Set K4} {Ω : Avg.Port}

omit [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
    [AlmanacTables] [Script] [Zoom] [Desk] [Desk.Compact] [Scenario] in
theorem cost_wide {X : Type} [Sub X] [Prices X] {S : Set X} {p q}
    (h : Avg.Wide p S) (le : p ≤ q) : Avg.Wide q S :=
  fun x hx _ k => h x hx (High.mono k le)

theorem fullBand_wide : Avg.Wide base Plate.fullBand := by
  intro x hx u hu
  have hd : High base (u.2 - x.2) := High.snd hu
  have ht : 0 ≤ base := by eprice [(z).pos]
  change ExactPrice 0 u.2
  simpa using ExactPrice.add hx (hd.mono ht)

theorem venue_of_answer [Pen.Press] [Pen.Chief] {l g F H}
    (h : Answer l (desk Ω) g F H) (wide : Avg.Wide base Ω) : Venue Ω :=
  ⟨h.ok, wide⟩

theorem deskWide (wide : Avg.Wide base U) (Ω) : (desk Ω).Wide U :=
  cost_wide wide (base_deskw _)

theorem Venue.loc (h : Venue Ω) (wide : Avg.Wide base U) (q) :
    ((desk Ω).loc U q).OK :=
  h.ok.loc (deskWide wide _) q

theorem Venue.visible (h : Venue Ω) (wide : Avg.Wide base U) (q) (p : Panel)
    (hy : p.year = (z).year) :
    p.Visible ((desk Ω).loc U q) :=
  cost_wide (World.loc_wide h.wide wide q) (base_panel p hy)

end

theorem Spacious.berth {U}
    (h : Spacious (a).ann z U) (w : Scope.Weather (a).ann z) :
    Avg.Wide berth U := by
  rw [EraRates.berth_eq]
  exact h.wide w

theorem Spacious.base {U}
    (h : Spacious (a).ann z U) (w : Scope.Weather (a).ann z) :
    Avg.Wide base U :=
  cost_wide (h.berth w) berth_base

/-! ## Accounting inputs

We collect the earlier data needed for the horizontal proof, plus the
geometric and crop-change lemmas we'll establish separately. -/

@[expose] section

open Scope E.Engine

variable [Cast] [Hand] [RSky.Lamp] [NomNow] [NomNext] [MixBed]
variable [Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [E.Size] [G.Maker]
variable [G.Office] [Radios]

local notation "o" => Radios.main
local notation "port₀" => Plate.fullBand

/-- Packet choices in an ordinary session and as the basis for an
extra guest session. -/
def cohort : Chair → Finset Year.Cell
  | .main | .idle =>
      (cells (a).lane .full).filter fun i => i.rank.val < 3 ∧ ¬Geo.isLip i
  | .side =>
      (cells (a).lane .full).filter fun i =>
        (i.rank.val < 3 ∧ ¬Geo.isLip i) ∨ i.rank.val = 4
  | .paid => cells (a).lane .lite
  | .plain => cells (a).lane .full

/-- Stage for cohort sessions. -/
abbrev placard (q : Survey) (v : K) : Crown.Stage K :=
  ⟨(z).leaflet, ahead.lobby q v⟩

/-- Stage for general main sessions. -/
abbrev rotary (b : Air) : Crown.Stage K :=
  ⟨(z).leaflet, ahead.lobbyISO .full (.az (b 0) (b 1)) (b 2)⟩

abbrev slip (L : Crown.Stage K) (i : Year.Cell) : Panel :=
  ⟨(z).year, i, L, 0⟩

abbrev account (L : Crown.Stage K) (S : Finset Year.Cell) :=
  Ledger.year (z).year L S 0

abbrev roll (v : K) (m : Chair) :=
  account (placard .full v) (cohort m)

abbrev lightweight (v : K) :=
  account (placard .lite v) (cohort .paid)

abbrev paidAccount (v : K) :=
  lightweight v ++ [.guest _ counter]

def CrossingFit (v : K) (g : MF) : Prop :=
  ∃ b, Primer v b ∧ g = Call.tint b

/-- Inputs from earlier effective operators. -/
structure Depot : Prop where
  enlarged : port₀ ⊆ (o).Ω
  wide : Avg.Wide base (o).Ω
  venue (b : Air) : (o).Ready .full b ((o).venue b)
  fit {v g} : (o).Ready .full (eras v) g →
    (∀ x i j, star (g x i j) = g x i j) → CrossingFit v g
  main {b g} : (o).Ready .full b g →
    Answer (account (rotary b) (cohort .main)) (desk (o).Ω)
      g ((o).serve .full b g) ((o).light .full b g)
  side {v g} : (o).Ready .full (eras v) g →
    Answer (roll v .side) (desk port₀) g (sideF v g) (sideH v g)

/-- Vertical inputs from half and trial sessions. -/
structure Offers : Prop where
  primer (v) : Primer v (NomNext.g v)
  fit {g} : Cheap g → ∀ v, Primer v (g v)
  paid {g} : Cheap g → ∀ v,
    Answer (paidAccount v) (desk port₀) (Call.tint (g v)) ((half g).E v) ((half g).H v)
  atPrimer {q v g S} : (q = .full ∨ q = .lite) →
    Primer v g → S ⊆ cells (a).lane q →
    Answer (account (placard q v) S) (desk port₀)
      (Call.tint g) ((sample v g q S).E v) ((sample v g q S).H v)

/-! ### Grounds -/

abbrev AtStation := Here (a).ann (z).dial

abbrev Latch (L : Crown.Stage K) (i : Year.Cell) (U : Set K4) :=
  ∀ e, Fenced ((L.lobby.stave i).wing e) U

abbrev Shadow (L : Crown.Stage K) (i : Year.Cell) (U : Set K4) :=
  ∀ e, Dark ((L.lobby.stave i).wing e) U

abbrev Steady (L : Crown.Stage K) (i : Year.Cell) (U : Set K4) :=
  ∀ e, Whole ((L.lobby.stave i).wing e) U

/-- Short packets can be handled throughout; dear packets
only where we must handle them. -/
structure Barrier (L : Crown.Stage K) (i : Year.Cell) (t : Terrace) (k : Aisle)
    (U : Set K4) : Prop where
  short : i.rank.val < 3 → Latch L i U
  lip : Geo.isLip i → Shadow L i U
  low : t ≠ .floor → i.rank.val < 2 → Shadow L i U
  high : (k = .radial ∨ k = .dark) → Latch L i U
  far : k = .dark → 3 ≤ i.rank.val → i.rank.val ≠ 4 → Shadow L i U

abbrev sill := 1.67e-6 * (z).dial.W
abbrev passage := Scope.above (a).ann sill
abbrev landing := Scope.above (a).ann (1e-19 * (z).dial.Ldiam)

/-- Geometry for all-full accounting, including rotation. -/
structure Grounds : Prop where
  weather : Weather (a).ann z
  barrier {t k U} : AtStation (.band t k) U → ∀ v, ∀ i ∈ cohort .plain,
    Barrier (placard .full v) i t k U
  main (b) : ∀ i ∈ cohort .main, Steady (rotary b) i landing
  ward (v) {U} : Wedge U → (∀ x ∈ U, ¬(z).dial.Admit (a).ann 390 x) →
    ∀ i ∈ cohort .side, i.rank.val = 4 → Steady (placard .full v) i U

def Participation : Prop :=
  ∀ i, i ∈ cohort .paid ↔ i ∈ cohort .plain ∧ 2 ≤ i.rank.val

/-- Passage between crops: matching passages for ruling geometry,
and equality of the two answers. -/
structure Crossing : Prop where
  cells : Participation
  paired (v) : ∀ i ∈ cohort .paid, ∃ p r, Rotate.StaveMatch p r passage .ident false false
    ((placard .full v).lobby.stave i) ((placard .lite v).lobby.stave i)
  agrees {v g} : Primer v g →
    let l := sample v g .full (cohort .paid)
    let r := sample v g .lite (cohort .paid)
    passage.EqOn (l.E v) (r.E v) ∧
      (port₀ ∩ Prod.fst ⁻¹' passage).EqOn (l.H v) (r.H v)

/-- Required movement rights for the incoming extra receipt. -/
abbrev PermitScout :=
  Scout Station.allowsPaid (a).ann (z).dial (a).lam (z).year port₀ berth counter

/-- All inputs to horizontal accounting. -/
structure Bank : Prop where
  depot : Depot
  offers : Offers
  grounds : Grounds
  crossing : Crossing
  scout : PermitScout

end

end

/-! ## Applying the comparison policy to the packet masks -/

open ZoomCalc Silo Stage Scope Invoice Score E.Engine

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Script]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]
variable [Relay.Press] [T.Disk.Engine]

local notation "y" => nowTicket.slip
local notation "z" => nextTicket.slip
local notation "a" => Scenario.hall
local notation "o" => Radios.main
local notation "port₀" => Plate.fullBand

variable {m n : Chair} {i : Year.Cell}

theorem mem_main :
    i ∈ cohort .main ↔ i ∈ cohort .plain ∧ i.rank.val < 3 ∧ ¬Geo.isLip i :=
  Finset.mem_filter

theorem mem_side :
    i ∈ cohort .side ↔ i ∈ cohort .plain ∧
    ((i.rank.val < 3 ∧ ¬Geo.isLip i) ∨ i.rank.val = 4) :=
  Finset.mem_filter

theorem cohort_core (h : m.core) : cohort m = cohort .main := by
  cases m <;> cases h <;> rfl

namespace Participation

variable (h : Participation)
include h

/-- Even the lightweight packets have counterparts in the full crop. -/
theorem subset (m) : cohort m ⊆ cohort .plain := by
  intro i hi
  cases m with
  | main | idle => exact (mem_main.mp hi).1
  | side => exact (mem_side.mp hi).1
  | plain => exact hi
  | paid => exact ((h i).mp hi).1

/-- If absent, a short packet is either from the lip or
a low packet omitted in the lightweight crop. -/
private theorem short (hi : i ∈ cohort .plain) (low : i.rank.val < 3)
    (miss : i ∉ cohort n) : Geo.isLip i ∨ (n = .paid ∧ i.rank.val < 2) := by
  refine or_iff_not_imp_left.mpr fun ok => ?_
  cases n with
  | main | idle => exact absurd (mem_main.mpr ⟨hi,low,ok⟩) miss
  | side => exact absurd (mem_side.mpr ⟨hi,.inl ⟨low,ok⟩⟩) miss
  | plain => exact absurd hi miss
  | paid =>
    exact ⟨rfl,lt_of_not_ge fun ge => miss ((h i).mpr ⟨hi,ge⟩)⟩

/-- For the taller packets, there are two flags of membership. -/
private theorem high (hi : i ∈ cohort .plain) (tall : 3 ≤ i.rank.val) :
    i ∈ cohort m ↔ m.core = false ∧ (i.rank.val = 4 ∨ m.distant) := by
  cases m with
  | plain => simp [hi, Chair.core, Chair.distant]
  | paid => simp [h i, hi, show 2 ≤ i.rank.val by omega, Chair.core, Chair.distant]
  | main | idle =>
    change _ ↔ true = false ∧ _
    change i ∈ cohort .main ↔ _
    simp [mem_main, not_lt.mpr tall]
  | side => simp [mem_side, hi, not_lt.mpr tall, Chair.core, Chair.distant]

end Participation

variable [Bell] [AlmanacTables] [Cast] [Hand] [RSky.Lamp] [NomNext] [Geo.Widget]

theorem rotary_eras (v) : rotary (eras v) = placard .full v := by
  unfold rotary
  change Crown.Stage.mk _ (ahead.lobbyISO _ (.az 0 0) v) = _
  rw [Rotate.Iso.az_zero, Brochure.lobbyISO_ident]

variable {s : Station} {U : Set K4} {f : Fee} {v : K}

theorem Grounds.guard (h : Grounds) (cells : Participation)
    (here : AtStation s U) (pol : s.compat f m n) (hi : i ∈ cohort m) :
    (f = .ward ∧ 3 ≤ i.rank.val) ∨
    (Latch (placard .full v) i U ∧
      (i ∉ cohort n → Shadow (placard .full v) i U)) := by
  cases s with
  | whole =>
    obtain rfl := Station.compat_whole.mp pol
    cases here
    exact .inr ⟨fun _ _ _ _ _ => Set.mem_univ _, fun miss => (miss hi).elim⟩
  | band t k =>
    have hi' := cells.subset m hi
    have shield := h.barrier here v _ hi'
    obtain ⟨⟨left,right⟩,_,core,distant⟩ := Station.compat_iff.mp pol
    rcases lt_or_ge i.rank.val 3 with low | tall
    · refine .inr ⟨shield.short low, fun miss => ?_⟩
      rcases cells.short hi' low miss with lip | ⟨paid,hlt⟩
      · exact shield.lip lip
      · have ok := (Station.eligible_iff.mp right).1 paid
        exact shield.low (by simpa [Station.allowsPaid] using ok) hlt
    cases f with
    | ward => exact .inl ⟨rfl,tall⟩
    | royal =>
      obtain ⟨nc,far⟩ := (cells.high hi' tall).mp hi
      have clear : k = .radial ∨ k = .dark := by
        simpa [Station.clearance] using (Station.eligible_iff.mp left).2.2 nc
      refine .inr ⟨shield.high clear, fun miss => ?_⟩
      rw [cells.high hi' tall, ← core rfl] at miss
      have ne (g : m.distant = n.distant) : False := miss ⟨nc,g ▸ far⟩
      refine shield.far (clear.resolve_left fun hr => ne (distant ?_)) tall ?_
      · subst k; rfl
      · exact fun eq => miss ⟨nc,.inl eq⟩

section

omit [Relay.Press] [T.Disk.Engine] [Cast] [RSky.Lamp] [Hand] [NomNext] [Geo.Widget]

theorem passage_here : AtStation (.band .wall .radial) passage := by
  apply Here.above
  exact ⟨le_rfl, mul_le_mul_of_nonneg_right (by norm_num) (z).scale.W_pos.le⟩

theorem station_passage {t k} (here : AtStation (.band t k) U)
    (pol : (Station.band t k).compat f .paid n) :
    U ⊆ passage := by
  have ep := Station.eligible_iff.mp (Station.compat_iff.mp pol).1.1
  exact fun _ hx => here.paid (ep.1 rfl) hx

end

theorem Grounds.passage (h : Grounds) (v) (hi : i ∈ cohort .plain) :
    Latch (placard .full v) i passage :=
  (h.barrier passage_here v _ hi).high (.inl rfl)

/-! ## Static funding of invoices -/

variable [Pen.Press] [Pen.Chief] [Radios]

namespace Depot

variable (h : Depot)
include h

theorem room : Venue (o).Ω :=
  venue_of_answer (h.main (h.venue 0)) h.wide

theorem main_eras {v g} (ready : (o).Ready .full (eras v) g) :
    Answer (roll v .main) (desk (o).Ω)
      g ((o).serve .full (eras v) g) ((o).light .full (eras v) g) := by
  have hm := h.main ready
  rw [rotary_eras] at hm
  exact hm

theorem valid_rotary (b) :
    Ledger.Valid (account (rotary b) (cohort .main)) (desk (o).Ω) :=
  (h.main (h.venue b)).valid

theorem valid_roll (v) (hc : m.core) :
    Ledger.Valid (roll v m) (desk (o).Ω) := by
  unfold roll
  rw [cohort_core hc]
  exact (h.main_eras (h.venue _)).valid

theorem room_plate : Venue port₀ :=
  venue_of_answer (h.side (v := 0) (h.venue _)) fullBand_wide

theorem covers (m n) : scope m n ⊆ (o).Ω := by
  unfold scope shared
  cases m.core && n.core
  · exact h.enlarged
  · exact Set.Subset.rfl

theorem room_scope (m n) : Venue (scope m n) := by
  unfold scope shared
  cases m.core && n.core
  · exact h.room_plate
  · exact h.room

end Depot

section

omit [Radios] [Cast] [Hand] [RSky.Lamp] [NomNext] [Geo.Widget] [Relay.Press] [T.Disk.Engine]

variable {L : Crown.Stage K} {S : Finset Year.Cell} {W : World}

/-- Static funding can be accessed per panel. -/
theorem slip_valid (valid : Ledger.Valid (account L S) W) (hi : i ∈ S) :
    (slip L i).Valid W :=
  valid (.pen _) ((Ledger.mem_year ..).mpr ⟨_,hi,rfl⟩)

end

variable [T.Glide.Early] [NomNow] [MixBed] [E.Size] [G.Maker] [G.Office]

namespace Offers

omit [Radios]

variable (h : Offers)
include h

theorem plain {v g} (pr : Primer v g) :
    Answer (roll v .plain) (desk port₀) (Call.tint g) ((blank v g).E v) ((blank v g).H v) :=
  h.atPrimer (.inl rfl) pr (Finset.Subset.refl _)

theorem valid_full {S} (v) (sub : S ⊆ cohort .plain) :
    Ledger.Valid (account (placard .full v) S) (desk port₀) :=
  (h.atPrimer (.inl rfl) (h.primer v) sub).valid

theorem valid_lite (v) :
    Ledger.Valid (lightweight v) (desk port₀) :=
  (h.atPrimer (.inr rfl) (h.primer v) (Finset.Subset.refl _)).valid

end Offers

namespace Bank

variable (h : Bank)
include h

theorem valid_left (v m n) :
    Ledger.Valid (roll v m) (desk (scope m n)) := by
  unfold scope shared
  cases ok : m.core && n.core
  · exact h.offers.valid_full v (h.crossing.cells.subset _)
  · exact h.depot.valid_roll _ (Bool.and_eq_true _ _ |>.mp ok).1

theorem valid_right (v m n) :
    Ledger.Valid (roll v n) (desk (scope m n)) := by
  rw [scope, shared_comm]
  exact h.valid_left v n m

theorem wide (here : AtStation s U) : Avg.Wide base U :=
  let w := h.grounds.weather
  (here.spacious w).base w

end Bank

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Erase
