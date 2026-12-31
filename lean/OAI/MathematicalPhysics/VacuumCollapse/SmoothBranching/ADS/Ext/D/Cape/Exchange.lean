module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.CapeSleeve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Coat.Dress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Halo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope.Era
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.Panel.DScopeQuill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerReceipt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Broker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Gallery
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Prism
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Proof of the cape exchanges

Two applications of localized ledger alignment, omitting absent
and expensive packets (ADS dann).

1. Scepter: we can skip the guest in the upper region, and moreover
   can change program away from anything sampled there.
2. Sleeve: we can skip some packets at entry and exit through the
   chamber door. Then the ordinary equations are priced like the
   clipped ones, through the year's two-tier accuracy goal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Cape

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped XPay

open ZoomCalc Invoice Silo

variable [Request] [Design] [Forecast]
variable [Pen.Press] [Pen.Chief]

/-! ## Localization

Incoming metrics agree on a spacetime region wide for comparison.
Align the ledgers, including illumination of momentum probes
everywhere on that region. Price both effective fields by ledger
comparison, then also the spatial graph by transversality.
-/

section
variable [RawTheory] [Warden.LowTheory] [Foyer.FrameTheory]
variable [Plate.ShellTheory] [Guarantee] [Zoom]

public theorem exchange {Λ : K} {z : Year}
    {L L' : Invoice.Ledger} {g g' : Cloth K} {F F' : MF} {H H' : OH}
    (a : Answer L (Bundle.rateWorld Λ z) (Call.tint g) F H)
    (a' : Answer L' (Bundle.rateWorld Λ z) (Call.tint g') F' H')
    {w r w' r'}
    (f : Prize.Frame w r g (fun t => (H t).re))
    (f' : Prize.Frame w' r' g' (fun t => (H' t).re))
    {U : Set K4} {p} (hu : (Bundle.rateWorld Λ z).Wide U) (hp : p ≤ z.cap)
    (beds : ∀ x ∈ U, g x = g' x)
    (m : Align ((Bundle.rateWorld Λ z).loc U p) U L L')
    {x} (hx : x ∈ U) :
    Prize.Tie p x (Prize.issue g F H) (Prize.issue g' F' H') := by
  obtain ⟨vac, ham⟩ := (a.loc hu hp).agree (a'.loc hu hp) hu
    ((Bundle.rateWorld Λ z).loc_views ..) m fun y hy => by
      rw [Pi.sub_apply]
      unfold Call.tint
      rw [beds y hy, sub_self]
      exact Price.zero
  refine ⟨vac x hx, fun ξ hξ => ?_⟩
  have hb : (x, ξ) ∈ Plate.band := hξ
  refine f'.compare f hb ?_ ?_
  · change High 0 (g x - g' x)
    rw [beds x hx, sub_self]
    exact High.zero
  · have h := (ham _ ⟨f'.band_read hb, hx⟩).re
    rw [Pi.sub_apply, KC.sub_re, f'.zero hb, sub_zero] at h
    exact h

end

section
open Scope

omit [Pen.Press] [Pen.Chief]

theorem rates {y z : Year} (hm : Counter.Mileage.OK ⟨y, z⟩) :
    y.x * c 70 ≤ z.x * c 191 ∧ 100 * y.P 31 ≤ z.cap := by
  rw [Year.P, Year.p, show (31 : Year.Rank).val = 31 by rfl]
  change z = y ∨ y.menu.Next z.menu ∧ z.x = y.f at hm
  rcases hm with rfl | ⟨step, eqn⟩
  · xpay z.pos []
  · xpay y.pos [step, eqn]

variable [Zoom]

theorem wide {s : Slip} {U} {Λ : K} {z}
    (hu : Room (width s) U) (hm : Counter.Mileage.OK ⟨s.year, z⟩) :
    (Bundle.rateWorld Λ z).Wide U :=
  hu.mono (rates hm).1

public theorem visible {p : Panel} {s : Slip} {U} {Λ : K} {z q}
    (hu : Room (width s) U) (hy : p.year = s.year) :
    p.Visible ((Bundle.rateWorld Λ z).loc U q) := by
  have lt : width s < p.w 0 := by
    change _ < p.year.pen p.cell 0
    rw [hy]
    exact width_lt_pen ..
  have pos : 0 ≤ p.w 0 := (show 0 ≤ width s by xpay s.pos []).trans lt.le
  exact Panel.Visible.loc (fun _ h => Plate.disc_subset_fullBand h pos)
    (hu.mono lt.le) q

/-! The guest works at a shallower depth than the region under
comparison; there is no activity on that region. -/

theorem area {i : G.Issue} {b : K} (lo : 40*i.y.dial.a ≤ b) :
    Disjoint (above i.ann b) i.area := by
  refine Set.disjoint_left.mpr ?_
  intro x hx ha
  change Fuzzy b (i.h.level x) at hx
  have top := ha.2 1 one_pos
  rw [map_one] at top
  have e := (hx.trans_right (le_trans (le_abs_self _) top)).two_mul
    (mul_nonneg (by norm_num) i.y.nextScale.W_pos.le)
  linarith only [e, lo, i.y.next_Hdiam_a, i.y.next_W_Hdiam, i.y.nextScale.W_pos]

theorem guest_rates {i : G.Issue} {z : Year} (age : z.x = i.y.f) :
    width i.y ≤ i.priceTag ∧ i.fee ≤ z.x * c 191 := by
  rw [age]
  xpay i.y.pos []

/-! ## Containment

Apply across all the wings. Room with margin pays for offsets from
the central placement, so that an actual pen is gated, not just its
central geometry.
-/

open T.Glide

structure Region (a : Ann K) (s : Slip) (U : Set K4) : Prop where
  room : Room (width s) U
  fenced {i w} : Profile a s.dial i w → Fenced w U

section
variable {a : Ann K} {s : Slip} {b : K}
variable (h : Weather a s) (lo : 40*s.dial.a ≤ b) (hi : b ≤ 0.10*s.dial.Ldiam)

include h

theorem headroom : 40*s.dial.a ≤ 0.10*s.dial.Ldiam := by
  have p := h.lipDiam_Ldiam
  unfold Dial.lipDiam at p
  linarith only [p, s.scale.a_pos]

include lo hi

theorem regions :
    Region a s (above a b) ∧ Region a s (outer a s.dial b) := by
  have pos := s.scale.a_pos
  have th : Threshold s.dial b :=
    ⟨by linarith only [pos, lo], by
      have d : s.dial.Ldiam ≤ s.dial.Hdiam := h.diam_le .low
      linarith only [hi, d], .inr (by linarith only [pos, lo])⟩
  have lb := Weather.wax_le_a (s := s)
  have low := Fuzzy.of_le (lb.trans (show s.dial.a ≤ b by linarith only [pos, lo]))
  exact ⟨⟨h.room_wax_above low, fun p => p.fenced_above h th⟩,
    ⟨h.room_wax_outer low, fun p => p.fenced_outer h th⟩⟩

end

/-! Use a region appropriate to our price tier through the sleeve.
The lip is dark; also rank four is always retained. Other
candidates for omission are expensive enough for the low price,
and dark on the region for the high price. -/

section
variable (r : Purse)

local notation "gate" => (40 * r.z.dial.a)

theorem expensive {i : Year.Rank} (h : i ≠ 0) :
    60 * r.z.year.p 0 ≤ 0.99 * r.z.year.cheap i := by
  have hi : 1 ≤ i.val := Nat.pos_of_ne_zero (fun e => h (Fin.ext e))
  have l : 10^32 ≤ (10^32 : ℝ)^i.val := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10^32) hi
  have e : r.z.year.p i = r.z.year.p 0 * (10^32 : ℝ)^i.val := by
    simp only [Year.p, Fin.val_zero, pow_zero, mul_one]
  rw [Year.cheap, e]
  rw [mul_div_assoc, mul_left_comm (0.99:ℝ), mul_comm 60]
  refine mul_le_mul_of_nonneg_left ?_ r.p_pos.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right l (by norm_num)) (by norm_num))
  norm_num

theorem lip {i w} (p : Profile r.h.ann r.z.dial i w) (h : Geo.isLip i) :
    Dark w (above r.h.ann gate) := by
  obtain ⟨rk, col⟩ := Geo.isLip_iff.mp h
  obtain ⟨_, tide⟩ := p.short (by rw [rk]; exact Nat.zero_lt_succ _)
  have row : Geo.row i = .lip := by
    rw [Geo.row, rk, Fin.val_zero, ite_eq_left rfl, ite_eq_left col]
  exact tide.dark_lip_above row
    (mul_le_mul_of_nonneg_right (by norm_num) r.z.scale.a_pos.le)

def Omit (i : Year.Cell) := i.rank ≠ 4 ∧ (i.rank = 0 → Geo.isLip i)

structure Budget (q : ℝ) (U : Set K4) : Prop where
  region : Region r.h.ann r.z U
  credit {i w} : Profile r.h.ann r.z.dial i w → Omit i →
    q ≤ 0.99 * r.z.year.cheap i.rank ∨ Dark w U

theorem tier_plan (weather : Weather r.h.ann r.z)
    {x l} (hx : x ∈ r.door gate) (hi : l ≤ 1) :
    r.tier l x ≤ 100 * r.z.year.P 31 ∧
      ∃ U, Budget r (r.tier l x) U ∧ x ∈ U := by
  constructor
  · exact (r.tier_mono hi x).trans ((r.tier_le zero_le_one le_rfl x).trans
      (mul_le_mul_of_nonneg_right (by norm_num) r.P_pos.le))
  obtain ⟨small, big⟩ := regions weather le_rfl (headroom weather)
  by_cases ap : r.inAp x
  · refine ⟨_, ⟨small, ?_⟩, hx.1⟩
    intro i w p ho
    by_cases rk : i.rank = 0
    · exact .inr (lip r p (ho.2 rk))
    · exact .inl ((r.tier_in hi ap).trans (expensive r rk))
  · refine ⟨_, ⟨big, ?_⟩, hx, ap⟩
    intro i w p ho
    right
    by_cases rk : i.rank = 0
    · exact (lip r p (ho.2 rk)).sub fun _ hy => hy.1.1
    · exact p.dark_outer weather rk ho.1

end

end

open Stage

variable [Block] [Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [E.Size] [G.Maker]

/-! ## Annual call -/

section
variable [Zoom]

omit [Pen.Press] [Pen.Chief] [Geo.Widget] [E.Size] [G.Maker] in
theorem form {t Λ guest σ coat g} (hσ : σ = id ∨ ∃ v, σ = fun _ => v) :
    (annual t Λ guest σ coat g).Form σ t t :=
  ⟨hσ, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

abbrev pens (t : Brochure) (v : K) (coat : Coat K KC) (s : Finset Year.Cell) : Invoice.Ledger :=
  Invoice.Ledger.cells s (fun i _ => .pen (panel t v coat i))

abbrev guestList [G.Office] (t : Brochure) (guest : Bool) : Invoice.Ledger :=
  if guest then [Entry.guest _ (t.filmIssue.receipt 0 0)] else []

omit [E.Size] [G.Maker] in
theorem good {t v coat U} {W : Score.World} (k : (pens t v coat U).Valid W)
    {i} (hi : i ∈ U) : (panel t v coat i).Good :=
  have a : (panel t v coat i).Valid W :=
    k (.pen _) (Invoice.Ledger.mem_cells.mpr ⟨i, hi, rfl⟩)
  a.toGood

section
open Scope

omit [Pen.Chief] [E.Size] [G.Maker] in
theorem gated [Relay.Loom] [Stave.Theory]
    {t : Brochure} (view : View t)
    {U} (reg : Region t.hall.ann t.slip U) {i} (hi : i ∈ active t)
    {v coat} (k : (panel t v coat i).Good) :
    (panel t v coat i).Gated U :=
  have room := reg.room.mono (width_lt_pen t.slip i 0).le
  ⟨room, k.ready.stable_of_fenced room fun e =>
    reg.fenced (view.profile i hi v e)⟩

end

section
variable [G.Office] [Foyer.Seal] [Foyer.ReceiptTheory]
variable {t : Brochure} {Λ : K} {guest : Bool} {σ : K → K}
  {coat : K → Coat K KC} {g : K → Cloth K} {e : Spacing K} {z : Year}

local notation "b" => annual t Λ guest σ coat g

theorem answered (q : (b).Quote σ e z) (v : K) :
    Answer (guestList t guest ++ pens t (σ v) (coat v) (active t))
      (Bundle.rateWorld Λ z) (Call.tint (g v)) ((b).E v) ((b).H v) := by
  have he : (b).invoice v = guestList t guest ++ pens t (σ v) (coat v) (active t) := by
    rw [Bundle.invoice, Call.invoice, show (b).fast = ∅ from rfl, Invoice.Ledger.year_empty]
    rfl
  rw [← he]
  exact q.invoice v

end

end

/-! ## Scepter -/

section

open Scope

variable [G.Office] [G.Head.Flute] [G.Company] [G.Broker]

omit [Block] [Geo.Widget] [Relay.Press] [T.Disk.Engine] in
theorem waive [Zoom] {t : Brochure} {z : Year}
    (cred : t.filmIssue.Credible) (age : z.x = t.slip.f)
    {b : K} (lo : 40*t.slip.dial.a ≤ b)
    (room : Room (width t.slip) (above t.hall.ann b))
    {Λ : K} (pay : Price 0 Λ) {p g g'} :
    Align ((Bundle.rateWorld Λ z).loc (above t.hall.ann b) p)
      (above t.hall.ann b) (guestList t g) (guestList t g') := by
  let i := t.filmIssue
  let U := above t.hall.ann b
  let W := (Bundle.rateWorld Λ z).loc U p
  have skip : Entry.Skip W U (.guest _ (i.receipt 0 0)) := by
    have disj : Disjoint U i.area := area (i := i) lo
    have host : i.hosts U :=
      fun _ _ move hx => (Set.disjoint_left.mp disj hx (i.move_area move)).elim
    obtain ⟨w, fee⟩ := guest_rates (i := i) (z := z) age
    exact .gated (cred.priceList.firm fee pay.ofK (room.mono w) host)
      (cred.priceList.above 0 0 disj W.e)
  cases g <;> cases g'
  · exact .nil
  · exact Align.nil.append_right skip
  · exact Align.nil.append_left skip
  · exact .skip skip skip

variable [Relay.Loom] [Stave.Theory] [Pen.Theory] [Pen.SpotTheory]
variable [RawTheory] [Warden.LowTheory] [Foyer.FrameTheory] [Plate.ShellTheory]
variable [Foyer.Seal] [Foyer.ReceiptTheory] [Guarantee]

theorem scepter [Zoom] {t : Brochure} (view : View t) {e z}
    (table : Foyer.Annual t e z)
    (cred : t.filmIssue.Credible) (age : z.x = t.slip.f) :
    Scepter t := by
  constructor
  intro Λ guest guest' σ σ' coat coat' g g' hσ hσ' h h' b v v' lo hi hv beds ink x hx
  have q := table.long (form hσ) rfl rfl h
  have q' := table.long (form hσ') rfl rfl h'
  have left := answered q v
  have right := answered q' v'
  have reg := (regions view.weather lo hi).1
  have hm : Counter.Mileage.OK ⟨t.slip.year, z⟩ := q.meter.mileage
  refine exchange left right (q.film.frame v) (q'.film.frame v')
    (wide reg.room hm) (rates hm).2 beds ?_ hx
  refine (waive cred age lo reg.room h.lambda).append (Align.cells_pair ?_)
  intro i hi
  have ok := good (Invoice.Ledger.valid_append.mp left.valid).2 hi
  have ok' := good (Invoice.Ledger.valid_append.mp right.valid).2 hi
  have same : (panel t (σ v) (coat v) i).Same (panel t (σ' v') (coat' v') i) := by
    rw [hv]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine .pen (same.pair_of_chimes ok ok' ?_ (gated view reg hi ok)
    (visible reg.room rfl))
  rcases ink with hcoat | samples
  · exact .of_ink (congrFun hcoat i)
  · exact samples i hi

open Silo.Passport

variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables]
variable [Script] [Relay.Head] [RSky.Lamp] [Cast] [NomNow]

public theorem makeStart [OneTable] [Gallery] [Now] : Start where
  scepter := scepter Now.view OneTable.annual Gallery.get.credible
    (Calendar.xw_next 0)

public theorem makeAhead [NomNext] [NextTable] [NextGallery] [Scope.Ahead] : Cape.Ahead where
  scepter := scepter Scope.Ahead.view NextTable.annual NextGallery.get.credible
    (Calendar.xw_next 1)

end

variable [Aperture] [Vista] [Bell] [AlmanacTables] [Script] [RSky.Lamp] [Cast]

/-! ## Sleeve -/

open Clip

variable [Relay.Head] [NomNext]

namespace Cut

variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

local notation "B" => cabinet true
local notation "gate" => (40 * purse.z.dial.a)
local notation "W" => Bundle.rateWorld ahead.hall.lam purse.z.year

section
variable (c : Cadence) (w : Wind purse.active)

/-- Sky of the clipped session. -/
abbrev air (c : Cadence) (v : K) := c.project (Sky.rest v)

abbrev list (v : K) := pens ahead (ν c v) (jacket c w v)

abbrev force (v : K) := (w.take (air c v)).F
abbrev ham (v : K) := (B).look.H (w.take (air c v))

abbrev full (g : K → Cloth K) (v : K) :=
  Prize.issue (g v) (force c w v) (ham c w v)

omit [E.Size] [G.Maker] in
/-- Cabinet ledger is the sub-ledger, on the same geometry with the
same ink. -/
theorem cabinet_ledger (v : K) :
    (B).ledger (air c v) (w.program (air c v)) = list c w v (B).cells := by
  rw [air, project_rest, Wind.program_rest]
  change Invoice.Ledger.year (B).y ⟨(B).scene.leaflet, (B).lobby (.rest _)⟩ _ _ = _
  rw [cabinet_lobby_rest]
  rfl

end

variable {c : Cadence} {w : Wind purse.active} {g : K → Cloth K}
variable (h : Cut c w g)
include h

section
omit [E.Size] [G.Maker]

theorem metric (v : K) : w.metric (air c v) = Call.tint (g v) := by
  rw [air, project_rest, Wind.metric_rest]
  exact funext (h.link v)

theorem bed (v : K) : Shimmer.bed (w.metric (air c v)) = g v := by
  rw [h.metric]
  funext x
  exact Matrix.ext fun i j => KC.ofK_re _

section
variable [WalletTheory] [RawTheory]

theorem charged (v : K) : purse.Charged w (air c v) :=
  h.ready.charged WalletTheory.valid _

theorem cabinet_answer [Studio.HaloTheory] [Clip.Valid] (ok : (W).OK) (v : K) :
    Answer (list c w v (B).cells) W (Call.tint (g v)) (force c w v) (ham c w v) := by
  rw [← cabinet_ledger, ← h.metric, ← Purse.Charged.g0 WalletTheory.shines.mint]
  have k := h.charged v
  have cred : (w.take (air c v)).Audible (B).y := ⟨k.fine, k.warm, k.symm⟩
  have sub : (B).world.Refines W :=
    ⟨rfl, Shimmer.mem_rim _, le_refl _, le_refl _, le_refl _⟩
  exact ((Clip.Valid.ready _).answer cred).weaken ok sub

theorem cabinet_frame [Warden.LowTheory] (v : K) :
    Prize.Frame (purse.width 195) (Studio.gain (B).y 0) (g v) (Shimmer.raw (ham c w v)) := by
  rw [← h.bed]
  exact WalletTheory.shines.frame (h.charged v) .actual

end

end

/-! ### Return to surrogate -/
section

variable [WalletTheory]

omit [E.Size] [G.Maker] in
theorem full_zero : full c w g 0 = purse.prize .actual w := by
  rw [WalletTheory.shines.prize, full, ← h.bed]
  rw [force, ham, air, Sky.rest_zero, Cadence.project_zero]
  rfl

theorem settle [RawTheory] [Logic.Theory]
    (eligible : (account c w g).Ready false)
    (ties : ∀ {x l}, x ∈ purse.door gate → l ≤ 1 → ∀ v,
      Prize.Tie (purse.tier l x) x (note c w g v) (full c w g v)) :
    Deal c w g := by
  have d : purse.door gate ⊆ purse.door purse.start :=
    Dial.door_anti (.of_le (mul_le_mul_of_nonneg_right (by norm_num)
      purse.z.scale.a_pos.le))
  let V := WalletTheory.valid
  refine ⟨eligible, fun hx hi v => ?_, ?_⟩
  · exact (ties hx hi v).E.sub_trans
      ((h.charged v).vac_diff V (h.ready.sheltered _) hi (d hx) .actual)
  · intro x l hx hi
    refine (ties hx hi 0).trans ?_
    rw [h.full_zero]
    have k := h.ready.charged_zero V
    have s := h.ready.sheltered_zero
    exact ⟨k.vac_diff V s hi (d hx) .actual,
      fun ξ hξ => k.graph_diff V s hi (z := (x,ξ)) hξ (d hx) .actual⟩

end

/-! ### Plain offer -/

omit [E.Size] [G.Maker] in
theorem eligible [RawTheory] [Clip.Valid] [Coat.Dress] :
    (account c w g).Ready false where
  slow := fun _ h => h
  fast := Finset.empty_subset _
  empty u := (Bool.false_ne_true u).elim
  lambda := by
    have k : Price 0 ((account c w g).Λ : KC) := (Clip.Valid.ready true).price
    simpa only [KC.ofK_re] using k.re
  healthy := h.healthy
  width := h.width.mono (by
    change purse.z.x * _ ≤ purse.z.x * _
    xpay purse.z.pos [])
  coat i _ := by
    rcases h.stage with ⟨_, blank⟩ | rfl
    · have e : (fun v => (account c w g).coat v i) = (fun _ => 0) := by
        funext v
        change Coat.ofWind w (ν c v) i = _
        rw [Coat.ofWind_eq_zero (congrFun blank _)]
        rfl
      rw [e]
      exact .zero ..
    · exact (Coat.Dress.satin h.ready).toSilk.ready _ _
  now _ v x := (h.price v x).mono (by
    change purse.z.x * _ ≤ _
    xpay purse.z.pos [])
  ahead e := (Finset.not_nonempty_empty e).elim
  warm u := (Bool.false_ne_true u).elim

/-! ### Sleeve exchange -/

open Scope
variable [Relay.Loom] [Stave.Theory] [Guarantee]

omit h [E.Size] [G.Maker] in
theorem align (view : View ahead) {q U} (budget : Budget purse q U)
    {v} (k : (list c w v (active ahead)).Valid W) :
    Align ((W).loc U q) U (list c w v (active ahead)) (list c w v (B).cells) := by
  refine Align.cells ?_ ?_ ?_
  · intro i hi absent
    have ho : Omit i := by
      refine ⟨fun four => absent (mem_cabinet.mpr ⟨hi, .inr ⟨rfl, four⟩⟩), fun zero => ?_⟩
      by_contra other
      exact absent (mem_cabinet.mpr ⟨hi, .inl ⟨zero, other⟩⟩)
    have ok := good k hi
    have locked := gated view budget.region hi ok
    let p := panel ahead (ν c v) (jacket c w v) i
    refine .gated locked ?_
    change p.ExpensiveOn U q
    by_cases small : q ≤ 0.99*p.cheap
    · exact (ok.expensive99.on U).mono small
    · refine Panel.Hushed.expensiveOn ?_ ok
      intro e z a hx face
      have dark := (budget.credit (view.profile i hi (ν c v) e) ho).resolve_left small
      exact (ok.ready.not_face_of_dark locked.wide dark hx face).elim
  · exact fun _ hi absent => (absent (mem_cabinet.mp hi).1).elim
  · intro i hi _
    exact .pair (.pen (.refl (gated view budget.region hi (good k hi))
      (visible budget.region.room rfl)))

end Cut

variable [Relay.Loom] [Stave.Theory] [Guarantee]
variable [RawTheory] [Warden.LowTheory] [Foyer.FrameTheory] [Plate.ShellTheory]
variable [G.Office] [Foyer.Seal] [Foyer.ReceiptTheory]
variable [Logic.Theory] [WalletTheory] [Studio.HaloTheory] [Clip.Valid]
variable [NextTable] [Scope.Ahead]

public theorem makeSleeve [Coat.Dress] : Sleeve := by
  constructor
  intro _ _ _ _ _ c w g h
  have view := Scope.Ahead.view
  have enter := h.eligible
  have q := NextTable.annual.short (form (ν_simple c)) rfl rfl enter rfl
  have hm : Counter.Mileage.OK ⟨purse.z.year,purse.z.year⟩ := Or.inl rfl
  refine h.settle enter ?_
  intro x l hx hi v
  obtain ⟨le, U, budget, mem⟩ := tier_plan purse view.weather hx hi
  have left := answered q v
  exact exchange left (h.cabinet_answer q.world v) (q.film.frame v) (h.cabinet_frame v)
    (wide budget.region.room hm) (le.trans (rates hm).2) (fun _ _ => rfl)
    (Cut.align view budget left.valid) mem

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Cape.makeStart
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Cape.makeAhead
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Cape.makeSleeve

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Cape
