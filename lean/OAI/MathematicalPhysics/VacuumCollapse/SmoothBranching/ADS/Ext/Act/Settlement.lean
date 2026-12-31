module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act.Market
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync.Sale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloFoyerFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Activation settlement

Cf. ADS breact. Here we instantiate the mechanism of `Act.Market`:

* Shop, campaign accounting (legal shots) and reading prices
  with a screen.
* Settling on a folio: the drive archive and realizing a market
  given corrections service.
* Making offers: from trim design to through coverage.
* Buying corrections and final proof of `Act.Theory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped RealArith

/-!
# Accounting for sales

Apply the market and its schedule to the real configurations with
pens, packets and receipts. Set up a year sale with its venue and
programs. We keep the joint affairs of a year (Bed, Plate, accuracy)
separate from those internal to such a sale (activation campaign,
drive pledges, expiry).
-/

section
open ZoomCalc Credit Rates Year

variable [Request] [Design] [Forecast] [Zoom]

/-- One pass at an actual venue. -/
structure Shop [Pen.Press] extends Venue where
  geo : Geography
  guestPlayer : Visitor toParcel
  coat : Stock
  ok : toVenue.OK
  brief : Brief geo toParcel guestPlayer coat

section Cut
variable (p : Parcel)

/-- Still present at a cut. -/
def cut (m : Cut) : Finset Cell :=
  p.now.filter fun c => c.rank.val < m.val

theorem cut_begin : cut p 32 = p.now :=
  Finset.filter_true_of_mem (fun i _ => i.rank.isLt)

theorem cut_end : cut p 0 = ∅ := by simp [cut]

theorem cut_above (j : Rank) : cut p j.succ = p.through j := by
  exact Finset.filter_congr fun i _ => Nat.lt_succ_iff

theorem cut_below (j : Rank) : cut p j.castSucc = p.below j := rfl

/-- Admission by a receipt rule. Include robustness at a final
payout. -/
structure License (ρ : Finset Cell → Shot → Prop) (m : Cut) (o : Shot) : Prop where
  sound : p.Sound (vintage p.y m) o.bed
  ok : ρ (cut p m) o
  robust : m = 0 → ∀ u, ρ (cut p m) ⟨o.bed, u⟩ →
    ∀ v x, Shot.Fee ⟨o.bed, u⟩ o p.z.cap v x

end Cut

theorem output_price (p : Parcel) (k : Rank) : p.z.output k ≤ p.z.cap :=
  (output_le_bank p.z 0 k).trans (bank_cap ..)

theorem year_price {p : Parcel} (hp : Pair p.y p.z) :
    p.y.cheap 0 / 2 ≤ p.z.cap := by
  let s : Schedule := ⟨p.y, p.z, 0, hp⟩
  rarith [s.current_cap, cheap_pos p.y 0, (cheap_P p.y 0).1]

variable [Pen.Press]

namespace Shop

variable (b : Shop)

abbrev view : Scene := b.geo.scene b.toParcel

abbrev sale : Sale :=
  ⟨b.view, b.z, b.j, b.ok.long⟩

abbrev sched := b.sale.sched

theorem wax : b.view.Wax := Scene.wax b.brief.margin b.brief.verdict

theorem sight : b.view.Sight := b.wax.toSight

/-- A successful sale against a rule. -/
def Advances (ρ : Finset Cell → Shot → Prop) : Prop :=
  ∀ o P, b.Sound (b.y.aim b.j 0) o.bed → ρ (b.through b.j) o →
    ReadyPlate b.view (b.y.aim b.j 0) P → Account b.view b.z b.j.succ o P →
    Gain b.view b.z (License b.toParcel ρ) o P b.j.castSucc (b.y.cheap b.j / 2)

end Shop

/-- Annual payout from any shops based on these data. -/
theorem payout [Tone.InviteTheory] {g : Geography} {p : Parcel} {r : Visitor p} {coat o P}
    {ρ : Finset Cell → Shot → Prop}
    (h : Brief g p r coat) (hs : Savings g p o P) (ho : ρ p.now o)
    (sales : ∀ j s b (ok : (Venue.mk p j s b).OK), (Shop.mk _ g r coat ok h).Advances ρ) :
    ∃ f Q, Rich g p (ρ ∅) o P f Q := by
  have wd : p.y.B0 ≤ vintage p.y 32 := by
    rw [show (32:Cut) = (31:Rank).succ from rfl, vintage_succ]
    exact (p.y.width_bounds _ 0).1
  have hl : License p ρ 32 o :=
    ⟨hs.sound.mono wd, (cut_begin p).symm ▸ ho, fun h => False.elim ((by decide : (32:Cut) ≠ 0) h)⟩
  have ha := Scene.sight h.margin h.verdict
  obtain ⟨s, Q, hl', hQ, acct, tr, turn⟩ :=
    market (fun j i Q hL => by
      obtain ⟨s, b, hb⟩ := Venue.exists_ok h.horizon j
      exact sales j s b hb i Q ((vintage_succ _ _).symm ▸ hL.sound) ((cut_above ..).symm ▸ hL.ok))
      hl (hs.plate.mono wd) (hs.deposit.account ha) 0
  rcases hl' with ⟨sound, ok, robust⟩
  rw [cut_end] at ok robust
  refine ⟨s.bed, Q, sound, hQ, turn, ?_, ?_, ⟨_, ok⟩⟩
  · intro u hu
    exact ⟨fun k _ _ hx hn =>
      ((robust rfl u hu _ _).mono (output_price p k)).earn
        ((acct.withdraw ha).ahead k hx hn)⟩
  · intro u hu
    exact Trail.trans ⟨fun v x => (robust rfl u hu v x).mono (year_price h.horizon.long),
      fun _ => robust rfl u hu _ _, fun _ => rfl⟩ tr

namespace Shop

/-! ## Lease through a campaign -/

variable (b : Shop)

/-- Full step. -/
def lease (n : ℕ) : Lease :=
  Sync.mark b.toVenue (b.view.air b.j) n

/-- Halfway through the step. -/
def midway (n : ℕ) : Lease :=
  ⟨b.y.uRich, radial b.y b.j n + b.y.step/2, n + 1, b.view.air b.j⟩

theorem lease_good {n : ℕ} (hn : n ≤ b.y.steps) :
    (b.lease n).Good b.y b.j :=
  Sync.mark_good _ (fun _ _ h => ⟨_, b.sight.air_away h⟩) hn

theorem opening_width : b.y.aim b.j 0 ≤ (b.lease 0).S :=
  (b.y.width_mono _ (Nat.zero_le _)).trans (b.lease_good (Nat.zero_le _)).S_lo

theorem base {g : Film} (hg : b.Sound (b.y.aim b.j 0) g) :
    b.Campaign b.guestPlayer (b.lease 0) (baseSheet b.y g b.coat) :=
  .base b.ok b.brief.ready (b.lease_good (Nat.zero_le _))
    (hg.mono b.opening_width) b.brief.stocked

/-! ## Guard for leakage -/

section

variable {v : K}

theorem buffer_price : b.view.buffer ≤ b.y.aim b.j 10 := by
  change 1000 * b.y.B0 ≤ _
  yearprice [b.y.width_gap (aimPage b.j) 0 10]

theorem core_guard (u : Trim) : b.Guard v (b.view.plume u b.j v)ᶜ false where
  wide _ hx := (disc_anti b.buffer_price).trans (b.sight.plume_away hx)
  now c hc := by
    obtain ⟨ha, le⟩ := Parcel.mem_through.mp hc
    have t := (b.sight.plays c ha).core b.j le u.plume u.plume_mem
    exact fun _ _ hx m hy => hx (t m hy)
  guest _ _ hx m hy := hx ((b.brief.safe b.j).1 _ u.plume_mem m hy)
  future := by simp

theorem rim_guard (u : Trim) : b.Guard v (b.view.shadow u b.j v)ᶜ true where
  wide _ hx := (disc_anti b.buffer_price).trans (b.sight.shadow_away hx)
  now c hc := by
    obtain ⟨ha, le⟩ := Parcel.mem_through.mp hc
    have t := (b.sight.plays c ha).rim b.j le u.plume u.plume_mem
    exact fun _ _ hx m hy => hx (t m hy)
  guest _ _ hx m hy := hx ((b.brief.safe b.j).2 _ u.plume_mem m hy)
  future _ c hc := fun _ _ hx m hy =>
    hx ((b.sight.waits c hc).rim b.j _ u.plume_mem m hy)

end

/-! ## Drive archives -/

abbrev Zone := b.sale.U

/-- Drive archive for a single cell and point (all tones). -/
def Pale (s : OrderSheet b.y) (c : Cell) (q : ℝ) (v : K) (x : K4) : Prop :=
  ∀ X, (b.snap c v).Pale q (s.ink c v X) (b.drum c) x

/-- Along the campaign, we can count on the archived drives
throughout the schedule's tickets. Outside frozen sectors we'll
be adding no drive at all in the accuracy zone, while in frozen
sectors we can allow changes if they are pricey.

Holds at half as well as full steps. -/
def Archive (d : ℝ) (t : Trim) (s : OrderSheet b.y) : Prop :=
  ∀ ⦃k q⦄, b.sched.Ticket d k q → ∀ c ∈ b.through b.j, ∀ v, ∀ x ∈ b.Zone t k v,
    b.Pale s c q v x

private theorem bill {k d q} (h : b.sched.Ticket d k q) :
    q ≤ 12 * b.z.P 31 := by
  rarith [h.budget, stop_le b.z k, P_max b.z k, P_pos b.z 31]

theorem archive_base (d t g) : b.Archive d t (baseSheet b.y g b.coat) := by
  intro k q h c hc v x hx X
  obtain ⟨ha, le⟩ := Parcel.mem_through.mp hc
  exact (b.brief.pale _ ha v x (b.sight.zone_test le hx)).mono (b.bill h)

/-- Pale can transfer if the correction is more expensive, or if we
are in the zone of no new drive. -/
def Passes (s s' : OrderSheet b.y) (d : ℝ) (u : Trim) (k : Rank) : Prop :=
  ∀ c ∈ b.through b.j, ∀ v x q,
   (q ≤ d - 3 * b.y.p b.j ∨ x ∈ b.Zone u k v) →
   b.Pale s c q v x → b.Pale s' c q v x

variable {b} {d d' : ℝ} {t u : Trim} {k : Rank} {s s' : OrderSheet b.y}

theorem Archive.step (h : b.Archive d t s) (h' : b.Passes s s' d u k)
    (hd : d ≤ d') (hu : t ≤ u) (hf : b.sched.Focus d k) :
    b.Archive d' u s' := by
  intro i q ht c hc v x hx
  refine h' c hc v x q ?_
    (h (ht.weaken hd) _ hc v x (b.sight.zone_mono hu le_rfl le_rfl hx))
  obtain hi | hi := le_or_gt (b.sched.target i) d
  · left
    change q ≤ d - 3 * b.sched.y.p b.sched.j
    rarith [hi, ht.frozen (hi.trans hd), b.sched.gap, toll_pos b.sched.z]
  exact Or.inr (b.sight.zone_mono le_rfl le_rfl (hf.first hi) hx)

section

variable [Stave.Theory] [Stave.ShadeTheory] (b)

theorem tidy {v x} (hx : x ∈ b.Zone t k v)
    {c} (hc : c ∈ b.through b.j) {e z a}
    (hf : (b.stave c v).Face e z a) (he : ((b.stave c v).wing e).hit z a = x) :
    0.85 ≤ ((b.stave c v).wing e).canvas a := by
  obtain ⟨ha, le⟩ := Parcel.mem_through.mp hc
  exact le_trans (by norm_num)
    (canvas_now b.brief.verdict b.ok.toHorizon ha hf
      (he.symm ▸ b.sight.zone_test le hx))

theorem clean_ahead (t : Trim) (k : Rank) (v) {c} (hc : c ∈ b.ahead) (he : c.rank ≤ k) :
    ∀ x ∈ b.Zone t k v, (b.snapAhead c v).Clean x := by
  intro _ hx e z a ha hf
  exact le_trans (by norm_num) (canvas_ahead b.brief.verdict b.ok.toHorizon hc hf
    (ha.symm ▸ b.sight.zone_testAhead he hx))

end

/-! ## Tenant -/

variable (b)

abbrev crew (i : ℕ) (k : Bool) : Lease := if k then b.lease i else b.midway i

structure Tenant (i : ℕ) (k : Bool) (d : ℝ) (t : Trim) (s : OrderSheet b.y) : Prop where
  campaign : b.Campaign b.guestPlayer (b.crew i k) s
  fresh : b.Fresh s i k
  stays : b.Stays b.coat s
  archive : b.Archive d t s

theorem enter {g : Film} (hg : b.Sound (b.y.aim b.j 0) g) :
    b.Tenant 0 true d t (baseSheet b.y g b.coat) :=
  ⟨b.base hg, Venue.stocked_fresh b.brief.stocked _, b.stays_base g b.coat, b.archive_base d t g⟩

abbrev next (i : ℕ) (mode : Bool) : ℕ := if mode then i else i + 1

abbrev post (i : Fin b.y.steps) (mode : Bool) : Lease := b.crew (next i mode) (!mode)

theorem post_good (i : Fin b.y.steps) (mode : Bool) : (b.post i mode).Good b.y b.j := by
  cases mode
  · exact b.lease_good i.isLt
  exact Sync.good_brush i (b.lease_good i.isLt.le)

theorem widens (i : Fin b.y.steps) (mode : Bool) : (b.crew i mode).Widens (b.post i mode) := by
  cases mode
  · exact Sync.widens_paint _ _ i
  exact Sync.widens_brush _ _ i

variable {b} {i : Fin b.y.steps} {mode : Bool}

theorem Tenant.widen (h : b.Tenant i mode d t s) :
    b.Campaign b.guestPlayer (b.post i mode) s :=
  h.campaign.widen (b.widens ..) (b.post_good ..)

theorem Tenant.step (h : b.Tenant i mode d t s) (hf : b.sched.Focus d k)
    {bid : Bid b.toVenue mode} (hb : bid.Funded (b.post i mode) i d)
    (hp : b.Passes s (bid.add i s) d u k) (hd : d ≤ d') (hu : t ≤ u) :
    b.Tenant (next i mode) (!mode) d' u (bid.add i s) where
  campaign := h.widen.add hf.start hb
  fresh := bid.fresh h.fresh hb.brush
  stays := bid.stays h.stays
  archive := h.archive.step hp hd hu hf

end Shop
end

/-!
# Reading campaign shots

While working on corrections we use Frame to read the Hamiltonian.
Earnings on-graph are also earnings in the actual readings, in both
directions. We can thus phrase optical and vacuum goals uniformly and
literally downstream of a receipt, and do fee accounting as with any
other prices.
-/

section
open ZoomCalc Credit Year Plate

variable [Request] [Design] [Forecast]

theorem trust_pos (y : Year) : 0 < trust y := by yearprice []

theorem trust_le (y : Year) : trust y ≤ y.tol := by yearprice []

variable [Zoom] [Pen.Press] [Pen.Chief]

namespace Shop
variable (b : Shop)

abbrev E (s : OrderSheet b.y) := (b.earn b.guestPlayer s).1
abbrev H (s : OrderSheet b.y) := (b.earn b.guestPlayer s).2

def shot (s : OrderSheet b.y) : Shot :=
  ⟨s.bed, fun v => Prize.issue (s.bed v) (b.E s v) (b.H s v)⟩

/-- Reading qualifications. -/
structure Screen (s : OrderSheet b.y) : Prop where
  bed (v x) : Price b.y.tol (s.bed v x - b.nom v x)
  real (v z) : z ∈ fullBand → (b.H s v z).im = 0
  frame (v) : ∃ w r, trust b.y ≤ r ∧ Prize.Frame w r (s.bed v) (fun z => (b.H s v z).re)

/-- At a target plate. -/
abbrev defect (P : Suite K) (s : OrderSheet b.y) (v : K) (z : Pt K) : KC :=
  b.H s v (shell (P v).target z)

namespace Screen
variable {b} {s s' : OrderSheet b.y} {t : Trim} {k : Rank}
variable {P : Suite K} {v : K} {z : Pt K}

variable [Silo.Warden.LowTheory]

theorem near (h : b.Screen s) (hz : z ∈ band) :
    Price (trust b.y) (Prize.N (s.bed v) z - b.view.energy v z) := by
  obtain ⟨_, _, _, f⟩ := h.frame v
  exact (b.ok.nom.healthy v z.1).root_lip (f.healthy _) hz ((h.bed v z.1).mono (trust_le _))

variable [Silo.Foyer.FrameTheory] [Plate.ShellTheory]

theorem nominal (h : b.Screen s) (v) (z) (hz : z ∈ band) :
    Price (trust b.y) ((b.shot s).graph v z - b.view.energy v z) := by
  obtain ⟨_, _, le, f⟩ := h.frame v
  exact ((f.price_read hz).mono le).sub_trans (h.near hz)

theorem error_iff (h : b.Screen s)
    (hp : b.view.Confidence P) (hz : b.sale.see t k v z) {q} :
    Price q ((P v).target z - (b.shot s).graph v z) ↔ Price q (b.defect P s v z) := by
  obtain ⟨_, _, _, f⟩ := h.frame v
  have hu : z ∈ band := unit_price hz.1
  have d := (h.near hu).sub_trans (Sale.see_confident (a := b.sale) (P := P) b.sight hp hz).sub_symm
  have dt := d.high (trust_pos _)
  have ht : Price 0 (-(P v).target z) := by
    simpa only [sub_sub_cancel] using ((f.exact_N hu).price.sub dt.price).neg
  have transfer : ∀ x : KC, x.im = 0 → (Price q x.re ↔ Price q x) := by
    rintro x hx
    refine ⟨fun hr => ?_, Price.re⟩
    have he : (x.re : KC) = x := KC.ext (KC.ofK_re _) ((KC.ofK_im _).trans hx.symm)
    exact he ▸ hr.ofK
  rw [← neg_add_eq_sub] at dt
  have hi := f.price_iff (p := q) hu dt
  rw [neg_add_eq_sub] at hi
  exact Iff.trans ⟨Price.sub_symm, Price.sub_symm⟩ (hi.trans
    (transfer _ (h.real v _ (Prize.hang_band hu ht))))

/-- Price a change at one location, including change to the fee
for the density and graph. -/
theorem fee (h : b.Screen s) (h' : b.Screen s') {q : ℝ} {x : K4}
    (bd : Price q (s.bed v x - s'.bed v x))
    (e : Price q (b.E s v x - b.E s' v x))
    (dh : ∀ p, ExactPrice 0 p → Price q (b.H s v (x, p) - b.H s' v (x, p))) :
    (b.shot s).Fee (b.shot s') q v x := by
  refine ⟨bd, e, fun ξ hu => ?_⟩
  obtain ⟨_, _, _, f⟩ := h.frame v
  obtain ⟨_, _, _, f'⟩ := h'.frame v
  have hx := (h.bed v x).sub_trans (h'.bed v x).sub_symm
  have hz : (x, ξ) ∈ band := unit_price hu
  apply f'.compare f hz (hx.high ((trust_pos _).trans_le (trust_le _)))
  have hd := (dh _ (f'.band_read hz)).re
  rw [KC.sub_re] at hd
  exact (show ∀ {u v : K}, v = 0 → Price q (u - v) → Price q u from
    fun hz => by rw [hz, sub_zero]; exact id) (f'.zero hz) hd

end Screen

/-! ## Trimmed correction goals

At a half step we ask for correction on the next zone, using
the trim mask `T` from a layout. Where its gate factor isn't 1,
the old error has to be priced already; we're beyond the previous
plume.
-/

variable {b} {P : Suite K} {s s' : OrderSheet b.y} {d : ℝ} {t u : Trim}
  {k : Rank} {L : Layout}

omit [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief] in
private theorem mask_charge {M : Type} [AddCommGroup M] [Module K M]
    [Prices M] [PriceGroup M] [PriceSMul K M]
    {a e : M} {w : ℝ} {g : K}
    (hg : Price 0 g) (he : g ≠ 1 → Price w e)
    (h : Price w (a - e + g • e)) : Price w a := by
  by_cases eq : g = 1
  · simpa only [eq, one_smul, sub_add_cancel] using h
  · have fee : Price w (g • e) := zero_add w ▸ hg.smul (he eq)
    simpa only [add_sub_cancel_right, sub_add_cancel] using (h.sub fee).add (he eq)

omit [Pen.Chief] in
theorem bound (b : Shop) : b.y.x ≤ 4 * toll b.z := by
  change b.sched.y.x ≤ 4 * toll b.sched.z
  rarith [b.sched.x_toll, toll_pos b.sched.z]

variable [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [Plate.ShellTheory]

theorem brush_win (hp : b.view.Confidence P) (hle : t ≤ u)
    (h : b.Screen s) (h' : b.Screen s') (hl : b.sale.Designed L t u k)
    (hwin : b.sale.Win P (b.shot s) t k d d)
    (hhi : b.sale.HighWin P (b.shot s) t k t (d + 4 * toll b.z))
    (he : ∀ v x, Price (d - b.y.x * c 160) (b.E s' v x - b.E s v x))
    (gate : K → K) (h0 : gate 0 = 1) (hg : ∀ x, Price 0 (gate x))
    (hc : ∀ v z, b.sale.see u k v z → L.W (v, z.1) = 0 → L.G v z = 0 →
      Price (d + b.y.x) (b.defect P s' v z - b.defect P s v z +
        gate (L.T (v, z.1)) • b.defect P s v z)) :
    b.sale.PaintWin P (b.shot s') u k d := by
  intro v x hx
  have hx' := b.sight.zone_mono hle le_rfl le_rfl hx
  constructor
  · have bd : d - b.y.x * c 160 ≤ d := by yearprice []
    change Price _ (b.E s' v x)
    rw [← sub_add_cancel (b.E s' v x) (b.E s v x)]
    exact (he v x).add ((hwin hx').1.mono bd)
  · intro ξ hξ hc'
    have hz : b.sale.see u k v (x, ξ) := ⟨hξ, hx, hc'⟩
    refine (h'.error_iff hp hz).mpr (mask_charge (hg _) ?_
      (hc _ _ hz (hl.waste.clear _ _ hx) (hl.angle_clear b.sight hz)))
    intro hn
    have hv := hhi hx' (hl.away (fun e => hn ((congrArg gate e).trans h0)))
    exact (h.error_iff hp hz).mp
      ((hv.2 ξ hξ (b.sight.bright_mono hle hc')).mono (by gcongr; exact b.bound))

theorem paint_win (hp : b.view.Confidence P) (hle : t ≤ u)
    (h : b.Screen s) (h' : b.Screen s') (hl : b.sale.Designed L t u k)
    (hwin : b.sale.PaintWin P (b.shot s) t k d)
    (hhi : b.sale.HighWin P (b.shot s) t k t (d + 4 * toll b.z))
    (gate : K → K) (h0 : gate 0 = 1) (hg : ∀ x, Price 0 (gate x))
    (he : ∀ v x, L.W (v, x) = 0 →
      Price (d + b.y.x) (b.E s' v x - b.E s v x + gate (L.T (v, x)) • b.E s v x))
    (hc : ∀ v z, b.sale.see u k v z →
      Price (d + b.y.x) (b.defect P s' v z - b.defect P s v z)) :
    b.sale.Win P (b.shot s') u k (d + b.y.x) (d + b.y.x) := by
  intro v x hx
  have hx' := b.sight.zone_mono hle le_rfl le_rfl hx
  constructor
  · refine mask_charge (hg _) (fun hn => ?_) (he _ _ (hl.waste.clear _ _ hx))
    have hv := hhi hx' (hl.away (fun e => hn ((congrArg gate e).trans h0)))
    exact hv.1.mono (by gcongr; exact b.bound)
  · intro ξ hξ hc'
    have hz : b.sale.see u k v (x, ξ) := ⟨hξ, hx, hc'⟩
    have he := (h.error_iff hp hz).mp ((hwin hx').2 ξ hξ (b.sight.bright_mono hle hc'))
    apply (h'.error_iff hp hz).mpr
    simpa only [sub_add_cancel] using (hc _ _ hz).add he

end Shop

namespace Shop
variable (b : Shop)

def Good (i : ℕ) (mode : Bool) (d : ℝ) (t : Trim) (r : Shot) : Prop :=
  ∃ s, b.Tenant i mode d t s ∧ r = b.shot s

omit [Pen.Chief] in
theorem nominal [Silo.Warden.LowTheory] : Joint b.sale.breadth b.view.energy :=
  let wd : b.dawn ≤ b.y.B0 := by yearprice []
  Prize.joint_N b.sale.breadth_pos.le b.ok.nom.healthy
    (b.ok.nom.mono (wd.trans b.sale.breadth_B)).width

end Shop
end

/-!
# Settling on a folio

Here we prepare the pass campaign, fulfill drive and Ward
obligations, peel after corrections, and issue the full gain,
including license against static-account receipts.

Two things we leave to the corrections:

* reading the **opening** frame;
* meeting the corrections contract while holding confidence
  in the plate.

Cf. ADS breact, localization and successive passes. Width and
accuracy details internal to the peeling itself are handled by
`Credit.FolioTheory`.
-/

section
namespace Shop
open scoped Ultra.Auction
open ZoomCalc Credit Year Rates

variable [Request] [Design] [Forecast] [Zoom] [Pen.Press]

/-! ## Drive service -/

variable (b : Shop)

/-- The surcharge in the prescription. -/
abbrev surcharge : ℝ := b.y.f * Design.c 180

theorem surcharge_pos : 0 < b.surcharge := by yearprice []

theorem cap_bleed : 2 * (b.surcharge + b.world.w + b.y.x * c 177) ≤ toll b.z := by
  have hz : b.z.x = b.y.f := b.ok.long.2
  change 2 * (b.surcharge + b.z.x * c 191 + b.y.x * c 177) ≤ _
  rw [hz]
  exact le_trans (show _ ≤ 10^30 * b.y.p b.j by yearprice []) b.sched.gap.le

theorem buffer_ward : b.view.buffer ≤ b.world.w := by
  have hz : b.z.x = b.y.f := b.ok.long.2
  change 1000 * b.y.B0 ≤ b.z.x * c 191
  rw [hz]
  yearprice []

private theorem w_pos : 0 < b.world.w :=
  (show 0 < b.view.buffer by change 0 < 1000 * b.y.B0; yearprice []).trans_le b.buffer_ward

private theorem cap_pos : 0 < b.y.x * c 177 := by yearprice []

variable {b} {d : ℝ} {k : Rank} {t : Trim} {s : OrderSheet b.y}

section Ward
variable [Stave.Theory] [Stave.ShadeTheory]

theorem Archive.ward (h : b.Archive d t s)
    {q : ℝ} (ht : b.sched.Ticket d k (q + b.surcharge)) (v) :
    b.Ward s v (b.Zone t k v) q :=
  have hs : q ≤ b.z.stop k := (le_add_of_nonneg_right b.surcharge_pos.le).trans ht.budget
  { wide := fun _ hx => (disc_anti b.buffer_price).trans (b.sight.zone_stable hx)
    cold := fun _ hx => b.brief.cold v ⟨b.sight.zone_scan hx.1, hx.2⟩
    ceiling := by aprice [hs, stop_le b.z k, P_max b.z k, P_pos b.z k]
    pale := fun _ hc _ hx => h ht _ hc v _ hx
    ahead := fun c hc => (le_or_gt c.rank k).imp (b.clean_ahead t k v hc)
      (fun hk => by aprice [hs, skip b.z hk, stop_pos b.z k]) }

theorem Archive.peel (h : b.Archive d t s) (k v) :
    b.Ward s v (b.Zone t k v) (b.sale.balance k + b.world.w) := by
  apply h.ward
  have le : b.sale.balance k + b.world.w + b.surcharge ≤ b.sched.target k - 4 * toll b.z := by
    rarith [b.sched.target_exit k, toll_pos b.z, b.cap_pos, b.cap_bleed]
  exact ⟨by rarith [le, toll_pos b.z], fun _ => le⟩

theorem Archive.paint (h : b.Archive d t s) (hf : b.sched.Focus d k) (v) :
    b.Ward s v (b.Zone t k v) (d + b.y.x * c 177) :=
  h.ward
    ⟨by rarith [hf.active, b.cap_bleed, toll_pos b.z, b.w_pos],
     fun g => False.elim (hf.active.not_ge g)⟩ v

end Ward

/-! ## Clearance and quiet -/

open Plate
variable (b)

theorem clearAt {v z} (hz : Query b.geo b.j v z) {c} (hc : c ∈ b.active b.j) :
    (b.view.now c).ClearAt v (shell (b.view.energy v) z) :=
  let h := Parcel.mem_active.mp hc
  (b.sight.plays _ h.1).clear (h.2.symm ▸ hz)

theorem glass [Stave.Theory] {v z} (hz : Query b.geo b.j v z) :
    b.GlassReady v z where
  pad _ hc e hp := mem_nhdsZ.mpr ((b.clearAt hz hc).hard e hp)
  mast _ hc ht hm := mem_nhdsZ.mpr
    ((b.clearAt hz hc).tile
      (((b.ok.now_cell (Parcel.mem_active.mp hc).1).quality.rich (fun _ => v)).tiled.symm.trans ht)
      hm)

theorem subdued {v x} (h : b.view.Quiet v x) (i) :
    b.Subdued (b.lease i) v x where
  air _ hx := b.sight.air_away (b.sight.not_air h) (disc_anti b.buffer_ward hx)
  pad _ hc e := lt_trans (h.pad _ (Parcel.mem_active.mp hc).1 e) (by norm_num)
  mast _ hc := lt_trans (h.mast _ (Parcel.mem_active.mp hc).1) (by norm_num)

/-! ## Static receipts at stage boundaries -/

omit [Request] [Design] [Forecast] [Pen.Press] in
private theorem fee {r s : Shot} {p v x}
    (h : Close p (r.prize v) (s.prize v))
    (h' : Price p (r.bed v x - s.bed v x)) :
    r.Fee s p v x :=
  ⟨h', h.density x, fun ξ hu => h.graph (x, ξ) (unit_price hu)⟩

variable [Pen.Chief]

abbrev rule := Validates b.toParcel b.guestPlayer b.coat

abbrev openShot (g : Film) := b.shot (baseSheet b.y g b.coat)

/-- Era entry: spend a through receipt to read the base sheet,
without air. -/
theorem opening [FolioTheory]
    (hr : b.guestPlayer.FolioReady) {o : Shot} (hg : b.Sound (b.y.aim b.j 0) o.bed)
    (hs : b.rule (b.through b.j) o) :
    Trail b.view b.z (b.openShot o.bed) o b.z.cap := by
  let l : Lease := { b.lease 0 with air := fun _ => ∅ }
  have good : l.Good b.y b.j :=
    { b.lease_good (Nat.zero_le _) with
      open_compl := fun _ _ _ => ⟨0, fun _ _ h => h⟩ }
  have h := Venue.Campaign.base b.ok b.brief.ready good (hg.mono b.opening_width) b.brief.stocked
  have cl := h.entry hr (fun _ => rfl)
  have he : (b.openShot o.bed).bed = o.bed := by
    simp [openShot, shot, baseSheet, OrderSheet.bed]
  have pay (v x) : (b.openShot o.bed).Fee o b.z.cap v x :=
    fee (cl _ _ (hs v)) (by rw [he, sub_self]; exact Price.zero)
  exact ⟨pay, fun _ => pay .., fun _ => by rw [he]⟩

abbrev Settlement (i : ℕ) (s : OrderSheet b.y) (f : Shot) :=
  b.Exit b.guestPlayer (b.lease i) b.coat s f.bed f.prize

namespace Settlement
variable {b} {i : ℕ} {f : Shot}

theorem license (h : b.Settlement i s f) :
    License b.toParcel b.rule b.j.castSucc f :=
  ⟨h.sound.mono (vintage_after ..), h.slip, fun _ _ hu v _ =>
    fee (h.compare _ _ (hu v)) (show Price _ (_ - f.bed _ _) by simp)⟩

theorem trail (h : b.Settlement i s f) :
    Trail b.view b.z f (b.shot s) b.burden where
  fee v x := fee (h.close _) (h.change v x)
  quiet hq :=
    let hs := b.subdued hq i
    { bed := by erw [(h.quiet _ _ hs).1, sub_self]; exact Price.zero
      density := by erw [(h.quiet _ _ hs).2, sub_self]; exact Price.zero
      graph := fun _ hu => h.quiet_graph _ _ (unit_price hu) hs }
  still hq := (h.quiet _ _ (b.subdued hq i)).1

variable {P : Suite K} {o : Shot}

omit [Pen.Chief] in
private theorem burden_price (b : Shop) : b.sale.capital ≤ b.burden := by
  change 9/10 * b.y.cheap b.j ≤ 0.97 * b.y.cheap b.j
  aprice [cheap_pos b.y b.j]

omit [Pen.Chief] in
private theorem capital_price (b : Shop) : b.sale.capital ≤ 50 * b.y.p b.j := by
  change 9/10 * b.y.cheap b.j ≤ _
  rarith [(cheap_P b.y b.j).1, cheap_pos b.y b.j]

variable [Stave.Theory] [Stave.ShadeTheory] [ArcTheory]

/-- Carry the plate along the peel. Density accuracy is kept by
Ward recovery, optical accuracy by clearance at the query,
allowing trim to use buffered accuracy. -/
theorem carry (h : b.Settlement i s f)
    (hp : ReadyPlate b.view (b.y.aim b.j 0) P) (hc : b.view.Confidence P)
    (ha : b.Archive d t s) (ht : t ∈ b.sched.window)
    (hs : Trail b.view b.z (b.shot s) o (50 * b.y.p b.j))
    (hw : ∀ k, b.sale.Win P (b.shot s) t k (b.sched.frozen k) (b.sched.frozen k)) :
    ∃ Q, b.sale.DepositAfterPeel o P f Q := by
  obtain ⟨Q, hQ, m⟩ := h.bridge (hp.works.mono (b.y.page_lt (aim_lt_guard _) _ _).le)
  have ht' : Turn b.view Q P b.burden :=
    ⟨m.same, m.s, m.target, fun hz hq => m.flat hz (b.subdued hq i)⟩
  refine ⟨Q, {
    confident := hc
    trail := (h.trail.mono (burden_price _)).trans (hs.mono (capital_price _))
    turn := ht'.mono (burden_price _)
    plate := ⟨hQ, fun p => m.keep p (hp.period p)⟩
    graph := h.joint.mono b.sale.breadth_graph
    period := h.like _ _ _ _
    ahead := fun k => Sale.cash b.sight b.brief.margin (hw k) ht
      (fun v => h.ward v _ _ _ (ha.peel k v) le_rfl) ?_ }⟩
  intro v z hz fit
  exact m.fit hz.unit (bank_cap ..) (b.glass hz)
    (fun y hy => fit y (disc_anti b.buffer_ward hy.2) hy.1)
    z ⟨hz.unit, mem_disc_self⟩

end Settlement

/-! ## Run a campaign -/

/-- Corrections contract. -/
structure Service : Prop where
  opening (g) : b.Sound (b.y.aim b.j 0) g → b.Screen (baseSheet b.y g b.coat)
  sell (P) : ReadyPlate b.view (b.y.aim b.j 0) P → b.view.Confidence P →
    b.sale.Corrections P b.Good

variable {b}
variable [FolioTheory] [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [Plate.ShellTheory]
  [Stave.Theory] [Stave.ShadeTheory] [Silo.Incidence.Theory] [Plate.Theory]
  [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]

theorem Service.advances (h : b.Service) (hr : b.guestPlayer.FolioReady) :
    b.Advances b.rule := by
  intro o P hg hs hp ac
  have op := b.opening hr hg hs
  have hc := b.sale.confident b.sight ac op (h.opening _ hg).nominal
  obtain ⟨i, d, t, ht, _, ⟨s, tenant, rfl⟩, tr, hw⟩ := b.sale.sell b.sight ac
    (fun _ _ => ⟨_, ⟨_, b.enter hg, rfl⟩, op⟩) (h.sell P hp hc)
  have pay : ∃ f, b.Settlement i s f :=
    let ⟨g, u, hg⟩ := tenant.campaign.peel hr tenant.stays
    ⟨⟨g, u⟩, hg⟩
  obtain ⟨f, hf⟩ := pay
  obtain ⟨Q, carry⟩ := hf.carry hp hc tenant.archive ht tr hw
  exact carry.settle hf.license ac b.wax b.nominal

end Shop
end

/-!
# Offers

Putting the Pass geometry in place at a step, with coverage as
requested for both kinds of splittings.
-/

section
namespace Shop
open ZoomCalc Credit Year Plate

variable [Request] [Design] [Forecast] [Zoom] [Pen.Press]
variable {b : Shop}

/-- Spatial mask uniformity for the buyer. -/
theorem mask_uniform {P Q F} (h : b.view.Mask P Q F) :
    UniformZ (1e6 * b.y.B0) F := by
  rw [show (1e6:ℝ) = 10^6 by norm_num]
  exact h.uniform

theorem mask_jumps {P Q F} (h : b.view.Mask P Q F)
    {v v' t θ} (hj : b.group.Jump v v' t θ) (x) :
    F (v', (Rotate.Iso.az t θ).pos x) = F (v, x) :=
  Eq.symm (h.honors ⟨_, _, hj, (shift_pos ..).symm⟩)

variable [Pen.Chief]

/-- Half of a correction (we inherit layout for this half). -/
structure Offer (b : Shop) (mode : Bool) extends Layout where
  i : Fin b.y.steps
  d : ℝ
  k : Rank
  t : Trim
  u : Trim
  P : Suite K
  s : OrderSheet b.y
  folio : b.guestPlayer.FolioReady
  focus : b.sched.Focus d k
  trim : t < u
  plate : ReadyPlate b.view (b.y.aim b.j 0) P
  confident : b.view.Confidence P
  tenant : b.Tenant i mode d t s
  high : b.sale.HighWin P (b.shot s) t k t (d + 4 * toll b.z)
  design : b.sale.Designed toLayout t u k

namespace Offer
variable {mode : Bool} (p : Offer b mode)

/-- Waste-trim demand mask, optical query and safe region. -/
def tray : Pass.Tray where
  waste := p.W
  need := {z | p.W z < 0.99 ∧ p.T z < 0.99}
  query := {z | b.sale.see p.u p.k z.1.1 (z.1.2, z.2)}
  safe := span (b.view.plume p.u b.j)

variable {v : K} {x : K4} {ξ : KV 3}

theorem want (low : p.W (v, x) < 0.99) : x ∈ b.Zone p.t p.k v :=
  p.design.zone b.sight (low.trans (by norm_num : (0.99:K) < 1)).ne

private theorem route :
    Pass.Route p.tray b.toVenue (b.sale.plea p.toLayout) p.barrier where
  b := rfl
  lattice := rfl
  nom := rfl
  need _ h :=
    have cut : (0.99:K) < 1 := by norm_num
    p.design.demand b.sight (h.1.trans cut).ne (h.2.trans cut).ne
  waste h := by change _ ≤ p.W _; rw [p.design.waste_paid h]; norm_num
  coverage := p.design.cover
  range := p.design.barrier.range
  jumps := fun _ _ _ _ => mask_jumps p.design.barrier
  uniform := mask_uniform p.design.barrier
  safe := p.design.barrier.dense _ _
  thru _ _ _ h :=
    let ⟨a, ha, shine, canvas, line⟩ := h
    ⟨a, ha, shine, canvas, fun s hs => p.design.barrier.clear _ _ (line s hs)⟩

private theorem apron (w : b.Wings) {z a}
    (hz : z ∈ (b.gear w.1).band (-1) 1)
    (hs : 0.05 ≤ (b.wing w v).shine a.1)
    (hc : 0.05 ≤ (b.wing w v).canvas a) :
    Pass.Apron b.toVenue w v z a p.W :=
  let i := w.1.val
  let ⟨hi, he⟩ := Parcel.mem_active.mp w.1.property
  have lit : (b.view.now i).Lit v w.2 z a := ⟨hz, hs, hc⟩
  let play := b.sight.plays _ hi
  let focus := play.focused lit
  { bare := b.brief.bare i hi lit
    clean := fun low => play.clean lit
      (b.sight.zone_test he.le (p.want (low.trans (by norm_num))))
    low := focus.1
    exactPrice := focus.2.1
    hard := focus.2.2 }

private theorem clear (w : b.Wings) (h : ((v, x), ξ) ∈ p.tray.query) :
    (b.view.now w.1).ClearAt v (x, Pass.ray b.toVenue v x ξ) :=
  b.clearAt (b.sale.see_query b.sight h) w.1.property

private theorem waste_zero (h : ((v, x), ξ) ∈ p.tray.query) : p.tray.waste (v, x) = 0 :=
  p.design.waste.clear _ _ h.2.1

theorem manifest [Silo.Warden.LowTheory] : Pass.Manifest p.tray b.toVenue where
  ok := {
    range := p.design.waste.range
    uniform := mask_uniform p.design.waste
    jumps := fun _ _ _ _ => mask_jumps p.design.waste
    query := fun h => ⟨h.1, (p.waste_zero h).trans_le (by norm_num)⟩
    ray_exact := fun h =>
      let hu := unit_price h.1
      Prize.hang_band hu ((b.ok.nom.healthy _ _).root_exact hu).price.neg
    ray_quad := fun _ => (b.ok.nom.healthy _ _).root_quad _ }
  route := ⟨_, _, p.route⟩
  jac h := b.brief.invertible _ (b.sight.zone_scan (p.want h))
  apron w _ _ _ := p.apron w
  hard w _ _ _ h := (p.clear w h).hard w.2
  tile w _ _ _ h ht hm := (p.clear w h).tile ht (le_trans (by norm_num) hm)

end Offer
end Shop
end

/-!
# Corrections

We buy two half-step corrections as appropriate to a legal offer
and account for drives, leakage and fulfillment.
-/

section
namespace Shop
open ZoomCalc Credit Year Plate

variable [Request] [Design] [Forecast] [Zoom] [Pen.Press] [Pen.Chief]
variable {b : Shop} {mode : Bool}

section
variable [Silo.Warden.LowTheory] [Credit.Theory] [FolioTheory]

/-- Reading is well-conditioned around the nominal graph. -/
theorem screen {s l} (h : b.Campaign b.guestPlayer l s)
    (hr : b.guestPlayer.FolioReady) :
    b.Screen s where
  bed := h.bed_sound.now
  real v _ hz := h.turns.real_ham v hz
  frame v :=
    have h1 : trust b.y ≤ b.z.x := by rw [show b.z.x = b.y.f from b.ok.long.2]; yearprice []
    have h2 : b.z.x ≤ b.z.reserve := by yearprice []
    ⟨_, _, h1.trans h2, (h.film hr).frame v⟩

end

namespace Offer

/-- A bought bid in a half-step offer. -/
abbrev Purchase (p : Offer b mode) (bid : Bid b.toVenue mode) :=
  Sync.Tender p.tray (b.post p.i mode) p.i p.d bid

namespace Purchase
variable {p : Offer b mode} {bid : Bid b.toVenue mode}

theorem pass [CentsTheory] [Stave.Theory] [Stave.ShadeTheory] (h : p.Purchase bid) :
    b.Passes p.s (bid.add p.i p.s) p.d p.u p.k := by
  intro c hc v x q hh hp X
  refine CentsTheory.pale b.ok (b.post_good ..) h.funded (fun _ => .inr ?_) (hp X)
  refine hh.imp_right fun hx => ⟨h.idles v x ?_, fun _ _ _ => b.tidy hx hc⟩
  exact (p.design.waste.clear _ _ hx).trans_le (by norm_num)

theorem step [CentsTheory] [Stave.Theory] [Stave.ShadeTheory]
    (h : p.Purchase bid) {d'} (hd : p.d ≤ d') :
    b.Tenant (next p.i mode) (!mode) d' p.u (bid.add p.i p.s) :=
  p.tenant.step p.focus h.funded h.pass hd p.trim.le

theorem award [CentsTheory] (h : p.Purchase bid) :
    Award bid b.guestPlayer p.s p.i p.d :=
  CentsTheory.award p.tenant.widen p.tenant.fresh p.focus.start h.funded

theorem screen [Silo.Warden.LowTheory] [Credit.Theory] [FolioTheory]
    (h : p.Purchase bid) :
    b.Screen (bid.add p.i p.s) :=
  Shop.screen (p.tenant.widen.add p.focus.start h.funded) p.folio

variable {v : K} {x : K4}

/-- Change fee outside plume will benefit from confinement.
The safe region used in screening is precisely that plume. -/
theorem shadow (h : p.Purchase bid) :
    bid.Screened v (b.view.shadow p.u b.j v)ᶜ :=
  (h.screened v).mono fun _ hx hp => hx (b.sight.plume_shadow hp)

theorem quiet (h : p.Purchase bid) (hx : x ∉ b.view.plume p.u b.j v) :
    bid.soft v x = 0 :=
  (h.screened v).soft x hx

theorem bed :
    (bid.add p.i p.s).bed v x - p.s.bed v x = bid.soft v x :=
  congrFun (congrFun (bid.bed p.tenant.fresh) v) x

variable [Silo.Warden.LowTheory] [Credit.Theory] [FolioTheory]
  [Silo.Foyer.FrameTheory] [ShellTheory]

theorem fee (h : p.Purchase bid) {q U}
    (hx : x ∈ U)
    (hw : Head.WorthOn v U q (bid.change b.guestPlayer p.s p.i))
    (hs : Price q (bid.soft v x)) :
    (b.shot (bid.add p.i p.s)).Fee (b.shot p.s) q v x :=
  h.screen.fee (Shop.screen p.tenant.campaign p.folio)
    (by rw [bed]; exact hs)
    (hw.fst x hx)
    (fun ξ => hw.snd (x, ξ) hx)

variable [CentsTheory]

/-- Hence the three-tier leakage estimate for the whole shot change. -/
theorem leak (h : p.Purchase bid) :
    b.sale.Leak (b.shot (bid.add p.i p.s)) (b.shot p.s) p.u p.d where
  fee v x := by
    change Shot.Fee _ _ (p.d - b.y.p b.j) _ _
    refine h.fee (Set.mem_univ x) (h.award.change.mono ?_).on
      ((h.funded.soft.price v x).mono (sub_le_sub_left (by yearprice []) _))
    rw [wageFloor]
    split <;> exact sub_le_sub_left (by yearprice []) _
  outside {v x} hx :=
    h.fee (U := (b.view.plume p.u b.j v)ᶜ) hx
      (h.award.leak (b.core_guard _) (h.screened v))
      (by rw [h.quiet hx]; exact Price.zero)
  far {v x} hx :=
    h.fee (U := (b.view.shadow p.u b.j v)ᶜ) hx
      (h.award.stay (b.rim_guard _) h.shadow).on
      (by rw [h.shadow.soft x hx]; exact Price.zero)
  still hx := sub_eq_zero.mp (bed.trans (h.shadow.soft _ hx))

end Purchase

variable (p : Offer b mode)

abbrev target (z : Sync.Point) := (p.P z.1.1).target (z.1.2, z.2)
abbrev mask (z : Sync.Point) := p.G z.1.1 (z.1.2, z.2)

theorem confident_gap (t : Trim) {z} (h : b.sale.see t p.k z.1.1 (z.1.2, z.2)) :
    Sync.Gap b.toVenue p.target z :=
  Sale.see_confident (a := b.sale) (P := p.P) b.sight p.confident h

theorem setup [Silo.Warden.LowTheory] :
    Sync.Setup b.toVenue p.tray p.T p.target where
  manifest := p.manifest
  range := p.design.trim.range
  uniform := mask_uniform p.design.trim
  jumps := fun _ _ _ _ h => mask_jumps p.design.trim h
  need _ x y := ⟨x, y⟩
  gap := p.confident_gap p.u

omit [Pen.Chief] in
private theorem clear_mask {r : ℝ} {F : Family K}
    (hr : r ≤ b.y.aim b.j 1000)
    (hl : LiftsOn (Function.uncurry F) familyBand)
    (hh : ∀ z ∈ familyBand, Hol (Function.uncurry F) (disc r z))
    (hp : ∀ {v v' t θ}, b.group.Jump v v' t θ → ∀ z ∈ band, F v' (spiral t θ z) = F v z) :
    Sync.Clear b.toVenue (fun z => F z.1.1 (z.1.2, z.2)) where
  aperture :=
    (show Sync.Aperture r r _ from {
      lifts := hl.comp (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id)))
        (fun _ hz => unit_price hz)
      hol := fun z hz => (hh (z.1.1, z.1.2, z.2) (unit_price hz)).comp
        (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))) fun _ hy =>
          hy.1.fst.pair (hy.1.snd.pair hy.2.1)
    }).mono hr hr
  jumps {_ v' t θ} h x ξ ξ' hu _ e :=
    have eq : twist θ ξ = ξ' := (congrArg ksp e).trans (ksp_ktx ..)
    have hs : spiral t θ (x, ξ) = ((Rotate.Iso.az t θ).pos x, ξ') :=
      Prod.ext (shift_pos ..) eq
    (congrArg (F v') hs.symm).trans (hp h (x, ξ) (unit_price hu))

theorem mask_clear : Sync.Clear b.toVenue p.mask :=
  let h := p.design.shade
  clear_mask (b := b) (by
    change 10^6 * b.y.B0 ≤ _
    yearprice [b.y.width_gap (aimPage b.j) 0 1000]) h.lifts h.hol h.period

theorem target_clear [Plate.Theory] : Sync.Clear b.toVenue p.target :=
  let h := p.plate.works.target
  clear_mask (b := b) (b.y.width_mono _ (Nat.zero_le _)) h.lifts h.hol
    (fun hj z hz => (congrArg _ (spiral_rigid _ _ z)).trans
      (p.plate.like_target hj z (band_subset_slit hz)))

theorem body [Stave.Theory] [Stave.ShadeTheory]
    (hw : b.sale.PaintWin p.P (b.shot p.s) p.t p.k p.d) :
    Sync.Body b.toVenue p.tray p.T p.s (b.earn b.guestPlayer p.s) p.d where
  core v :=
    ⟨_, p.tenant.archive.paint p.focus v,
      fun _ h => p.want h, fun _ h => (hw h).1⟩
  collar _ _ h t _ :=
    let hx := p.high (p.want h) (p.design.away
      (lt_trans (by norm_num) t).ne')
    have hp : b.y.x * c 178 ≤ b.y.p b.j := by yearprice []
    have hg : 10^30 * b.y.p b.j < toll b.z := b.sched.gap
    hx.1.mono (by rarith [hp, hg, toll_pos b.z])

variable [Silo.Warden.LowTheory] [Credit.Theory] [FolioTheory]
  [Silo.Foyer.FrameTheory] [ShellTheory]

theorem paid
    (hw : b.sale.Win p.P (b.shot p.s) p.t p.k p.d p.d)
    {z} (h : b.sale.see p.t p.k z.1.1 (z.1.2, z.2)) :
    Price p.d (Sync.invoice (b.earn b.guestPlayer p.s) p.target z) :=
  ((screen p.tenant.campaign p.folio).error_iff p.confident h).mp
    ((hw h.2.1).2 z.2 h.1 h.2.2)

theorem view [Plate.Theory] (hw : b.sale.Win p.P (b.shot p.s) p.t p.k p.d p.d) :
    Sync.View b.toVenue p.tray (b.view.air b.j) p.T p.target p.mask
      (b.earn b.guestPlayer p.s) p.d where
  target := p.target_clear
  mask := p.mask_clear
  range _ _ := p.design.shade.range _ _
  wedge z hz w _ g :=
    have cut : (0.99:K) < 1 := by norm_num
    have h : b.sale.see p.t p.k z.1.1 (z.1.2, z.2) :=
      p.design.seen b.sight hz (w.trans cut).ne (g.trans cut).ne
    ⟨p.confident_gap p.t h, p.paid hw h⟩
  safe _ _ := fun hx => Scene.Sight.plume_air (t := p.u) hx

end Offer

/-! ## Winning corrections -/

namespace Offer

omit [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief] in
private theorem gate : Sync.gate 97 0 = 1 :=
  Sync.gate_one (by norm_num)

private theorem shutter (p : Offer b mode) (v z)
    (w : p.W (v, z.1) = 0) (g : p.G v z = 0) :
    Sync.shutter 97 p.tray.waste p.T p.mask ((v, z.1), z.2) = Sync.gate 97 (p.T (v, z.1)) := by
  change Sync.gate _ (p.W (v, z.1)) * _ * Sync.gate _ (p.G v z) = _
  rw [w, g, gate, one_mul, mul_one]

variable [Silo.Warden.LowTheory] [Credit.Theory] [FolioTheory]
  [Silo.Foyer.FrameTheory] [ShellTheory]
  [CentsTheory] [Stave.Theory] [Stave.ShadeTheory] [Sync.BrushTheory]

/-- Buy a paint correction, retaining the optical price. -/
theorem paint (p : Offer b false)
    (hw : b.sale.PaintWin p.P (b.shot p.s) p.t p.k p.d) :
    ∃ r, b.Good (p.i.val + 1) true (p.d + b.y.x) p.u r ∧
      b.sale.Leak r (b.shot p.s) p.u p.d ∧
      b.sale.Win p.P r p.u p.k (p.d + b.y.x) (p.d + b.y.x) := by
  obtain ⟨bid, h, c, e⟩ := Sync.BrushTheory.paint (i := p.i)
    p.setup p.tenant.campaign p.tenant.fresh p.focus.start p.folio (p.body hw)
  change p.Purchase bid at h
  refine ⟨_, ⟨_, h.step (le_add_of_nonneg_right b.y.pos.le), rfl⟩, h.leak,
    paint_win p.confident p.trim.le (screen p.tenant.campaign p.folio)
      h.screen p.design hw p.high _ gate (Sync.gate_price _) ?_
      (fun v z hz => c ((v, z.1), z.2) hz)⟩
  intro v x low
  exact e _ _ (low.trans_le (by norm_num))

/-- Buy a brush correction first; account for its effect on density. -/
theorem brush [Plate.Theory] (p : Offer b true)
    (hw : b.sale.Win p.P (b.shot p.s) p.t p.k p.d p.d) :
    ∃ r, b.Good p.i false p.d p.u r ∧ b.sale.Leak r (b.shot p.s) p.u p.d ∧
      b.sale.PaintWin p.P r p.u p.k p.d := by
  obtain ⟨bid, h, corr⟩ := Sync.BrushTheory.brush (i := p.i)
    p.setup p.tenant.campaign p.tenant.fresh p.focus.start (p.view hw)
  change p.Purchase bid at h
  refine ⟨_, ⟨_, h.step le_rfl, rfl⟩, h.leak,
    brush_win p.confident p.trim.le (screen p.tenant.campaign p.folio)
      h.screen p.design hw p.high ?_ _ gate (Sync.gate_price _) ?_⟩
  · intro v x
    exact (h.award.change.fst v x).mono
      (show _ ≤ p.d - b.y.x * c 159 from sub_le_sub_left (by yearprice []) _)
  · intro v z hz w g
    have pay := corr ((v, z.1), z.2) hz
    rw [p.shutter v z w g] at pay
    exact pay

end Offer

variable [Silo.Warden.LowTheory] [Credit.Theory] [FolioTheory]
  [Silo.Foyer.FrameTheory] [ShellTheory] [Plate.Theory]
  [CentsTheory] [Stave.Theory] [Stave.ShadeTheory] [Sync.BrushTheory]
  [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]

/-- The two purchases give corrections service. -/
theorem service (hr : b.guestPlayer.FolioReady) : b.Service where
  opening _ hg := screen (b.base hg) hr
  sell P hp hc := by
    constructor
    · rintro i d k t u _ hf hv ⟨s, h, rfl⟩ hw hh
      obtain ⟨L, hl⟩ := b.sale.design b.wax b.brief.margin b.brief.coverage hv k
      exact Offer.brush ⟨L, i, d, k, t, u, P, s, hr, hf, hv.lt, hp, hc, h, hh, hl⟩ hw
    · rintro i d k t u _ hf hv ⟨s, h, rfl⟩ hw hh
      obtain ⟨L, hl⟩ := b.sale.design b.wax b.brief.margin b.brief.coverage hv k
      exact Offer.paint ⟨L, i, d, k, t, u, P, s, hr, hf, hv.lt, hp, hc, h, hh, hl⟩ hw

end Shop
end

section
open ZoomCalc

/-- Activation engine. -/
theorem production [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]
    [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [Plate.ShellTheory]
    [Stave.Theory] [Stave.ShadeTheory] [Silo.Incidence.Theory] [Plate.Theory]
    [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
    [Tone.InviteTheory] [Credit.Theory] [Credit.FolioTheory] [Credit.CentsTheory]
    [Sync.BrushTheory] :
    Theory where
  activate h hr hs ho :=
    payout h hs ho (fun _ _ _ _ => (Shop.service hr).advances hr)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Act.production

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act
