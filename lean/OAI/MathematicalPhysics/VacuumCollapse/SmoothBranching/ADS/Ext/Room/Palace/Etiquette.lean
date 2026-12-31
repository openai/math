module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace.Booth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomPalaceStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerDocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.RSiloInvoiceGuarantee
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace.Festival
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Docket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastChorus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope.Era
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Pier
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterTally
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.FoyerFacing

/-!
# Preparing annual comparisons across the relay

Putting together annual and synthetic solvers for renewal
on exposure zones (ADS `rattach`). We do this by:

* Tandem: cutting up bundles for invoice comparison;
* Etiquette: erasure logic using relay geometry;
* Quartz: geography of zones for these comparisons,
  also those at startup.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
# Tandem: Comparing a bundle of annual plans and a synthetic solve

The two solves take place in rather different settings; we need very
accurate comparison (the overlap of a renewal with the annual plans).

* Cut down the bundle exactly to the cells of the synthetic program.
* Cross to that cut bundle by local comparison of pens. This retains the
  calendar logic: e.g., at renewal, the bundle uses actual portfolios and
  masks chosen for the two years, not new synthetic choices.
* Compare the two annual calls through their invoices, erasing the
  remaining cells wholesale on a sufficiently wide region. Compare the
  projected energies as well using realness.

This is one way to "splice" two-stand programs even if the annual
plan includes a one-off packet outside these stands (the guest).
-/

section

open Ultra ZoomCalc Lantern Marshal Silo Crown

variable [Request] [Design] [Forecast] [Block]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
variable [Zoom]

abbrev cut (b : Bundle) (cs : Cells) : Bundle :=
  { b with slow := cs .now, fast := cs .ahead, guest := false }

def desks (b : Bundle) : Cells
  | .now => b.slow
  | .ahead => b.fast

def panelAt (b : Bundle) (v : K) (s : Stand) (a : Year.Cell) : Invoice.Panel :=
  ⟨s.year b.mile, a, b.stage (b.l v) (b.l' v) s, Call.ink (b.coat v) s a⟩

/-- Screen read from a bundle. Prize literally that of the bundle. -/
def playing (b : Bundle) (v : K) : Film :=
  ⟨⟨b.g v,b.Hre v⟩,b.E v⟩

theorem playing_prize (b : Bundle) (v : K) : (playing b v).prize = b.prize v := rfl

/-- Both densities and energies will be compared to a synthetic solve. -/
def admission (b : Bundle) (v : K) : CallTicket where
  bed := b.g v
  estate x := (b.E v x).map KC.re
  energy := b.Hre v
  lam := b.Λ

variable {b : Bundle} {ν : K → K} {e : Spacing K} {y : Year}

theorem admission_eq [Foyer.Seal] (h : b.Quote ν e y) (v : K) :
    showFilm (admission b v) = playing b v := by
  rw [showFilm,playing]
  congr 1
  funext x
  ext i j
  · exact KC.ofK_re _
  · refine (KC.ofK_im _).trans ?_
    have q : -(b.E v x i j).im = _ := (KC.conj_im _).symm.trans
      (congrArg KC.im (h.real_E v x i j))
    linarith only [q]

theorem playing_good [Foyer.Seal] (h : b.Quote ν e y) (v : K) :
    Good (playing b v).toScreen :=
  ⟨_,_,h.film.frame v⟩

omit [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker] in
theorem cut_ready {cs : Cells} (h : b.Ready false) (sub : cs ≤ desks b) :
    (cut b cs).Ready false where
  slow := (sub .now).trans h.slow
  fast := (sub .ahead).trans h.fast
  empty := by simp
  lambda := h.lambda
  healthy := h.healthy
  width := h.width
  coat i hi := h.coat i (sub _ hi)
  now ht := h.now (ht.mono (sub _))
  ahead ht := h.ahead (ht.mono (sub _))
  warm := fun h => Bool.noConfusion h

/-- Pay a crown directly for the cut cells. -/
def token (b : Bundle) (cs : Cells) (v : K) : Marshal.Foreign where
  toCallTicket := admission (cut b cs) v
  cells := cs
  m := b.mile
  stage := b.stage (b.l v) (b.l' v)
  prog := Call.ink (b.coat v)

theorem token_panel (b : Bundle) (cs : Cells) (v) :
    (token b cs v).panel = panelAt b v := rfl

theorem token_film (b : Bundle) (cs : Cells) (v) :
    (token b cs v).film = ((cut b cs).E v,(cut b cs).H v) := by
  have := (token b cs v).cells.no_guest
  have vg : (cut b cs).visitor = (fun h => (this h).elim) :=
    funext fun h => (this h).elim
  unfold Bundle.E Bundle.H Call.E Call.H Call.screen
  rw [vg]; rfl

def paidFor (t : Foreign) : Prop :=
  ∃ (σ β ρ : Type) (_ : Finite σ) (a : Agency t.cells.plan σ β ρ), ∃ u f c,
    Finite ρ ∧ t.Credit a u f c

variable {U : Set (KV 4)} {cs : Cells} {v : K}

/-- Control of both nominations at a year's width, even for a pair. -/
def Mapped (b : Bundle) (v : K) : Prop :=
  ∀ s, UniformZ b.year.B0 (b.stage (b.l v) (b.l' v) s).lobby.base

theorem token_holds (h : b.Ready false) (sub : cs ≤ desks b) (m : Mapped b v)
    (pay : paidFor (token b cs v)) :
    (token b cs v).Holds where
  credit := pay
  estate _ := by rw [token_film]; rfl
  energy _ := by rw [token_film]; rfl
  symm x := (h.healthy v x).symm
  width := Sweep.slice_uniform h.width v
  bound x := (h.healthy v x).price
  det_neg x := (h.healthy v x).det_neg
  det_low x := (h.healthy v x).det_low
  close
    | .now, t => h.now (t.mono (sub _)) v
    | .ahead, t => h.ahead (t.mono (sub _)) v
  nom s _ := m s

/-! ## Erasure of cells in a bundle -/

section Journal
open Invoice

abbrev yearRow (b : Bundle) (v : K) (s : Stand) : Ledger :=
  Ledger.cells (desks b s) fun i _ => .pen (panelAt b v s i)

/-- The bundle invoice will use a middle row for its guest (empty if absent). -/
abbrev rows (b : Bundle) (v : K) (gs : Ledger) : Ledger :=
  yearRow b v .ahead ++ gs ++ yearRow b v .now

abbrev zone (b : Bundle) (U : Set (KV 4)) : Score.World :=
  (b.world b.mile.z).loc U (b.world b.mile.z).e

/-- Receipt requirements before and after cutting. -/
structure Tabbed (b : Bundle) (v : K) (gs : Ledger) : Prop where
  meter : (b.meter b.mile.z).OK
  credit : Answer (rows b v gs) (b.world b.mile.z) (b.bed v) (b.E v) (b.H v)
  visible : Ledger.Visible (rows b v gs) (b.world b.mile.z)

/-- Erasure on the bundle. Carry fencing for *all* cells; darkness
is required only where erased. -/
def Net (s : Stave K) (U : Set (KV 4)) : Prop :=
  ∀ e, D.Scope.Fenced (s.wing e) U

def Dead (s : Stave K) (U : Set (KV 4)) : Prop :=
  ∀ e, D.Scope.Dark (s.wing e) U

structure Erasure (b : Bundle) (v : K) (cs : Cells) (U : Set (KV 4)) : Prop where
  sub : cs ≤ desks b
  wide : Avg.Wide b.year.B0 U
  keep (s) : ∀ i ∈ cs s, Net ((panelAt b v s i).lobby.stave i) U

  erase (s) : ∀ i ∈ desks b s, i ∉ cs s → Dead ((panelAt b v s i).lobby.stave i) U

def Ignore (b : Bundle) (U : Set (KV 4)) (gs : Ledger) : Prop :=
  ∀ i ∈ gs, Invoice.Entry.Skip (zone b U) U i

variable {gs : Ledger} {s : Stand} {i : Year.Cell}

theorem Tabbed.ok (h : Tabbed b v gs) : b.mile.OK := h.meter.mileage

theorem Tabbed.cap (h : Tabbed b v gs) : b.year.crewCut ≤ (zone b U).e := by
  change b.mile.y.crewCut ≤ b.mile.z.cap
  refine le_trans (b := b.mile.y.cap) (by eprice [b.mile.y.pos]) ?_
  exact mul_le_mul (mul_le_mul h.ok.x_mono (Nat.cast_le.mpr (h.ok.next.le _))
    (by positivity) b.mile.z.pos.le) (Nat.cast_le.mpr (h.ok.next.le _))
    (by positivity) b.mile.z.f_pos.le

theorem Tabbed.bound (h : Tabbed b v gs) : b.year.B0 ≤ (zone b U).w := by
  change b.mile.y.B0 ≤ b.mile.z.x * c 191
  eprice [b.mile.y.pos,h.ok.x_mono]

theorem Tabbed.key (h : Tabbed b v gs) : b.year.B0 ≤ (panelAt b v s i).w 0 := by
  refine le_trans (b := (s.year b.mile).B0) ?_ ((s.year b.mile).width_bounds _ _).1
  exact mul_le_mul_of_nonneg_right (by cases s; exact h.ok.x_mono; exact le_rfl) (by positivity)

omit [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker] in
theorem entry (hi : i ∈ desks b s) : .pen (panelAt b v s i) ∈ rows b v gs := by
  have : .pen (panelAt b v s i) ∈ yearRow b v s :=
    Ledger.mem_cells.mpr ⟨i,hi,rfl⟩
  cases s
  · exact List.mem_append_left _ (List.mem_append_left _ this)
  · exact List.mem_append_right _ this

namespace Tabbed
variable [Stave.Theory] [Invoice.Guarantee]

theorem align (h : Tabbed b v gs) (r : Erasure b v cs U) (ig : Ignore b U gs) :
    Align (zone b U) U (rows b v gs) (rows (cut b cs) v []) := by
  have year (s) : Align (zone b U) U (yearRow b v s) (yearRow (cut b cs) v s) := by
    have sub : desks (cut b cs) s = cs s := by cases s <;> rfl
    have wd (i) : D.Scope.Room ((panelAt b v s i).w 0) U := D.Scope.Room.mono r.wide h.key
    have good (i) (hi : i ∈ desks b s) : (panelAt b v s i).Good :=
      (show Panel.Valid _ _ from h.credit.valid _ (entry hi)).toGood
    have gate (i) (hi : i ∈ desks b s)
        (nt : Net ((panelAt b v s i).lobby.stave i) U) : (panelAt b v s i).Gated U :=
      ⟨wd i,(good i hi).ready.stable_of_fenced (wd i) nt⟩
    refine Align.cells ?_ (fun i hi hn => (hn (r.sub s (sub ▸ hi))).elim) ?_

    · intro i hi hn
      have e := r.erase s i hi (sub ▸ hn)
      refine .gated (gate i hi (fun j => (e j).fenced))
        (Guarantee.pricing.hushed (good i hi) ?_)
      intro j z a hx hf
      exact ((good i hi).ready.not_face_of_dark (wd i) (e j) hx hf).elim
    · intro i hi hk
      exact .pair (.pen (.refl (gate i hi (r.keep s i (sub ▸ hk)))
        (Panel.Visible.loc (h.visible _ (entry hi)) (wd i) _)))
  exact ((year _).append (.delete ig)).append (year _)

variable [RawTheory]

theorem erase (h : Tabbed b v gs) (k : Tabbed (cut b cs) v [])
    (r : Erasure b v cs U) (ig : Ignore b U gs) :
    Raw.PriceOn U b.year.crewCut (b.E v - (cut b cs).E v) ∧
      Raw.PriceOn (over U) b.year.crewCut (b.H v - (cut b cs).H v) := by
  have hw : (b.world b.mile.z).Wide U := D.Scope.Room.mono r.wide (h.bound (U := U))
  obtain ⟨d,a⟩ := (h.credit.loc hw le_rfl).agree_of_eq (k.credit.loc hw le_rfl)
    hw (Score.World.loc_views ..) (h.align r ig) rfl
  exact ⟨d.mono h.cap,a.mono h.cap⟩

variable [Foyer.Seal] [Silo.Warden.LowTheory] [Foyer.FrameTheory] [Plate.ShellTheory]

theorem matchesPlaying (h : Tabbed b v gs) (k : Tabbed (cut b cs) v [])
    (p : b.Quote ν e y) (q : (cut b cs).Quote ν e y)
    (r : Erasure b v cs U) (ig : Ignore b U gs)
    {x} (hx : x ∈ U) :
    Match b.year.crewCut (playing b v) (playing (cut b cs) v) x := by
  obtain ⟨d,a⟩ := h.erase k r ig
  have near : Near b.year.crewCut (playing b v).toScreen (playing (cut b cs) v).toScreen x := by
    refine ⟨?_,fun _ hz => ?_⟩
    · change High _ (b.g v x - b.g v x)
      rw [sub_self]; exact High.zero
    · exact (KC.sub_re ..) ▸ (a _ ⟨hz,hx⟩).re
  exact ⟨d _ hx,fun _ hz => near.lamp (playing_good p v) (playing_good q v) hz⟩

end Tabbed
end Journal

/-! ## Holding a place at the synthetic booth -/

/-- Seating: ticket compatibility on a region, on which the patch has
ended and the bundle's bed is gathered from the synthetic one. -/
structure Tandem (b : Bundle) (a : Booth) (v : K) (U : Set (KV 4)) : Prop
    extends Erasure b v a.d.cells U where
  now : a.d.y = b.mile.y
  ahead : a.d.z = b.mile.z
  lambda : a.d.lam = b.Λ
  bed : Set.EqOn (fun x => a.g (v,x)) (b.g v) U
  openAt : ∀ x ∈ U, a.d.alpha (v,x) = 1
  guards (s) : ∀ i ∈ a.d.cells s, Net (a.d.stave s i v) U
  like (s) : ∀ i ∈ a.d.cells s, Alike (a.d.panel a.i v s i) (panelAt b v s i) U

namespace Tandem

variable {a : Booth} {w : ℝ}
variable [Stave.Theory] [CouponTheory]

theorem gap (t : Tandem b a v U) (rb : b.Ready false) (m : Mapped b v)
    (ha : a.Eligible w) (pay : paidFor (token b a.d.cells v)) (p : ℝ) :
    Spend U a.y.crewCut a.y.crewWin a.y.crewTax p
      (admission (cut b a.d.cells) v) (a.ticket v) := by
  have wide : Avg.Wide a.d.top U := by
    unfold Roster.top
    rw [t.now]; exact t.wide
  have crop : a.d.CropForeign a.i v U (token b a.d.cells v) :=
    { year := t.now
      bills := t.ahead ▸ ha.ready.toValid.bills
      lam := t.lambda
      wide := wide
      cells := rfl
      stable := fun s i h => ha.ready.secure h wide (t.guards s i h)
      alike := ⟨U,Set.Subset.rfl,wide,t.like⟩ }

  apply buy (ha.ready.foreign ha.charged.toUsable (token_holds rb t.sub m pay) crop ha.trusted).symm
  intro x hx
  change Price _ (b.g _ _ - a.d.patch a.g (v,x))
  rw [Docket.patch_eq (t.openAt x hx),← t.bed hx,sub_self]
  exact Price.zero

variable [Foyer.Seal]

structure Accounts (b : Bundle) (cs : Cells) (v : K) (U : Set (KV 4)) : Prop where
  ready : b.Ready false
  quotes : ∃ ν e, b.Quote ν e b.mile.z ∧ (cut b cs).Quote ν e b.mile.z
  originals : ∃ gs, Tabbed b v gs ∧ Ignore b U gs
  cut_tab : Tabbed (cut b cs) v []
  pay : paidFor (token b cs v)
  mapped : Mapped b v

variable [RawTheory] [Invoice.Guarantee] [Marshal.Theory] [Warden.LowTheory]
  [Foyer.FrameTheory] [Plate.ShellTheory]

theorem pairs (t : Tandem b a v U) (ha : a.Eligible w) (h : Accounts b a.d.cells v U)
    {x} (hx : x ∈ U) :
    Match b.year.crewCut (playing b v) (a.movie v) x := by
  obtain ⟨_,_,p,q⟩ := h.quotes
  obtain ⟨_,h₁,ig⟩ := h.originals
  have l := h₁.matchesPlaying h.cut_tab p q t.toErasure ig hx
  have r : Match b.year.crewCut (playing (cut b a.d.cells) v) (a.movie v) x := by
    rw [← admission_eq q, show b.year = a.y from t.now.symm]
    refine (t.gap h.ready h.mapped ha h.pay (2*a.y.crewCut)).matchesHere ?_ le_rfl ?_ ?_
      ((admission_eq q v).symm ▸ playing_good q v) (ha.good v) hx
    all_goals eprice [a.y.pos]
  exact ⟨l.eff.sub_trans r.eff,fun _ z => (l.lamp _ z).sub_trans (r.lamp _ z)⟩

variable [Plate.Theory]

theorem fits (t : Tandem b a v U) (ha : a.Eligible w) (h : Accounts b a.d.cells v U)
    {x pl d q} (hx : x ∈ U) (rule : Plate.Valid d pl)
    (still : ∀ ξ, ξ ≠ 0 → ∀ᶠ z in nhdsZ (x,ξ), pl.S z = 0)
    (hq : q ≤ b.year.crewCut) (earn : Paid q (a.movie v) pl.H x) (A μ) :
    (b.prize v).Fits A μ q pl x := by
  refine (of_paid_match ((t.pairs ha h hx).mono hq) earn).fits rule still ?_

  -- Sum of squares.
  intro ξ unit
  refine (show ExactPrice 0 ξ from ⟨fun i => (Price.one (A := K)).of_abs_le
    (sq_le_sq.mp ?_), fun hi => (ExactPrice.one (A := K)).low ?_⟩)
  · rw [one_pow, ← unit, sq]
    exact Finset.single_le_sum (f := fun j => ξ j * ξ j) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  · rw [← unit]
    exact High.sum (fun i _ => by simpa only [zero_add] using
          (high_pi_iff.mp hi i).mul (high_pi_iff.mp hi i))

end Tandem

/-! ## Panel checks

Only solo programs here. When they differ we check samples on the
region itself: center offsets are too small to escape.
-/

section Checks
open Rotate
omit [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [D.E.Size] [D.G.Maker]

/-- No remote lane employed. -/
def Solo (m : Pen.Staff) (f : Pen.Ink K KC) : Prop :=
  ∀ l : m.Lane, m.solo l = false → f l = 0

/-- No programs in our viewing area. -/
structure Silent (m : Pen.Staff) (f : Pen.Ink K KC) (U : Set (KV 4)) : Prop where
  solo : Solo m f
  mute : ∀ l : m.Lane, ∀ e b z x, x ∈ U → f l e b (z,x) = 0

omit [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief] in
theorem Silent.zero (m U) : Silent m 0 U := ⟨fun _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩

/-- Geometric pairing inside the area, for a comparison. -/
structure Paired (U : Set (KV 4)) (p q : Invoice.Panel) : Prop where
  leaflet : p.leaflet = q.leaflet
  cell : CellMatch .ident U (over U) 1 p.year p.leaflet p.cell false false p.lobby q.lobby

variable {d : Docket} {i : Ink} {s : Stand} {a : Year.Cell} {q : Invoice.Panel}

omit [Pen.Press] [Pen.Chief] in
theorem solo (h : d.Usable i) (ha : a ∈ d.cells s) :
    Solo (d.staff s) (i v s a) :=
  fun l => (h.funded s a ha v l).txn

variable [Stave.Theory] [CouponTheory]

theorem like_self (h : d.Ready) (hi : d.Usable i) (ha : a ∈ d.cells s)
    (wide : Avg.Wide d.top U) (guard : Net (d.stave s a v) U) :
    Alike (d.panel i v s a) (d.panel i v s a) U := by
  obtain ⟨_,rich,width⟩ := (h.snap v ha).footing
  have safe : TrailSafe (d.stave s a v) U :=
    fun e _ _ _ _ => (guard e).trail wide (rich.pen e)
      ((h.toValid.snap_width s a).trans_lt width)
  exact ⟨rfl,.refl_of safe,.of_solo (by simp) (solo hi ha) (solo hi ha)⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem like_silent (h : d.Ready) (ha : a ∈ d.cells s)
    (wide : Avg.Wide d.top U) (pair : Paired U (d.panel i v s a) q)
    (l : Silent (d.staff s) (i v s a) U)
    (r : Silent (d.staff s) q.ink U) :
    Alike (d.panel i v s a) q U := by
  refine ⟨pair.leaflet,pair.cell,.of_solo ?_ l.solo r.solo⟩
  intro lane e b z x _ _ center
  have hx : x ∈ U := by
    obtain ⟨_,_,_,flash,hit,rfl⟩ := center
    obtain ⟨_,rich,width⟩ := (h.snap v ha).footing
    exact (D.Scope.Room.eq wide
      ((flash.lamp (rich.pen e) _).2.high ((h.toValid.snap_width s a).trans_lt width))).mp hit
  change _ = Rotate.Map.ident.scalar ((i v s a) _ _ _ _)
  simp [l.mute _ _ _ _ x hx,r.mute _ _ _ _ x hx]

end Checks

/-! ## A short pair

Analogous calculation between two synthetic calls in one year,
handy for startup where we can just go one-way.
-/

section
omit [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [D.E.Size] [D.G.Maker]

/-- Two synthetic solves. Allow the first to have extra cells. -/
structure ShortPair (a c : Booth) (v : K) (U : Set (KV 4)) (q : ℝ) : Prop where
  peers : a.d.Peers c.d
  openHere : ∀ x ∈ U, a.d.alpha (v,x) = 1
  openThere : ∀ x ∈ U, c.d.alpha (v,x) = 1
  wide : Avg.Wide a.d.top U
  sub : c.d.cells ≤ a.d.cells
  keep (s) : ∀ i ∈ c.d.cells s, Net (a.d.stave s i v) U
  erase (s) : ∀ i ∈ a.d.cells s, i ∉ c.d.cells s →
    Dead (a.d.stave s i v) U ∨ q ≤ 0.99 * (a.d.year s).cheap i.rank
  like (s) : ∀ i ∈ c.d.cells s, Alike (a.d.panel a.i v s i) (c.d.panel c.i v s i) U

namespace ShortPair

variable {a c : Booth} {q : ℝ}

omit [Pen.Press] [Pen.Chief] in
theorem here (t : ShortPair a c v U q) {x} (hx : x ∈ U) : a.Open v x :=
  Booth.open_of_wide t.wide t.openHere hx

omit [Pen.Press] [Pen.Chief] in
theorem there (t : ShortPair a c v U q) {x} (hx : x ∈ U) : c.Open v x :=
  Booth.open_of_wide t.wide t.openThere hx

variable [Stave.Theory] [CouponTheory] {w w' : ℝ}

theorem link (t : ShortPair a c v U q)
    (ha : a.Eligible w) (hc : c.Eligible w') (hq : q ≤ a.y.crewCut) :
    a.Linkage c U q a.y.crewWin a.y.crewTax v v := by
  have er : a.d.Erasure a.i v U q c.d.cells :=
    { sub := t.sub
      stable := fun s i h => ha.ready.secure (t.sub s h) t.wide (t.keep s i h)
      omit_cell := fun s i h k => (t.erase s i h k).elim
        (fun d => .inl (ha.ready.expired h t.wide d)) (fun q => .inr (.inl q)) }
  have crop := ((ha.ready.sparse t.sub).crop hc.ready (ha.charged.toUsable.sparse t.sub)
    hc.charged.toUsable
    ⟨⟨t.peers.year,t.peers.ifBoth,t.peers.lam⟩,t.wide,rfl,er.stable,t.like⟩).mono hq
  exact ⟨(crop.symm.grow t.sub (ha.ready.erase ha.charged.toUsable hq t.wide er)).symm,
    .one t.openHere t.openThere⟩

end ShortPair
end

/-! ## Obtaining the invoice and practice from the seal -/

variable [D.G.Office] [Foyer.Seal] [Foyer.LinenTheory]

abbrev extra (b : Bundle) : Invoice.Ledger :=
  if b.guest then [.guest _ (b.issue.receipt 0 0)] else []

theorem tabbed (q : b.Quote ν e b.mile.z) : Tabbed b v (extra b) :=
  ⟨q.meter,q.dossier.invoice _,q.dossier.visible _⟩

theorem paid_token (q : (cut b cs).Quote ν e b.mile.z) : paidFor (token b cs v) := by
  obtain ⟨w,u,_,h⟩ := q.practice
  refine ⟨_,_,_,_,w.agency,u,(cut b cs).script,Bundle.focus v,inferInstance,
    ?_,?_,?_,rfl,rfl,?_,h.use,h.card (Bundle.focus v),rfl⟩

  · exact h.built.licensed
  · exact .badge
  · rfl
  · exact h.built.booking

theorem accounts (h : b.Ready false) (q : b.Quote ν e b.mile.z)
    (q' : (cut b cs).Quote ν e b.mile.z)
    (m : Mapped b v) (i : Ignore b U (extra b)) :
    Tandem.Accounts b cs v U :=
  ⟨h,⟨_,_,q,q'⟩,⟨_,tabbed q,i⟩,tabbed q',paid_token q',m⟩

variable {B B' : Brochure}

omit [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
  [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [D.G.Office] [Foyer.Seal] [Foyer.LinenTheory] in
theorem cut_form (f : b.Form ν B B') : (cut b cs).Form ν B B' :=
  ⟨f.simple,f.ticket,f.ticket',f.ledger,f.ledger'⟩

theorem single_accounts (h : b.Ready false) (f : b.Form ν B B)
    (full : b.q = .full) (fast : b.fast = ∅) (g : b.guest = false)
    (t : Foyer.Annual B e y) (sub : cs ≤ desks b)
    (m : Mapped b v) :
    Tandem.Accounts b cs v U := by
  have none : cs .ahead = ∅ :=
    Finset.subset_empty.mp ((sub .ahead).trans fast.le)
  have z : B.slip.year = b.mile.z := congrArg (fun t : Ticket => t.slip.year) f.ticket'.symm
  exact accounts h
    (z ▸ t.short f full fast h g)
    (z ▸ t.short (cut_form f) full none (cut_ready h sub) rfl)
    m (by simp [Ignore,extra,g])

omit [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
  [D.G.Office] [Foyer.Seal] [Foyer.LinenTheory] in
theorem mapped (f : b.Form ν B B')
    (now : ∀ v, UniformZ B.slip.year.B0 (B.nom v))
    (ahead : ∀ v, UniformZ B.slip.year.B0 (B'.nom v)) :
    Mapped b v := by
  have ye : b.year = B.slip.year := congrArg (fun t : Ticket => t.slip.year) f.ticket
  rintro (_|_)
  · rw [ye,f.ledger']; exact ahead _
  · rw [ye,f.ledger]; exact now _

end

/-!
# Etiquette: Cutting the renewals to the right cells

There are several comparisons which cross between auxiliary (synthetic)
and annual programs on a renewal zone:
at the initial junction with the polar solver, and at any year's joint
solve with the next year. Use the geography of the relay, with clearance
also of short-chord layers, to get the horizontal erasure and the
geometrical matching for these comparisons. See also `Usher` for the
relation between auxiliary zones and annual zones.
-/

section

open Ultra ZoomCalc Stage Relay Silo Crown Marshal

variable [Request] [Design] [Forecast]
variable [Press]

/-- Needed for cell erasure. -/
class ListOK : Prop where
  cells (crop) : Press.cells crop = Press.cells .full
  rank {crop} : ∀ a ∈ Press.cells crop, a.rank ∈ Set.Icc 3 9

variable [ListOK] {a : Year.Cell} {q : Survey} {i : Bool}

def Relays (a : Year.Cell) : Prop := a ∈ Press.cells .full

theorem Relays.cells (h : Relays a) (crop) : a ∈ Press.cells crop :=
  ListOK.cells crop ▸ h

theorem Relays.lo (h : Relays a) : 3 ≤ a.rank := (ListOK.rank a h).1
theorem Relays.hi (h : Relays a) : a.rank ≤ 9 := (ListOK.rank a h).2
theorem Relays.sits (h : Relays a) : sector .main a = .relay :=
  sector_relay.mpr ⟨h.lo,rfl⟩

theorem Relays.noLip (h : Relays a) : ¬ D.Geo.isLip a := by
  intro ha
  simpa [D.Geo.lip_rank ha] using h.lo

variable [Block] [T.Disk.Engine]

theorem Relays.atMain (h : Relays a) (q) : a ∈ Silo.cells .main q :=
  (mem_cells_relay h.sits).mpr (h.cells _)

theorem relays_of_main (h : a ∈ Silo.cells .main q) (ha : 3 ≤ a.rank) : Relays a :=
  show a ∈ Press.cells .full from
  ListOK.cells q.crop ▸ (mem_cells_relay (sector_relay.mpr ⟨ha,rfl⟩)).mp h

theorem main_hi (h : a ∈ Silo.cells .main q) : a.rank ≤ 9 :=
  (le_total a.rank 3).elim (fun e => e.trans (by decide)) (fun e => (relays_of_main h e).hi)

theorem pole_cells :
    a ∈ Case.pole.cells ↔ a ∈ Silo.cells .main .full ∧ ¬ D.Geo.isLip a := by
  rw [Case.mem_cells]
  refine ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,?_,h.2⟩⟩
  exact decide_eq_true (main_hi h.1)

theorem Relays.pole (h : Relays a) : a ∈ Case.pole.cells :=
  pole_cells.mpr ⟨h.atMain _,h.noLip⟩

theorem primary_cells :
    a ∈ (primary i).cells ↔ Relays a ∧ (i → 6 ≤ a.rank) := by
  cases i
  · simp only [primary, Bool.cond_false, Case.mem_cells, Case.hasRank,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => ⟨relays_of_main h.1 h.2.1.1, by simp⟩,
      fun ⟨h,_⟩ => ⟨h.atMain _,⟨h.lo,h.hi⟩,h.noLip⟩⟩
  · simp only [primary, Bool.cond_true, Case.mem_cells, Case.hasRank,
      Bool.and_eq_true, decide_eq_true_eq, true_implies]
    exact ⟨fun h => ⟨relays_of_main h.1 (le_trans (by decide) h.2.1.1),h.2.1.1⟩,
      fun ⟨h,e⟩ => ⟨h.atMain _,⟨e,h.hi⟩,h.noLip⟩⟩

theorem primary_relays (h : a ∈ (primary i).cells) : Relays a :=
  (primary_cells.mp h).1

/-! ## Clearance on annual and synthetic staves -/

variable [Zoom] [D.Geo.Widget] {U : Set (KV 4)} {v : K} {b : Brochure}

theorem Relays.stave (h : Relays a) (main : b.hall.lane = .main) :
    b.stave q a v = Wallet.stave b v q.crop a := by
  simp only [Brochure.stave,Ticket.stave,main,h.sits,Wallet.stave]

omit [D.Geo.Widget] in
theorem Relays.band (h : Relays a) (main : b.hall.lane = .main) :
    b.band q a v = Press.bandK b.print (b.ledger v) q.crop a := by
  simp only [Brochure.band,Ticket.band,main,h.sits]

theorem Relays.net (h : Relays a) (main : b.hall.lane = .main)
    (sec : Wallet.secure b v a.rank U) :
    Net (b.stave q a v) U := by
  rw [h.stave main]
  intro e _ _ fly
  exact sec ⟨_,_,h.cells _,rfl,e,fly⟩

theorem Relays.dead (h : Relays a) (main : b.hall.lane = .main)
    (exp : Wallet.expires b v a.rank U) :
    Dead (b.stave q a v) U := by
  rw [h.stave main]
  intro e _ hx lamp
  exact exp hx ⟨_,_,h.cells _,rfl,.inr ⟨e,lamp⟩⟩

/-- Clearance for relay cells on a zone `U` about a renewal shoulder.
In the upper region we may pass over the earlier relay ranks.

Applies to either stand and to synthetic and annual programs.
-/
structure Guard (i : Bool) (U : Set (KV 4)) (b : Brochure) (v : K) : Prop where
  main : b.hall.lane = .main
  secure (j) : Wallet.secure b v j U
  expires : i → ∀ j < 6, Wallet.expires b v j U

/-- Clearance of the short-chord ranks. -/
def Remote (U : Set (KV 4)) (b : Brochure) (v : K) (q : Survey) : Prop :=
  ∀ a ∈ Silo.cells .main q, a.rank < 3 → Dead (b.stave q a v) U

theorem Guard.keep (g : Guard i U b v) (h : a ∈ (primary i).cells) :
    Net (b.stave q a v) U :=
  (primary_relays h).net g.main (g.secure _)

theorem Guard.erase (g : Guard i U b v) (r : Remote U b v q)
    (h : a ∈ Silo.cells .main q) (gone : a ∉ (primary i).cells) :
    Dead (b.stave q a v) U := by
  rcases lt_or_ge a.rank 3 with e | e
  · exact r a h e
  have a' := relays_of_main h e
  have ne : ¬(i → 6 ≤ a.rank) := fun n => gone (primary_cells.mpr ⟨a',n⟩)
  obtain ⟨hi,lo⟩ := Classical.not_imp.mp ne
  exact a'.dead g.main (g.expires hi _ (lt_of_not_ge lo))

section
omit [ListOK] [D.Geo.Widget] [T.Disk.Engine]
variable [Grain] [Peaks] [Loom] [Facia] {t : ℝ}

theorem guard_seat {c : Relay.Coupon} (s : Wallet.Shore c.y v)
    (p : Wallet.Patrol c v) (d) (m : (c.day d).hall.lane = .main) (ht : t ∈ Wallet.bids) :
    Guard i (seat i c.y v t) (c.day d) v :=
  { main := m
    secure := fun j => ((p.zone ht (panel i) j (fun e => (panel_ne_wide i e).elim)).secure d)
    expires := by
      rintro rfl j hj _ hx
      exact p.wide_exp d j hj (Zones.capped.mono (s.nest ht hx) ht.2) }

variable [Desk] [Calendar]

theorem Plays.guard (p : Plays b) (m : b.hall.lane = .main) (ht : t ∈ Wallet.bids) :
    Guard i (seat i b v t) b v :=
  guard_seat (p.shore v) (p.patrol v) false m ht

theorem PlaysOn.guard {b'} (p : PlaysOn b b') (m : b'.hall.lane = .main) (ht : t ∈ Wallet.bids) :
    Guard i (seat i b v t) b' v :=
  guard_seat (p.play.shore v) (p.patrol v) true m ht

end

/-! ## Geometrical pairing -/

open Rotate

/-- Synthetic and annual brochures: facing across their staves, on the
renewal region, for all relay cells (even through changes of crop).
-/
structure Mirror (U : Set (KV 4)) (b b' : Brochure) (v : K) : Prop where
  main : b.hall.lane = .main
  ticket : b.toTicket = b'.toTicket
  nom : Set.EqOn (b.nom v) (b'.nom v) U
  face : Wallet.reflectHere b b' v v U

def Lighted (s : Stave K) : Prop := ∀ e, (s.wing e).chart.Legal

theorem Mirror.cell [GlassTheory] {b' q'} (m : Mirror U b b' v) (ha : Relays a)
    (leg : Lighted (b.stave q a v)) (leg' : Lighted (b'.stave q' a v)) :
    CellMatch .ident U (over U) 1 b.slip.year b.slip.leaflet a false false
      (b.lobby q v) (b'.lobby q' v) := by
  have main : b'.hall.lane = .main := m.ticket ▸ m.main
  have nom : NomMatch .ident U (b.nom v) (b'.nom v) := by
    intro x hx
    simp [m.nom hx]
  have face : Passport.Facing (b.slip.year.pen a 20000) (b.slip.leaflet.ratio a) U .ident false false
      (b.stave q a v) (b'.stave q' a v) (b.band q a v) (b'.band q' a v) := by
    rw [ha.stave m.main, ha.stave main, ha.band m.main, ha.band main]
    exact m.face q.crop q'.crop a (ha.cells _) (ha.cells _)
  refine ⟨nom,face.stave,?_⟩
  change GlassMatch _ _ _ _
    (Pen.Glass.make (b.slip.leaflet.tau a) (b.nom v) (b.stave q a v) (b.band q a v))
    (Pen.Glass.make (b'.slip.leaflet.tau a) (b'.nom v) (b'.stave q' a v) (b'.band q' a v))
  rw [← m.ticket]

  exact GlassTheory.glass (face.bandMatch nom leg leg') (fun _ h => h.2)

variable [Inset] {p p' : Packet} {k k' : Case}
abbrev act (p : Packet) (k : Case) (ink : Ink) (g : Radial.Sheet) : Booth :=
  ⟨p.docket k,ink,g⟩

omit [ListOK] in
theorem absent (h : p.pair = false) (ha : a ∈ (p.docket k).cells .ahead) : False :=
  Bool.false_ne_true (h.symm.trans (p.pair_of_occupied k ⟨a,ha⟩))

omit [ListOK] in
theorem peers (h : p.pair = false) (now : p.now.toTicket = p'.now.toTicket) :
    (p.docket k).Peers (p'.docket k') where
  year := congrArg (fun t : Ticket => t.slip.year) now
  lam := congrArg (fun t : Ticket => t.hall.lam) now
  ifBoth := by simp [Packet.docket,Packet.roster,h]

variable [Pen.Press] [Pen.Chief] [Stave.Theory] [CouponTheory] [GlassTheory]

omit [ListOK] [GlassTheory] in
theorem lighted {s : Stand} (h : (p.docket k).Ready) (ha : a ∈ (p.docket k).cells s) :
    Lighted ((p.brochure k s).stave k.survey a v) :=
  let ⟨_,r,_⟩ := (h.snap v ha).footing
  fun e => (r.pen e).chart

/-! ## From the initial junction to a single-stand renewal -/

theorem pole_short
    (solo : p.pair = false)
    (hp : (p.docket .pole).Ready)
    (hp' : (p'.docket (primary i)).Ready)
    (solo' : p'.pair = false)
    (op : ∀ x ∈ U, (p'.docket (primary i)).alpha (v,x) = 1)
    (wd : Avg.Wide p.y.year.B0 U)
    (guarded : Guard i U (p.brochure .pole .now) v)
    (r : Remote U (p.brochure .pole .now) v .full)
    (m : Mirror U (p.brochure .pole .now) (p'.brochure (primary i) .now) v)
    {ink : Ink} (quiet : ∀ a, Relays a →
      Silent ((p.docket .pole).staff .now) (ink v .now a) U)
    (g g' t) :
    ShortPair (act p .pole ink g) (act p' (primary i) 0 g') v U t where
  peers := peers solo m.ticket
  openHere _ _ := rfl
  openThere := op
  wide := wd
  sub
    | .now => fun _ ha => (primary_relays ha).pole
    | .ahead => fun _ ha => (absent solo' ha).elim
  keep
    | .now => fun _ => guarded.keep
    | .ahead => fun _ ha => (absent solo' ha).elim
  erase
    | .now => fun _ ha hn => .inl (guarded.erase r (pole_cells.mp ha).1 hn)
    | .ahead => fun _ ha => (absent solo ha).elim
  like
    | .ahead => fun _ ha => (absent solo' ha).elim
    | .now => by
      intro a ha
      have h := primary_relays ha
      refine like_silent hp h.pole wd ⟨?_,?_⟩ (quiet a h) (.zero ..)

      · exact congrArg (fun t : Ticket => t.slip.leaflet) m.ticket
      · exact m.cell h (lighted hp h.pole) (lighted hp' ha)

/-! ## The initial annual call

Here we have not changed geometry within the shared cells at all.
-/

abbrev script (ink : Ink) (v : K) : Coat K KC := ink v .now

abbrev plain (p : Packet) (ink : Ink) (g : Radial.Sheet) : Bundle :=
  let b := p.brochure .pole .now
  ⟨.plain b.toTicket, b.ledger, b.ledger, p.lam, script ink,
    Function.curry g⟩

/-- Comparing on a region excluding the lip cells. -/
structure Mat (b : Brochure) (v : K) (U : Set (KV 4)) : Prop where
  main : b.hall.lane = .main
  wide : Avg.Wide b.slip.year.B0 U
  net : ∀ a ∈ Case.pole.cells, Net (b.stave .full a v) U
  lip : ∀ a ∈ Silo.cells .main .full, D.Geo.isLip a → Dead (b.stave .full a v) U

omit [GlassTheory] in
theorem plain_tandem
    (solo : p.pair = false) (hp : (p.docket .pole).Ready)
    {ink : Ink} (hi : (p.docket .pole).Usable ink)
    (m : Mat (p.brochure .pole .now) v U) (g) :
    Tandem (plain p ink g) (act p .pole ink g) v U where
  wide := m.wide
  now := rfl
  ahead := by
    change (if p.pair then some p.z.year else none).getD p.y.year = p.y.year
    rw [solo]; rfl
  lambda := rfl
  bed _ _ := rfl
  openAt _ _ := rfl

  sub
    | .now => by
      intro a ha
      change a ∈ Silo.cells (p.brochure .pole .now).hall.lane .full
      rw [m.main]
      exact (pole_cells.mp ha).1
    | .ahead => fun _ ha => (absent solo ha).elim
  keep
    | .now => m.net
    | .ahead => fun _ ha => (absent solo ha).elim
  erase
    | .now => by
      intro a ha hn
      change a ∈ Silo.cells (p.brochure .pole .now).hall.lane .full at ha
      rw [m.main] at ha
      exact m.lip _ ha (not_not.mp fun h => hn (pole_cells.mpr ⟨ha,h⟩))
    | .ahead => fun _ ha => (Finset.notMem_empty _ ha).elim
  guards
    | .now => m.net
    | .ahead => fun _ ha => (absent solo ha).elim
  like
    | .now => fun _ ha => like_self hp hi ha m.wide (m.net _ ha)
    | .ahead => fun _ ha => (absent solo ha).elim

/-! ## Spliced two-stand call -/

structure Run where
  packet : Packet
  face : Bool
  sheet : Radial.Sheet
  today : Brochure
  later : Brochure
  coat : K → Coat K KC
  g : K → Cloth K

namespace Run
variable (r : Run)

abbrev plan := primary r.face

abbrev aux := act r.packet r.plan 0 r.sheet

abbrev actual : Bundle :=
  ⟨.two r.today.toTicket r.later.toTicket, r.today.ledger, r.later.ledger,
    r.packet.lam, r.coat,r.g⟩

abbrev stand : Stand → Brochure
  | .now => r.today
  | .ahead => r.later

abbrev look : Stand → Survey
  | .now => .full
  | .ahead => .lite

abbrev synthetic (s) := r.packet.brochure r.plan s

structure Paired (v : K) (U : Set (KV 4)) : Prop where
  pair : r.packet.pair = true
  ready : r.aux.d.Ready
  op : ∀ x ∈ U, r.aux.d.alpha (v,x) = 1
  wide : Avg.Wide r.aux.d.top U
  seat (s) : Guard r.face U (r.stand s) v
  seat' (s) : Guard r.face U (r.synthetic s) v
  remote (s) : Remote U (r.stand s) v (look s)
  glass (s) : Mirror U (r.synthetic s) (r.stand s) v
  quiet : ∀ a, Relays a → Silent (r.aux.d.staff .now) (r.coat v a) U
  bed : Set.EqOn (fun x => r.sheet (v,x)) (r.g v) U

namespace Paired
variable {r}
variable (h : Paired r v U) {s : Stand}
include h

section
omit [ListOK] [Pen.Press] [Pen.Chief] [Stave.Theory] [CouponTheory] [GlassTheory]

theorem cropped : r.aux.d.cells s = r.plan.cells := by
  cases s
  · exact ite_eq_left h.pair
  · rfl

theorem original : desks r.actual s = Silo.cells .main (look s) := by
  rw [← (h.seat s).main]
  cases s <;> rfl

theorem year : r.aux.d.year s = (r.stand s).slip.year :=
  (r.packet.year_eq r.plan s (fun _ => h.pair)).trans
    (congrArg (fun t : Ticket => t.slip.year) (h.glass s).ticket)

end

omit [Pen.Press] [Pen.Chief] [Stave.Theory] [CouponTheory] [GlassTheory] in
theorem sub : r.aux.d.cells ≤ desks r.actual := by
  intro s
  rw [h.cropped,h.original]
  exact fun _ ha => (primary_relays ha).atMain _

omit h [Inset] [ListOK] [Pen.Press] [Pen.Chief] [Stave.Theory] [CouponTheory] [GlassTheory] in
theorem lobby : (panelAt r.actual v s a).lobby = (r.stand s).lobby (look s) v := by
  cases s <;> rfl

variable [D.E.Size] [D.G.Maker]

theorem like {gs} (w : Tabbed r.actual v gs) (ha : a ∈ r.aux.d.cells s) :
    Alike (r.aux.d.panel r.aux.i v s a) (panelAt r.actual v s a) U := by
  have ra := primary_relays (h.cropped ▸ ha)
  refine like_silent h.ready ha h.wide ⟨?_,?_⟩ (.zero ..) ?_
  · have e : (panelAt r.actual v s a).leaflet = (r.stand s).slip.leaflet := by cases s <;> rfl
    rw [e]
    exact congrArg (fun t : Ticket => t.slip.leaflet) (h.glass s).ticket
  · have y : (r.aux.d.panel r.aux.i v s a).year = (r.synthetic s).slip.year :=
      r.packet.year_eq r.plan s (fun _ => h.pair)
    rw [y,lobby]
    refine (h.glass s).cell ra (lighted h.ready ha) ?_
    change Lighted (((r.stand s).lobby (look s) v).stave a)
    rw [← lobby (a := a)]
    obtain ⟨_,rich,_⟩ := (show Invoice.Panel.Valid _ _ from
      w.credit.valid _ (entry (h.sub s ha))).ready.footing
    exact fun e => (rich.pen e).chart
  · cases s
    · exact .zero ..
    · exact h.quiet a ra

theorem tandem [Foyer.Seal] (t : Tandem.Accounts r.actual r.aux.d.cells v U) :
    Tandem r.actual r.aux v U where
  sub := h.sub
  wide := by
    rw [← show r.aux.d.y = r.actual.year from h.year (s := .now)]
    exact h.wide
  keep s a ha := by
    rw [lobby]
    exact (h.seat s).keep (h.cropped ▸ ha)
  erase s a ha hn := by
    rw [lobby]
    exact (h.seat s).erase (h.remote s) (h.original ▸ ha) (h.cropped ▸ hn)
  now := h.year (s := .now)
  ahead := h.year (s := .ahead)
  lambda := rfl
  bed := h.bed
  openAt := h.op
  guards s a ha := (h.seat' s).keep (h.cropped ▸ ha)
  like s a ha := by
    obtain ⟨_,w,_⟩ := t.originals
    exact h.like w ha

end Paired
end Run

/-! ## Erasing P in morning comparisons -/

omit [GlassTheory]

omit [Zoom] [D.Geo.Widget] [Inset] [Pen.Press] [Pen.Chief] [Stave.Theory] [CouponTheory] in
theorem dawn_cells : a ∈ Case.dawn.cells ↔ a ∈ Case.pole.cells ∧ a.rank ≠ 9 := by
  rw [Case.mem_cells,pole_cells]
  change (_ ∈ Silo.cells .main .full ∧ decide (a.rank ≤ 8) = true ∧ _) ↔ _
  rw [decide_eq_true_eq]
  refine ⟨fun ⟨h,e,n⟩ => ⟨⟨h,n⟩,ne_of_lt (lt_of_le_of_lt e (by decide))⟩, fun ⟨⟨h,n⟩,e⟩ => ⟨h,?_,n⟩⟩
  exact Nat.le_of_lt_succ ((main_hi h).lt_of_ne e)

/-- A pad for making a cheaper polar erasure. -/
structure Box (b : Brochure) (v : K) (U : Set (KV 4)) : Prop where
  wide : Avg.Wide b.slip.year.B0 U
  keep : ∀ a ∈ Case.dawn.cells, Net (b.stave .full a v) U

omit [ListOK] [Inset] [Pen.Press] [Pen.Chief] [Stave.Theory] [CouponTheory] in
theorem Box.univ : Box b v Set.univ :=
  ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩

/-- Silent polar layer. -/
structure QuietBox (b : Brochure) (v : K) (U : Set (KV 4)) : Prop extends Box b v U where
  quiet : ∀ a ∈ Case.pole.cells, a.rank = 9 → Dead (b.stave .full a v) U

theorem pole_dawn
    (solo : p.pair = false)
    (hp : (p.docket .pole).Ready)
    {ink : Ink} (hi : (p.docket .pole).Usable ink)
    (reserve : ∀ a ∈ Case.pole.cells, a.rank ≠ 9 → ink v .now a = 0)
    (box : Box (p.brochure .pole .now) v U)
    {t : ℝ} (buy : QuietBox (p.brochure .pole .now) v U ∨ t ≤ 0.99 * p.y.year.cheap 9)
    (g g') :
    ShortPair (act p .pole ink g) (act p .dawn 0 g') v U t where
  peers := peers solo rfl
  openHere _ _ := rfl
  openThere _ _ := rfl
  wide := box.wide
  sub
    | .ahead => fun _ ha => (absent solo ha).elim
    | .now => fun _ ha => (dawn_cells.mp ha).1
  keep
    | .ahead => fun _ ha => (absent solo ha).elim
    | .now => box.keep
  erase
    | .ahead => fun _ ha => (absent solo ha).elim
    | .now => by
      intro a ha hn
      have e : a.rank = 9 := not_not.mp (fun n => hn (dawn_cells.mpr ⟨ha,n⟩))
      rw [e]
      exact buy.imp (fun h => h.quiet a ha e) id
  like
    | .ahead => fun _ ha => (absent solo ha).elim
    | .now => by
      intro a ha
      obtain ⟨ap,e⟩ := dawn_cells.mp ha
      have eq : (p.docket .pole).panel ink v .now a = (p.docket .dawn).panel 0 v .now a := by
        dsimp only [Docket.panel]
        rw [reserve _ ap e]
        rfl
      exact eq ▸ like_self hp hi ap box.wide (box.keep a ha)

omit [Inset] [Pen.Press] [Pen.Chief] [Stave.Theory] [CouponTheory]

/-- Where the polar layer expires and the others are fenced. -/
theorem quietBox (m : b.hall.lane = .main) (box : Box b v U)
    (exp : Wallet.expires b v 9 U) :
    QuietBox b v U where
  toBox := box
  quiet a ha e := by
    have r := relays_of_main (pole_cells.mp ha).1 (by rw [e]; decide)
    exact r.dead m (e ▸ exp)

/-- Further out, clearance of short chords too. -/
theorem quietBox_of_remote (m : b.hall.lane = .main)
    (wd : Avg.Wide b.slip.year.B0 U)
    (sec : ∀ j, Wallet.secure b v j U)
    (exp : Wallet.expires b v 9 U) (r : Remote U b v .full) :
    QuietBox b v U := by
  refine quietBox m ⟨wd,?_⟩ exp
  intro a ha
  have mem := (pole_cells.mp (dawn_cells.mp ha).1).1
  rcases lt_or_ge a.rank 3 with lo | hi
  · exact fun e => (r a mem lo e).fenced
  · exact (relays_of_main mem hi).net m (sec _)

end

section
open ZoomCalc Relay Silo Stage

variable [Request] [Design] [Forecast] [Block] [Press]
variable [Zoom]

/-- End of the pivot patch. -/
theorem open_docket [T.Disk.Engine] [D.Geo.Widget] [Inset] (p : Packet)
    (hd : 0 < p.hall.d) {x} (hx : p.hall.d ^ s 630 ≤ p.hall.level x) (k v) :
    (p.docket k).alpha (v,x) = 1 := by
  dsimp only [Packet.docket]
  split
  · rfl
  exact ramp.outer hd ((mul_le_of_le_one_left (by positivity) (by norm_num)).trans hx)

variable [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Grain] [Peaks] [Loom] [Facia]
variable {b d : Brochure} {i : Bool} {v : K}

omit [Aperture] [Vista] [Bell] [AlmanacTables] in
theorem Plays.seat_room [Calendar] (h : Plays b) {t} (ht : t ∈ Wallet.bids) :
    Avg.Wide b.slip.year.B0 (seat i b v t) :=
  D.Scope.Room.mono (h.wide ht)
    (show b.slip.year.x * c 92 ≤ _ from by eprice [b.slip.year.pos])

variable [Rider] [Keel] [Meridian] [Lock]

theorem Licensed.plays [Calendar] {p : Province} (l : Licensed p b d) (hp : p.OK) :
    PlaysOn b d := by
  obtain ⟨e,h,eq⟩ := l
  obtain ⟨rfl,rfl,pair,-⟩ := Relay.Coupon.mk.inj eq
  exact playsOn hp h pair

open Stage.Scenario

variable [Script] [Desk.Compact] [Scenario] [Cast] [Hand]
variable [T.Glide.Early] [RSky.Lamp] [Harbor.Morn] [Harbor.Shed]
variable [Station.Backdrop] [Station.DawnStock] [Ell.KRespond]
variable [Shade] [NomNow] [NomNext] [D.Geo.Widget]
variable [Silver] [T.Disk.Engine] [Inset]
attribute [local instance] Scenario.calendar

abbrev blocking (i : Bool) (v : K) := seat i current v 4

/-- Run specialized to a two-year step. -/
abbrev runOf (i : Bool) (sheet : Radial.Sheet) (coat : K → Coat K KC) (g : K → Cloth K) : Run :=
  ⟨doublePacket, i, sheet, current, ahead, coat, g⟩

theorem Back.for_pair (b : Back)
    (hp : Province.actual.OK) (hd : 0 < hall.d)
    (hb : Licensed Province.actual current ahead)
    (l : Licensed Province.actual (leaf i nowOffice) (leaf i nextOffice))
    (r : Remote (blocking i v) current v .full)
    (r' : Remote (blocking i v) ahead v .lite)
    (ready : (doublePacket.docket (primary i)).Ready)
    {sheet : Radial.Sheet} {coat : K → Coat K KC} {g : K → Cloth K}
    (bed : Set.EqOn (fun x => sheet (v,x)) (g v) (blocking i v))
    (q : ∀ a, Relays a → Silent (Pen.Print.staff current.slip.page) (coat v a) (blocking i v)) :
    (runOf i sheet coat g).Paired v (blocking i v) := by
  have good : (4:ℝ) ∈ Wallet.bids := by norm_num [Wallet.bids]
  obtain ⟨fy,fz⟩ := b.faces hp hb l v
  have e : blocking i v = seat i (leaf i nowOffice) v 4 :=
    b.toFront.address (by norm_num)
  have a := l.plays hp

  refine ⟨rfl,ready,fun x hx => open_docket doublePacket hd
    (b.plays.depth (by norm_num) hx).le _ _,b.plays.seat_room good,?_,?_,?_,?_,q,bed⟩
  · rintro (_|_)
    · exact b.trail.guard b.main good
    · exact b.plays.guard b.main good
  · rw [e]
    rintro (_|_)
    · exact a.guard b.main good
    · exact a.play.guard b.main good
  · rintro (_|_)
    · exact r'
    · exact r
  · rintro (_|_)
    · exact ⟨b.main,rfl,b.nom.symm,fz⟩
    · exact ⟨b.main,rfl,(b.toFront.nom (by norm_num)).symm,fy⟩

end

section
open Relay

variable [Request] [Design] [Forecast] [Press]

theorem listOK [PiecerAll] [Head] [Harmony] : ListOK where
  cells crop := by rw [Harmony.cells,Harmony.cells]
  rank := by
    intro crop
    rw [Harmony.cells]
    intro a h
    obtain ⟨r,c,_,rfl⟩ := listed_iff.mp h
    change r.rank ∈ Set.Icc 3 9
    cases r <;> decide

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Palace.listOK

/-!
# Quartz: Three regions at the renewal

ADS `rattach`. Clients here are splice comparisons in a general step,
and comparisons at the initial polar junction. The geography tests
are rather different.

* Clear of the mouth of the relay: on renewal zones the
  short-chord layers are out of the picture, even in the following year.
* In addition we use a region *including* the mouth (comparison
  unaffected by lips), and
* a special high-payment zone at low depth, excluding an aperture
  (comparison unaffected by polar layer).

For high payments at the exposed end, the two methods are
polar earnings in the chamber itself and using a quiet comparison on
the other side. We need not join them on a stitch: once geometry
and widths are settled, these earnings are purely pointwise.
-/

section

open ZoomCalc Stage Relay Silo D D.Scope
variable [Request] [Design] [Forecast] [Zoom]

/-- Initial threshold. -/
abbrev bar (y : Slip) : K := 1e7 * y.dial.a

/-- Region used for startup comparison. -/
abbrev balcony (b : Brochure) := above b.hall.ann (bar b.slip)

/-- Special high-payment zone at startup. -/
abbrev boxSeat (b : Brochure) := outer b.hall.ann b.slip.dial (bar b.slip)

theorem bar_low (y : Slip) : 30 * y.dial.a ≤ bar y :=
  mul_le_mul_of_nonneg_right (by norm_num) y.scale.a_pos.le

theorem bar_a (y : Slip) : y.dial.a ≤ bar y :=
  le_mul_of_one_le_left y.scale.a_pos.le (by norm_num)

theorem bar_pos (y : Slip) : 0 < bar y :=
  y.scale.a_pos.trans_le (bar_a y)

theorem scope_width (y : Slip) : Scope.width y ≤ y.year.B0 := by
  dsimp only [Scope.width]
  eprice [y.pos]

section
variable {a : T.Glide.Ann K} {y : Slip} (w : Scope.Weather a y)
include w

theorem bar_tiny : 100 * bar y < y.dial.Ldiam := by
  have h := w.lipDiam_Ldiam
  change 1e40 * (20 * _) ≤ _ at h
  unfold bar
  linarith only [h,y.scale.a_pos]

theorem bar_threshold : Threshold y.dial (bar y) where
  pos := bar_pos y
  cap := by
    have h : y.dial.Ldiam ≤ y.dial.Hdiam := w.diam_le .low
    linarith only [bar_tiny w,h,bar_pos y]
  lip := .inr (bar_low y)

end

/-! ## Geography of an annual program -/

variable [Block] [Press] [Loom] [T.Disk.Engine] [Geo.Widget]

abbrev foam (b : Brochure) := (Geo.Widget.flagsK b.print.hall b.print.year).sound

/-- Upper bound at the mouth also for changes of crop. -/
def Receding (b : Brochure) : Prop :=
  ∀ v q a, a ∈ cells .main q → a.rank < 3 →
    Dead (b.stave q a v) (above b.hall.ann (4 * b.slip.dial.Hdiam))

structure Globe (b : Brochure) : Prop extends Beyond b where
  view : Scope.View b
  froth : Geo.Foam b.hall.ann b.slip.dial (foam b)
  receding : Receding b

namespace Globe

variable {b : Brochure} {v : K} {x : KV 4} {U : Set (KV 4)}
variable (g : Globe b)
include g

theorem remote (deep : ∀ x ∈ U, Gulf.collar b ≤ b.hall.level x) (q) :
    Remote U b v q :=
  fun a ha low e => (g.receding v q a ha low e).sub
    (fun x hx => Fuzzy.of_le (g.high.le.trans (deep x hx)))

theorem separates (deep : ∀ x ∈ U, Gulf.collar b ≤ b.hall.level x) :
    Disjoint U (D.G.area b.hall b.slip) := by
  refine (Scope.separate _ _ (Fuzzy.of_le (bar_a _))).mono_left ?_
  have a := (bar_threshold g.view.weather).cap
  intro x hx
  exact Fuzzy.of_le (a.trans ((mul_le_mul_of_nonneg_right (by norm_num)
    b.slip.scale.Hdiam_pos.le).trans (g.high.le.trans (deep x hx))))

theorem indoor (hx : b.hall.level x ≤ 4 * b.slip.dial.Ldiam) :
    b.hall.level x < Gulf.collar b :=
  hx.trans_lt ((mul_le_mul_of_nonneg_left (g.view.weather.diam_le .low)
    (by norm_num)).trans_lt g.high)

theorem shallow (hx : x ∈ boxSeat b) :
    b.hall.level x < Gulf.collar b :=
  g.indoor (by rw [show (4 : K) = 2 * 2 by norm_num,mul_assoc]; exact
    Fuzzy.two_mul hx.1.2 (mul_nonneg (by norm_num) b.slip.scale.Ldiam_pos.le))

private theorem prof {a} (ha : a ∈ cells .main .full) (e) :
    Scope.Profile b.hall.ann b.slip.dial a ((b.stave .full a v).wing e) :=
  g.view.profile a (g.main ▸ ha) v e

variable [ListOK]

theorem mat : Mat b v (balcony b) where
  main := g.main
  wide :=
    let w := g.view.weather
    (w.room_above w.width_fee' (w.width_low (Fuzzy.of_le (bar_a _)))).mono (scope_width _)
  net _ ha e := (g.prof (pole_cells.mp ha).1 e).fenced_above g.view.weather
    (bar_threshold g.view.weather)
  lip a ha h e := by
    obtain ⟨_,t⟩ := (g.prof (v:=v) ha e).short (by rw [Geo.lip_rank h]; decide)
    apply t.dark_lip_above _ (bar_low _)
    obtain ⟨r,c⟩ := of_decide_eq_true h
    simp [Geo.row,r,c]

theorem box : QuietBox b v (boxSeat b) where
  wide :=
    let w := g.view.weather
    (w.room_outer w.width_fee (w.width_low (Fuzzy.of_le (bar_a _)))
      (by linarith only [bar_pos b.slip,b.slip.scale.Hdiam_pos])).mono (scope_width _)
  keep _ ha e := (g.prof (pole_cells.mp (dawn_cells.mp ha).1).1 e).fenced_outer
      g.view.weather (bar_threshold g.view.weather)
  quiet _ ha nine e := (g.prof (pole_cells.mp ha).1 e).dark_outer g.view.weather
      (nine ▸ (by decide)) (nine ▸ (by decide))

end Globe

variable [Grain]
open Polaris

/-- Exposure pay brackets below summit. -/
structure Economy (b : Brochure) (v : K) (x : KV 4) (j : Year.Rank) : Prop where
  low : j ≤ 8
  bottom : bar b.slip ≤ b.hall.level x
  through : b.through ((j.val : ℤ)-1) v x ≤ 17.5

/-- Gold at low depth without an aperture. -/
structure Gold (b : Brochure) (x : KV 4) : Prop where
  bottom : bar b.slip ≤ b.hall.level x
  low : b.hall.level x ≤ 2 * b.slip.dial.Ldiam
  out : ¬ b.slip.dial.Admit b.hall.ann 240 x

/-- Summit bracket: annular gold or exposure clearance. -/
def Royal (b : Brochure) (v : K) (x : KV 4) : Prop :=
  Gold b x ∨ x ∈ Wallet.lee b v 8 16

/-- Ticket and chamber geometry through the polar solver. -/
structure House (b : Brochure) (p : Pier) : Prop extends Globe b where
  steady (v) : b.ledger v = b.ledger 0
  plan : Gulf.Plan b
  safe : Wallet.PierSafe b p
  depth (x) : 0.088 ≤ b.hall.R x → Gulf.collar b < b.hall.level x
  s_pos : 0 < b.hall.s

namespace House
variable {b : Brochure} {p : Pier} {v : K} {x : KV 4}
variable (h : House b p)
include h

theorem steady_through (j) : b.through j v = b.through j 0 := by
  unfold Brochure.through
  rw [h.steady]

theorem merged {k} (ge : 3 ≤ k) :
    b.through k v x = max (foam b false k x) (Gulf.score b k v x) := by
  unfold Brochure.through Ticket.through mergeScore
  rw [ite_eq_right (not_lt.mpr ge),ite_eq_left h.main]
  rfl

theorem bracket
    (bottom : bar b.slip ≤ b.hall.level x) {j : Year.Rank}
    (through : b.through ((j.val : ℤ)-1) v x ≤ 0.977) :
    Economy b v x j ∨ Royal b v x := by
  rcases le_or_gt j 8 with cheap | expensive
  · exact .inl ⟨cheap,bottom,through.trans (by norm_num)⟩
  right; right
  let k : ℤ := j.val - (1 : ℤ)
  change 8 < j.val at expensive
  have hi : 8 ≤ k := by omega
  rw [h.merged (by omega)] at through
  obtain ⟨dry,wet⟩ := max_le_iff.mp through
  refine ⟨?_,?_⟩
  · by_contra! lo
    have pad : b.hall.level x ∈ Set.Icc (2.1 * b.slip.dial.a) (2 * Gulf.collar b) :=
      ⟨le_trans (mul_le_mul_of_nonneg_right (by norm_num) b.slip.scale.a_pos.le) bottom,
       by linarith only [show b.hall.level x < Gulf.collar b from lo,(bar_pos _).trans_le bottom]⟩
    have nope {y : K} (l : y ≤ 0.977) (t : Geo.AtLeast y 10) : False := by
      have g := (t 1 (by norm_num)).trans l
      rw [map_one] at g
      norm_num at g
    rcases (h.plan.land h.froth).fill (j := k) (v := v) (by omega) pad with a | a
    · exact nope dry a
    · exact nope wet a.2
  · intro t ht
    refine ((h.plan.mono (by decide) hi v x).trans wet).trans ?_
    have q := K.real_strictMono ((show (1:ℝ) < 16 from by norm_num).trans ht)
    rw [map_one] at q
    exact le_trans (by norm_num) q.le

theorem inlet (bottom : bar b.slip ≤ b.hall.level x) :
    Economy b v x 0 := by
  refine ⟨by decide,bottom,?_⟩
  unfold Brochure.through Ticket.through mergeScore
  rw [ite_eq_left (by decide)]
  change foam b false _ _ ≤ _
  rw [h.froth.bottom false (by decide)]
  norm_num

theorem jackpot (bottom : bar b.slip ≤ b.hall.level x)
    (low : b.hall.level x ≤ 3 * bar b.slip)
    (out : ¬ b.slip.dial.Admit b.hall.ann 240 x) :
    Royal b v x :=
  .inl ⟨bottom,by linarith only [bar_tiny h.view.weather,bar_pos b.slip,low],out⟩

theorem bottom (r : Royal b v x) : bar b.slip ≤ b.hall.level x :=
  r.elim Gold.bottom fun t => (bar_threshold h.view.weather).cap.trans
    ((mul_le_mul_of_nonneg_right (by norm_num) b.slip.scale.Hdiam_pos.le).trans
      (h.high.le.trans t.1))

/-- Score test for the summit bracket. -/
theorem summit (r : Royal b v x) :
    b.through 8 v x ≤ 17.5 ∨
      (b.hall.level x ≤ 2.1 * b.slip.dial.Ldiam ∧ ¬ b.slip.dial.Admit b.hall.ann 240 x) := by
  rcases r with t|t
  · exact .inr ⟨t.low.trans (mul_le_mul_of_nonneg_right (by norm_num)
      b.slip.scale.Ldiam_pos.le),t.out⟩
  left
  rw [h.merged (by decide)]
  have q := t.2 17 (by norm_num)
  rw [map_ofNat] at q
  exact max_le ((h.through _ _ t.1).trans (by norm_num)) (q.trans (by norm_num))

/-! ## Startup royal comparison, outside polar hall -/

theorem no_slab (hx : b.hall.level x ≤ 4 * b.slip.dial.Ldiam) :
    x ∉ p.slab := fun e =>
  (h.toGlobe.indoor hx).not_ge (h.depth x
    (le_trans (by norm_num) (h.safe.slab e).1.1)).le

theorem no_slab_box (hx : x ∈ boxSeat b) :
    x ∉ p.slab := fun e =>
  (h.toGlobe.shallow hx).not_ge (h.depth x
    (le_trans (by norm_num) (h.safe.slab e).1.1)).le

theorem no_patch (hx : x ∈ boxSeat b) :
    x ∉ Wallet.patch b := by
  intro e
  have z : Grain.p ≤ 1/100 := Grain.tiny.trans (by norm_num)
  have s : Real.sqrt Grain.p ≤ 1 := Real.sqrt_le_one.mpr (z.trans (by norm_num))
  have ep : Grain.ep ≤ 1/100 :=
    (mul_le_of_le_one_left Grain.pos.le s).trans z
  have q : K.real Grain.ep ≤ 1/100 := by
    simpa only [map_div₀,map_one,map_ofNat] using K.real_strictMono.monotone ep
  have a := (abs_le.mp e.1).1
  exact (h.toGlobe.shallow hx).not_ge (h.depth x (by linarith only [a,q])).le

theorem hall (r : Royal b v x) (e : x ∈ p.slab) : x ∈ p.hall 16 := by
  rcases r with t|t
  · exact (h.no_slab (t.low.trans (mul_le_mul_of_nonneg_right (by norm_num)
      b.slip.scale.Ldiam_pos.le)) e).elim
  · rw [← h.safe.public_lee v (by norm_num)]
    exact ⟨e,t⟩

theorem polar_on (e : x ∈ p.slab) : Shutter.polar b.hall (v,x) = 1 := by
  have t := h.safe.slab e
  refine Shutter.polar_on h.s_pos (le_trans (by norm_num) t.1.1) ?_
  exact t.2

end House

section
omit [Request] [Design] [Forecast] [Block] [Press] [Loom] [T.Disk.Engine] [Geo.Widget] [Grain]
theorem cold_side (p : Pier) {c d : ℝ} (lt : c < d) :
    Disjoint (p.cold c) (p.behind d) := by
  rw [Set.disjoint_left]
  intro x xc xd
  have g : 0 < (d-c)/2 := by linarith
  have t := not_le.mp fun h => xc.2 ⟨_,g,h⟩
  have u := not_le.mp fun h => xd.2 ⟨_,g,h⟩
  rw [map_div₀,map_ofNat,map_sub] at t u
  linarith
end

namespace House
variable {b : Brochure} {p : Pier} {v : K} {x : KV 4}
variable (h : House b p)
include h

/-- The part of the startup splice comparison done horizontally.

Inside the polar slab, royal points enter the polar chamber itself instead.
Outside, we give clearance for the high-accuracy erasure, with a region
for the horizontal comparison. The region need not be the same as
the actual exposure on which we need earnings. -/
theorem row [ListOK] (r : Royal b v x) (out : x ∉ p.slab) :
    x ∉ Wallet.patch b ∧
    ∃ U, x ∈ U ∧ QuietBox b v U ∧ Disjoint U (p.behind 0.35) := by
  rcases r with t|t
  · have q : x ∈ boxSeat b := ⟨⟨Fuzzy.of_le t.bottom,Fuzzy.of_le t.low⟩,t.out⟩
    exact ⟨h.no_patch q,_,q,h.toGlobe.box,
      Set.disjoint_left.mpr fun _ hx e => h.no_slab_box hx e.1⟩
  constructor
  · exact fun e => out (h.safe.patch_slab v ⟨⟨t.1,t.2.mono (by norm_num)⟩,e⟩)
  use Wallet.refuge b p v 16 0.33
  obtain ⟨w,s,n⟩ := h.safe.refuge_safe v (a := 16) (t := 0.33) (by norm_num) (by norm_num)
  refine ⟨⟨t,.inl out⟩,quietBox_of_remote h.main ?_ s n
    (h.toGlobe.remote (fun _ hx => hx.1.1) _),Set.disjoint_left.mpr fun _ e d => ?_⟩
  · exact Scope.Room.mono w (by eprice [b.slip.pos])
  · exact Set.disjoint_left.mp (cold_side p (by norm_num)) (e.2.resolve_left (fun k => k d.1)) d

/-! ## Renewal zone at startup -/

variable [Desk] [Calendar] [Peaks] [Facia] {i : Bool}

theorem royal_seat (pp : Plays b) (e : x ∈ seat i b v 8.5) :
    Royal b v x ∧ (x ∈ p.slab → p.δ ≤ |p.R x - p.j|) := by
  have q : x ∈ Wallet.lee b v 9 10 := (pp.split (by norm_num [Wallet.bids])).mp
    ⟨i,seat.mono (by norm_num) e⟩
  exact ⟨.inr ⟨q.1,fun t ht => (h.plan.mono (by decide) (by decide) v x).trans
    (q.2 t (lt_trans (by norm_num) ht))⟩,h.safe.protected_waist v x q⟩

end House

omit [Grain]
variable [Bell] [AlmanacTables] [Desk] [Calendar] [Desk.Compact] [Forecast.Ready]

theorem globe_of_physical (cal : Calendar.lane = .main)
    {i} (r : Calendar.Run i) {b : Brochure}
    (main : b.hall.lane = .main) (y : b.slip = Calendar.slip i)
    (d : b.hall.d = Calendar.scale) (view : Scope.View b)
    (f : Geo.Foam b.hall.ann b.slip.dial (foam b))
    (t : ∀ crop, ∀ a ∈ Geo.cells b.hall.lane, ∀ e,
      Geo.Tide b.hall.ann b.slip.dial (foam b) (Geo.row a) crop
        ((Geo.Widget.staveK b.print.hall b.print.year crop a).wing e)) :
    Globe b where
  toBeyond := beyond_row cal r y d main f
  view := view
  froth := f
  receding := by
    intro v q a ha low
    rw [← main] at ha
    have inner : sector b.hall.lane a = .inner := sector_inner.mpr low
    rw [Brochure.stave,Ticket.stave,inner]
    intro e
    refine (t _ _ ((mem_cells_inner inner).mp ha).1 e).dark_above ?_
    linarith only [view.weather.diam_le (Geo.row a),b.slip.scale.Hdiam_pos]

end

open ZoomCalc

variable [Zoom]

theorem floor_radius {h : Hall K} {x} (f : h.floor x ≤ 0.2) :
    |Hall.radius x - 3| ≤ 0.3 := by
  linarith only [(max_le_iff.mp f).1]

variable [Request] [Design] [Forecast]

theorem floor_scan {h : Hall K} {x} (main : h.lane = .main)
    (y : Slip) (e : y.X = mon (-y.x))
    {t} (lo : -1 ≤ t) (scan : h.Scan y.X t x) : h.floor x ≤ 0.2 := by
  have p : 0 < y.X := e.symm ▸ mon_pos _
  refine (scan.2 main).trans ?_
  rw [Hall.rim,div_eq_mul_inv _ y.X]
  have q : (2-t) * y.X⁻¹ ≤ 3 * y.X⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith only [lo]) (by positivity)
  linarith only [q,tiny y e]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace
