module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Brief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.MarshalCoupon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep.Schedule
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Reading a synthetic call

First read its effective graph and density for the patched metric.
Credentials allow the graph to be used in joining at an exposure.
Some ingredients (existence of the reading, darkening in vacuum,
archive decoding and homogeneity) don't need sharp width or hours
(equivariance) but we have both. Comparison of two readings through
the synthetic call coupons is an ingredient both of ingress
estimates and of passing outgoing zone checks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open Ultra ZoomCalc Raw EE.Spot Crew Radial Lantern Marshal
open scoped Matrix

section Ticket
variable [Zoom] (a : CallTicket)

/-- Read a ticket, returning complex density (actually real here). -/
def showFilm : Film where
  bed := a.bed
  field := a.energy
  eff := complexify a.estate

end Ticket

variable [Request] [Design] [Forecast] [Zoom] [Pen.Press] [Pen.Chief]

structure Booth where
  d : Docket
  i : Ink
  g : Sheet

namespace Booth

variable (a : Booth)

abbrev office := a.d.office a.i
abbrev y := a.d.y
abbrev eff := a.office.eff a.g
abbrev patched := a.d.patch a.g

/-- Ticket at a spectator. -/
abbrev ticket (v : K) := a.d.ticket a.i v a.patched

def movie : Movie := fun v => showFilm (a.ticket v)
abbrev roll := a.movie.roll
abbrev offer (v : K) := (a.roll v).offer (slice a.g v)
abbrev light := Lantern.light a.roll

abbrev gauge (w : ℝ) := w + a.d.fee

structure Eligible (w : ℝ) : Prop where
  ready : a.d.Ready
  bedside : a.d.Bedside
  charged : a.d.Charged a.i
  standing : a.office.Standing a.g
  healthy : ∀ x, Healthy (a.patched x)
  pos : 0 < w
  band : a.d.Band w
  thin : a.d.Thin a.i w
  width : UniformZ w a.patched

structure Rotary (group : Set Turn) : Prop where
  law : a.d.Rotary a.i group
  invariant : invariant group a.g

variable {a} {w : ℝ}

namespace Eligible

theorem trusted (h : a.Eligible w) : a.d.Trusted a.patched :=
  h.bedside.patch h.standing

variable [Marshal.Theory]

theorem paid (h : a.Eligible w) : a.d.Paid a.i a.patched :=
  h.ready.paid h.charged h.trusted

theorem clear (h : a.Eligible w) :
    Clear (a.gauge w) a.y.crewFund a.roll where
  film :=
    { width_pos := add_pos h.pos a.d.fee_pos
      pay := le_trans
        (mul_le_mul_of_nonneg_left (add_le_add_left h.band.hi _) (by norm_num))
        (by eprice [a.y.pos])
      healthy v x := h.healthy _
      body := h.width.mono' (le_add_of_nonneg_right a.d.fee_pos.le)
      hol := (h.paid.width h.band h.thin h.width).hol
      lifts := h.paid.lifts
      price := h.paid.price }
  central v := Lantern.central (fun _ hz _ ha => h.paid.dilate _ _ _ _ hz ha)

theorem good (h : a.Eligible w) (v : K) : Good (a.roll v) :=
  h.clear.good v

end Eligible
end Booth

section Turns
omit [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]

/-- Joint spectator-time symmetry. -/
def shift (u t : K) : Turn :=
  ⟨1, by simp, fun i => by simp, fun _ => t, (· + u)⟩

theorem shift_bed {G : Set Turn} {u t : K} {g : Sheet}
    (s : shift u t ∈ G) (inv : invariant G g) (v x) :
    g (v+u, AxK.shiftT t x) = g (v,x) := by
  simpa [Turn.act,shift,Wash.shift_eq] using inv _ s (v,x)

variable [AxK.Theory]

def rotate (θ : K) : Turn :=
  ⟨AxK.rotM θ,
    by rw [AxK.transpose_rotM, ← AxK.rotM_add, neg_add_cancel, AxK.rotM_zero],
    fun i => by fin_cases i <;> rfl,
    fun _ => 0,id⟩

end Turns

namespace Booth

variable [Marshal.Theory]
variable {a : Booth} {w : ℝ} {G : Set Turn}

namespace Eligible
variable (h : a.Eligible w) (r : a.Rotary G)
include h r

theorem turn {b} (s : b ∈ G) (v x p) (hp : ExactPrice 0 p) :
    (a.roll (b.spectator v)).field
      (b.O *ᵥ x + Pi.single 0 (b.time v), b.O *ᵥ p) = (a.roll v).field (x,p) :=
  (h.ready.rotary h.bedside h.charged r.law h.standing r.invariant s v).energy _ _ hp

theorem hours {u t} (s : shift u t ∈ G) : Hours a.roll u t where
  bed v x := shift_bed s (r.law.patch _ r.invariant) v x
  field v x p hp := by simpa [shift, Wash.shift_eq] using h.turn r s v x p hp

theorem axial [AxK.Theory] (s : ∀ θ, rotate θ ∈ G) (v) : Axial (a.roll v) where
  bed θ x := by
    simpa [rotate,Turn.act,AxK.rotM_mulVec] using! r.law.patch _ r.invariant _ (s θ) (v,x)
  field θ x p hp := by
    simpa [rotate,AxK.rotM_mulVec] using h.turn r (s θ) v x p hp

end Eligible
end Booth

/-! ## Rendering the ordinary graph -/

section Render
variable [Marshal.Display]

omit [Zoom] in
/-- Archive offer using the image of a synthetic offer. -/
def render (r : Reel) (g : MetricSlice ℝ) (scale : ℝ) : Fare.Offer ℝ :=
  ⟨g, Prize.load scale (r.patch g) (r.pulse g)⟩

variable [Marshal.Theory] [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [Plate.ShellTheory]

theorem Booth.Eligible.link {a : Booth} {w v} (h : a.Eligible w)
    {r : Hy Reel} {g : Hy (MetricSlice ℝ)} {scale : Hy ℝ} {σ : K} {d : ℝ}
    (L : a.d.Link a.i v r)
    (bed : Models (slice a.g v) g)
    (read : Reads σ scale) (price : ExactPrice d σ) (bound : a.gauge w ≤ d) :
    ModelsOn (a.offer v).lamp (render r g scale).lamp Plate.band :=
  (h.clear.film.frame v).renders (L.patch bed)
    (L.seat_pulse h.ready h.charged.toUsable h.trusted bed).2 read price bound

end Render

/-! ## Purchases -/

variable {q win tax p r : ℝ} {U : Set (KV 4)} {x : KV 4}

/-- Effective comparison paid for by a metric comparison.
The ticket's bed is patched. -/
structure Spend (U : Set (KV 4)) (q win tax p : ℝ) (a b : CallTicket) : Prop
    extends Difference U q win tax p a b where
  bed : PriceOn U p (a.bed - b.bed)

section Ticket
omit [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]

/-- Move to a smaller comparison area; keep full rates. -/
theorem Spend.restrict {a b : CallTicket} (s : Spend U q win tax p a b)
    {V} (sub : V ⊆ U) : Spend V q win tax p a b :=
  ⟨s.toDifference.restrict sub,s.bed.subset sub⟩

theorem buy {a b : CallTicket} (c : Compare U q win tax a b)
    (bed : PriceOn U p (a.bed - b.bed)) : Spend U q win tax p a b :=
  ⟨c bed,bed⟩

theorem Spend.near {a b : CallTicket} (s : Spend U q win tax p a b)
    (hp : 0 < p) (rq : r ≤ q) (rp : r ≤ p) (hx : x ∈ U) :
    Near r (showFilm a).toScreen (showFilm b).toScreen x :=
  ⟨(s.bed x hx).high hp,
    fun _ hz => (s.energy _ ⟨hz,hx⟩).mono (le_min rq rp)⟩

variable [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [Plate.ShellTheory]

theorem Spend.matchesHere {a b : CallTicket} (s : Spend U q win tax p a b)
    (hp : 0 < p) (rq : r ≤ q) (rp : r ≤ p) (rt : r ≤ p - tax)
    (ga : Good (showFilm a).toScreen) (gb : Good (showFilm b).toScreen) (hx : x ∈ U) :
    Match r (showFilm a) (showFilm b) x where
  eff i j := by
    change Price _ ((a.estate x i j : KC) - (b.estate x i j : KC))
    rw [← KC.ofK_sub]
    exact ((s.estate x hx).mono (le_min rq rt) i j).ofK
  lamp _ hz := (s.near hp rq rp hx).lamp ga gb hz

end Ticket

namespace Booth

variable (a b : Booth)

/-- A solver comparison, with matching patch in the region of interest. -/
structure Linkage (U : Set (KV 4)) (q win tax : ℝ) (v v' : K) : Prop where
  law : a.d.Coupled b.d a.i b.i v v' U q win tax
  patch : a.d.PatchMatch b.d v v' U

variable {a b} {w t : ℝ} {v v' : K}

theorem Linkage.buy (c : a.Linkage b U q win tax v v')
    (ha : a.Eligible w) (hb : b.Eligible t)
    (bed : PriceOn U p (slice a.g v - slice b.g v')) :
    Spend U q win tax p (a.ticket v) (b.ticket v') :=
  ⟨c.law.patch ha.bedside hb.bedside c.patch ha.standing hb.standing bed,
    c.patch.price ha.bedside bed⟩

section
variable [Marshal.Theory] [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [Plate.ShellTheory]

theorem Linkage.fare (c : a.Linkage b U q win tax v v')
    (ha : a.Eligible w) (hb : b.Eligible t)
    (pos : 0 < p) (pq : p ≤ q)
    (bed : PriceOn U p (slice a.g v - slice b.g v')) :
    Fare.Close p U (a.offer v) (b.offer v') :=
  Lantern.close (ha.good _) (hb.good _) bed
    (fun _ hx => (c.buy ha hb bed).near pos pq le_rfl hx)

theorem Linkage.matchesHere (c : a.Linkage b U q win tax v v')
    (ha : a.Eligible w) (hb : b.Eligible t)
    (hp : 0 < p) (rq : r ≤ q) (rp : r ≤ p) (rt : r ≤ p - tax)
    (bed : PriceOn U p (slice a.g v - slice b.g v')) (hx : x ∈ U) :
    Match r (a.movie v) (b.movie v') x :=
  (c.buy ha hb bed).matchesHere hp rq rp rt (ha.good _) (hb.good _) hx

end

/-! ## Earnings where patching is trivial -/

/-- Patch absent at a place. -/
def Open (a : Booth) (v : K) (x : KV 4) : Prop :=
  NearZ x {y | a.d.alpha (v,y) = 1}

section
omit [Pen.Press] [Pen.Chief]

theorem open_of_wide (wide : Avg.Wide q U) (alpha : ∀ y ∈ U, a.d.alpha (v,y) = 1)
    (hx : x ∈ U) : a.Open v x :=
  ⟨q, fun _ hy => alpha _ (wide _ hx hy)⟩

theorem Open.germ (h : a.Open v x) : NearZ x {y | a.patched (v,y) = a.g (v,y)} :=
  h.mono fun _ hy => Docket.patch_eq hy _

theorem Open.patched (h : a.Open v x) : a.patched (v,x) = a.g (v,x) := by
  obtain ⟨_,k⟩ := h.germ
  exact k mem_disc_self

end

variable [Crew.Theory]

theorem Open.eff (h : a.Open v x) : a.eff (v,x) = (a.ticket v).estate x :=
  a.d.eff_here a.i h.germ

theorem Open.earn (h : a.Open v x) (e : Price q (a.eff (v,x))) :
    Price q ((a.movie v).eff x) := by
  rw [h.eff] at e
  exact fun i j => (e i j).ofK

end Booth
end

/-! ## The exposure checkpoint

Now we know how to read an offer back from the archive.
This consists of not only testing agreement of a metric with a
swept metric, but also optical agreement and absence of phase
corrections. For the location test we use the score with the survey
ledger itself. All three tests concern the **solo** survey --
the one that can be reproduced at the next step.
-/

section
open Ultra ZoomCalc Silo Stage Marshal

def primary (i : Bool) : Case := bif i then .high else .low

def cost (i : Bool) {A : Type} (a : Relay.Atlas A) := bif i then a.hi else a.lo

variable [Request] [Design] [Forecast] [Block]

section
variable [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Brief] [Relay.Loom] [Sweep.Broadside] [Pen.Press] [Pen.Chief] [Display]

def scorebook (i : Bool) (p : Input) (t s : Bus) :=
  Relay.Loom.atlasRaw (imprint p)
    (bif i then Brief.hiLedger p t s else Brief.loLedger p t s)

def survey (i : Bool) (p : Input) (t s : Bus) :=
  bif i then Sweep.printUpper p t s else Sweep.printLower p t s

def ask (i : Bool) (p : Input) (t s : Bus) : RateCard ℝ where
  zone := {x | cost i (scorebook i p t s) x ≤ 8}
  offer := render (Brief.reel p t s (primary i)) (survey i p t s) (Fare.allowance p.almanac)

variable [Warden.Home] [Plate.Gallery]

def exposures : CheckTest :=
  fun p t s => p.lane = .main → ∀ i, charge (ask i p t s) p s

stage_check exposures

section
open Stage.Scenario
variable [Script] [Cast] [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
attribute [local instance] Scenario.calendar

theorem exposures.get [Read] (m : lane = .main) (p : (Calendar.slip 0).age ≠ 0)
    (i : Bool) :
    Ev (charge (ask i point Cast.token Hand.old) point Hand.old) := by
  refine (Scenario.link_here.age.and Hand.checkpoint).mono ?_
  intro _ ⟨e,h⟩
  refine Read.get _ _ _ (h ?_) m i
  intro ez
  apply p
  rw [← e]
  ext
  change min Desk.here.i.toNat 31 = 0
  rw [ez]; decide

variable [Written]

theorem exposures.suffices
    (main : lane = .main → ∀ i, Ev (charge (ask i point.next Hand.incoming Written.new)
      point.next Written.new)) :
    Ev (exposures point.next Hand.incoming Written.new) := by
  by_cases m : lane = .main
  · refine ((main m true).and (main m false)).mono ?_
    intro _ h _ i
    cases i
    · exact h.2
    · exact h.1
  · exact .of_forall fun k => (m k).elim

end

/-! ## Reading conditions at the summit and next exposure -/
open EE.Spot Crew Radial

variable [Zoom]

/-- Bridge to archived data. -/
structure Image (a : Booth) (i : Bool) (p : Hy Input) (t s : Hy Bus)
    (atlas : Relay.Atlas K) (v : K) : Prop where
  docket : a.d.Link a.i v (Brief.reel p t s (primary i))
  bed : Models (slice a.g v) (survey i p t s)
  atlas : atlas.Link (scorebook i p t s)

omit [Warden.Home] [Plate.Gallery]

namespace Image
variable {a : Booth} {i : Bool} {p : Hy Input} {t s : Hy Bus} {atlas : Relay.Atlas K} {v : K}
variable (h : Image a i p t s atlas v)
include h

theorem fee [Marshal.Theory] [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [Plate.ShellTheory]
    {w} (e : a.Eligible w) (y : Slip)
    (aligned : a.y = y.year)
    (r : y.toAlmanac.Link p.almanac)
    (X : y.X = mon (-y.x)) :
    PriceList (a.offer v) (ask i p t s) := by
  refine ⟨h.bed, e.link h.docket h.bed
    (Fare.allowance_read r ?_) (Fare.allowance_price y ?_) ?_⟩
  · rw [X]; exact mon_pos _
  · rw [X]; exact .mon _
  · refine le_trans (add_le_add_left e.band.hi _) ?_
    change a.y.B0 + a.y.x / a.y.menu.v 244.75 ≤
      4 * (y.year.f * y.year.menu.v 234.8)
    rw [aligned]; eprice [y.year.pos]

omit [Pen.Press] [Pen.Chief] [Display] in
theorem score : Models (cost i atlas) (cost i (scorebook i p t s)) := by
  cases i
  · exact h.atlas.lo
  · exact h.atlas.hi

/-- The raw zone margin for ingress. -/
theorem inZone (x) (hx : Zones.capped (cost i atlas x) 7)
    (r : Hy (Fin 4 → ℝ)) (read : Reads x r) :
    Ev (r ∈ (ask i p t s).zone) := by
  change Ev (cost i (scorebook i p t s) r ≤ 8)
  refine ((h.score (Set.mem_univ _) read).ev_lt (Reads.ofNat 8) ?_).mono (fun k => k.le)
  refine lt_of_le_of_lt (hx 7.5 (by norm_num)) ?_
  rw [show (7.5:ℝ) = 15/2 by norm_num, map_div₀, map_ofNat, map_ofNat]
  norm_num

/-- Egress requires earnings on the closed zone through eight. -/
theorem covers : Fare.Covers {x | Zones.capped (cost i atlas x) 8} (ask i p t s).zone := by
  intro x r read hx u hu
  exact le_trans ((h.score (Set.mem_univ _) read).le (Reads.ofNat 8) hx)
    ((Reads.ofNat 8).le (Reads.real _) (.of_forall hu.le))

end Image
end

end

/-! ## startup comparison -/

section
open ZoomCalc EE.Spot Raw Lantern Sweep Crew Radial

variable [Zoom] [Request] [Design] [Forecast] [Block]
variable [Pen.Press] [Pen.Chief]

/-- The ordinary exposure solver. -/
structure Ordinary (s : Sweep.Schedule) (i : Bool) (b : Booth) (w : ℝ) : Prop where
  eligible : b.Eligible w
  bed : b.g = s.primary i
  desk : b.office = s.desk i

/-- Eligibility for a startup comparison. -/
structure Entry (s : Sweep.Schedule) (i : Bool) (v : K) (a b : Booth)
    (w : ℝ) : Prop where
  eligible : a.Eligible w
  bid : s.Bid i v (slice a.g v)
  year : a.y = s.y
  lam : a.d.lam = s.lam
  pay : PriceOn (atSlice ((s.face i).pocket 8.5) v) (12*s.y.farPay) (slice a.eff v)
  link : a.Linkage b (s.scope i v) (12*s.y.farPay) a.y.crewWin a.y.crewTax v v

namespace Entry

variable {s : Sweep.Schedule} {i : Bool} {v : K} {a b : Booth} {w r : ℝ}
variable (h : Entry s i v a b w) (o : Ordinary s i b r)
include h o

theorem analysis : s.Analysis i v (slice a.g v) (slice (a.office.load a.g) v) where
  pay := by
    rw [← h.lam]
    change PriceOn _ _ (Radial.ein _ _ + (_ - Radial.ein a.d.lam (slice a.g v)))
    rw [add_sub_cancel]
    exact h.pay
  gain := by
    rw [← o.bed, ← o.desk]
    refine ⟨a.y.crewWin,by eprice [a.y.pos],fun q hp => ?_⟩
    exact h.link.law.cross h.eligible.bedside o.eligible.bedside h.link.patch
      h.eligible.standing o.eligible.standing hp

theorem beginFare [Marshal.Theory] [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [Plate.ShellTheory]
    [Sweep.Theory]
    (g : s.Good) (solo : s.pair = false) (duel : Duel s.a.face s.b.face s.y) :
    Fare.Close (12*s.y.farPay) (s.scope i v) (a.offer v) (b.offer v) :=
  h.link.fare h.eligible o.eligible (by eprice [s.y.pos]) le_rfl
    (o.bed.symm ▸ h.bid.price (h.analysis o) g solo duel)

end Entry

/-! ## Horizontal purchases -/

structure Viewing where
  first : Booth
  second : Booth

namespace Viewing
variable (a : Viewing)

abbrev lamps : Sweep.Schedule.Lamps := ⟨a.first.roll,a.second.roll⟩

structure Valid (s : Sweep.Schedule) (i : Bool) (w r : ℝ) : Prop where
  ordinary : Ordinary s i a.first w
  eligible : a.second.Eligible r
  outer : a.second.g = s.outerBed i
  cold (v) : a.first.Linkage a.second (s.fridge i v)
    s.y.crewCut s.y.crewWin s.y.crewTax v v

namespace Valid
variable {a b : Viewing} {s z : Sweep.Schedule} {i : Bool} {w r t u : ℝ}

theorem single (h : a.Valid s i w r) (v) :
    s.single i a.lamps v = a.first.offer v := by
  unfold Booth.offer
  rw [h.ordinary.bed]
  rfl

variable [Sweep.Theory]

theorem coldSpend (h : a.Valid s i w r) (g : s.Good) (v) (p : ℝ) :
    Spend (s.fridge i v) s.y.crewCut s.y.crewWin s.y.crewTax p
      (a.first.ticket v) (a.second.ticket v) := by
  refine (h.cold v).buy h.ordinary.eligible h.eligible ?_
  rw [h.ordinary.bed,h.outer]
  intro x hx
  rw [Pi.sub_apply,(results g).cold _ _ hx,sub_self]
  exact Price.zero

variable [Marshal.Theory] [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [Plate.ShellTheory]

theorem canUse (h : a.Valid s i w r) (g : s.Good) {d : Hall K} {p : ℝ}
    (spin : 0 < d.s) (m : Shutter.Grey p (Lantern.mask d i)) (v)
    (fits : ∀ x ∈ s.scope i v, strip d i x → x ∈ s.fridge i v) :
    s.CanUse d i a.lamps v := by
  have pos : 0 < s.credit := (fees s.y).pay_pos.trans_le g.budget.solo
  refine Sweep.Schedule.use_pair spin m fits (h.ordinary.eligible.good v) (h.eligible.good v)
      (fun x hx => ?_)
  exact (h.coldSpend g v (12*s.credit)).near (by positivity)
    (le_trans (by gcongr;norm_num) g.budget.covers) le_rfl hx

end Valid
end Viewing

namespace Ordinary
variable [Sweep.Theory] [Marshal.Theory] [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [Plate.ShellTheory]
variable {a b : Booth} {s z : Sweep.Schedule} {i : Bool} {w r : ℝ}

/-- Compare ordinary horizontal purchases; both passing
to a pair and then settling for a new solo. -/
theorem fare (ha : Ordinary s i a w) (hb : Ordinary z i b r)
    (hs : s.Good) (hz : z.Good) {v} (meet : s.Meets z v)
    {win tax : ℝ} (pass : a.Linkage b (z.scope i v) (20*z.y.farPay) win tax v v) :
    Fare.Close (12*z.y.farPay) (z.scope i v) (a.offer v) (b.offer v) := by
  have pos := (fees z.y).pay_pos
  refine pass.fare ha.eligible hb.eligible (by positivity) (by gcongr;norm_num) ?_
  rw [ha.bed,hb.bed]
  exact (agrees hs hz meet).scope_price i

end Ordinary

def Booth.standby (b : Booth) : Sweep.Schedule.Lamps := ⟨b.roll,b.roll⟩

theorem Ordinary.standby {b : Booth} {z : Sweep.Schedule} {i r}
    (h : Ordinary z i b r) (v) :
    z.single i b.standby v = b.offer v := by
  unfold Booth.offer
  rw [h.bed]
  rfl

namespace Viewing.Valid
variable [Sweep.Theory] [Marshal.Theory] [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [Plate.ShellTheory]
variable {d : Hall K} {a : Viewing} {b : Booth} {s z : Sweep.Schedule} {i : Bool}
variable {w r t win tax : ℝ} {v : K}
variable (ha : a.Valid s i w r) (hb : Ordinary z i b t)
variable (hs : s.Good) (hz : z.Good) (paid : s.CanUse d i a.lamps v)
include ha hb hs hz paid

theorem carry (meet : z.Meets s v)
    (pass : b.Linkage a.first (s.scope i v) (20*s.y.farPay) win tax v v) :
    Fare.Close (12*s.y.farPay) (s.scope i v) (s.use d i a.lamps v) (b.offer v) := by
  rw [← hb.standby]
  apply Sweep.Schedule.Aligned.carry _ paid hs
  rw [Sweep.Schedule.Aligned, hb.standby,ha.single]
  exact hb.fare ha.ordinary hz hs meet pass

theorem advance (meet : s.Meets z v)
    (pass : a.first.Linkage b (z.scope i v) (20*z.y.farPay) win tax v v) :
    Fare.Close (12*z.y.farPay) (z.scope i v) (s.use d i a.lamps v) (b.offer v) := by
  rw [← hb.standby]
  apply Sweep.Schedule.Aligned.advance _ paid hs meet
  rw [Sweep.Schedule.Aligned,hb.standby,ha.single]
  exact ha.ordinary.fare hb hs hz meet pass

end Viewing.Valid

/-! ## Solver image -/

open Ultra Ext.Stage Radial.Stage Silo

variable [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Brief] [Relay.Loom] [Sweep.Broadside]
variable [Sweep.Theory]

theorem Ordinary.image {s : Sweep.Schedule} {a : Booth} {i w} (h : Ordinary s i a w)
    (hs : s.Good) (p : Hy Input) (t b : Hy Bus) (v)
    (prints : s.Prints v (Sweep.Broadside.score p t b))
    (atlas : Relay.Atlas K) (map : atlas.Link (scorebook i p t b))
    (docket : a.d.Link a.i v (Brief.reel p t b (primary i))) :
    Image a i p t b atlas v where
  docket := docket
  bed := by
    rw [h.bed]
    cases i
    · exact (Sweep.render hs prints).lower
    · exact (Sweep.render hs prints).upper
  atlas := map

end

/-! ## Moving between spectators -/

open ZoomCalc Sweep Silo
open EE.Spot Raw Lantern Radial Crew

variable [Zoom] [Request] [Design] [Forecast]
variable [Pen.Press] [Pen.Chief] [Marshal.Theory] [Warden.LowTheory]
variable [Foyer.FrameTheory] [Plate.ShellTheory]

theorem overnight {a : Booth} {w : ℝ} {g : Fare.Cloth K} {pl : Plate K} {y : Slip}
    {U} {G : Set Turn}
    (zero : Fare.Clear y U g pl (a.offer 0))
    (e : a.Eligible w) (r : a.Rotary G) (v) (s : shift v 0 ∈ G) :
    Fare.Clear y U g pl (a.offer v) where
  bed x hx := by
    have t : a.g (v,x) = a.g (0,x) := by simpa [Wash.shift_eq] using shift_bed s r.invariant 0 x
    change Price _ (_ - a.g (v,x))
    rw [t]
    exact zero.bed x hx
  graph z hz hx hr := by
    have t : a.light v z = a.light 0 z := by
      simpa [Plate.shift] using e.clear.hours (e.hours r s) 0 (Plate.ne_zero_of_mem_band hz)
    change Price _ (_ - a.light v z)
    rw [t]
    exact zero.graph z hz hx hr
  vacant := zero.vacant

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace
