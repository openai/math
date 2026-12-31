module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Ambient

/-!
# Through-ribbon charting

Common engine for EOpt. See `Ambient` for task types, outer coordinates and units.

## How to use it

`OfficeAPI` grants `Openings`. For each task there is an office
(ledger and graph algorithm), and availability of cleared sites
at which one can run this protocol:

* Given a supplied site with venue V (set of outer-coordinate points),
  submit a shape as in `Request`: a straight chart for the host
  metric, with image in V, service domain containing integration
  columns for the target, and estimates (`Builds` etc.).
* If the site is active (potential ribbon), through-ribbon axis
  curves are supplied: phase trajectories to negligible errors.
  The shape then also has to match them through the shutter, and
  have estimates into a hem around service domain (`Hemmed`).
* `Venue.honors`: graph adjustment succeeds, giving a chart
  for the actual metric with **exact** optical equation. Hence
  a deck on target, with all the analytic and frame data in
  `Result`. ("Actual" here means the propagation reference, not
  a final exact solution. For dummy use, replace by host metric.)

E.g., use output and `FrameAPI` to get `Table` in quick tasks.
Or get a loft if you supply `Runs` in a (non-dummy) sweep.

Behind this is a lower-level protocol: the valid office returns
`Result` on `Prepared` data (including tests to read a tape).
Thus the same office can be used at many sites. Fixing office, the
construction from site and shape to deck is **internal** (useful
e.g. where we need a whole internal factory of charts); estimates
as usual may be external. High-order currency: see `Ink` (sharp
and coarse initial losses `light` and `heavy`).

Venue, shape, site, etc. in this description have hypotheses
depending on the setting; see the precise contracts below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K H shutter)
open scoped Accelerate
open Set Axial Rough ER Kit

/-- A site where through-ribbon charting may be undertaken. Uses:

* dummy (`dummy`, not `active`): replace actual by host;
* active (not dummy): assigned a ribbon (`lens`);
* inactive real (neither): actual task, at a site without a ribbon.

Geometry specified on suitable venues and times by the contracts. -/
structure Site where
  /-- Anchor time for outer coordinates. -/
  a : ℝ
  /-- Dummy: no attempt to handle a ribbon. Use host metric only. -/
  dummy : Bool
  /-- Does the site feature a ribbon? -/
  active : Bool
  lens : Lens
  /-- Label normalization: nominally, u = ν U along the sheet. -/
  ν : ℝ
  /-- Axis path at a given label u, in outer coordinates. -/
  ray : ℝ → ℝ → Ray.Phase 3
  /-- Reference angular coordinate for tail sites. -/
  y : X 2
  /-- Waist. -/
  ℓ : ℝ
  /-- Shutter half-width to use (can be chosen based on the proposed chart). -/
  width : Shape → ℝ
  deriving Inhabited

variable [Epoch]

def Site.Ω [Cur] (v : Site) := v.ν / (Ep.diffB * v.ℓ ^ 2)

def Site.set [Cur] (R : Region) (v : Site) (p : Warp.Panel) (f : Warp.Move) :
    Set (X 4) :=
  if v.dummy then ∅ else Lift.strong R p v.lens f

/-- Ledger and associated optical graph algorithm. -/
structure Office (R : Region) (j : Task) extends Bill where
  solve : Warp.Panel → Warp.Move

namespace Office

variable {R : Region} {j : Task} (o : Office R j)

abbrev B := o.toBill.book

variable [Cur] (v : Site) (s : Shape)

def panel : Warp.Panel := Front.panel R j v.a o.B s v.dummy v.ℓ v.Ω (v.width s)

def move := o.solve (o.panel v s)

def strong := v.set R (o.panel v s) (o.move v s)

/-- Adjusted pack, before supplying frames. -/
def pack := (o.move v s).pack (o.panel v s) (o.strong v s) (Lift.rate o.B)

/-- Result of charting (framed). -/
def deck := Frame.deck (o.pack v s)

end Office

/-! ## Assembly at a site -/

variable {R : Region} {j : Task}

/-- Working domain and integration lengths. -/
structure Extended (p : ℋ Warp.Panel) : Prop where
  nonempty : Ev (p.dom.Nonempty)
  open_target : Ev (IsOpen p.target)
  convex : Ev (Convex ℝ p.target)
  start : Ev (∀ x ∈ p.target, p.start < x 1)
  fits : Ev (∀ x ∈ p.target, Warp.service p x ⊆ p.dom)
  duration (x : ℋ (X 4)) : Ev (x ∈ p.target) → K.Bd 0 (x 1 - p.start)

structure Quality (v : ℋ Site) : Prop where
  label : K.Mag 0 v.ν ∧ Ev (0 < v.ν)
  scale : Ev (v.ℓ = Ep.waist 0.8 ∨ v.ℓ = Ep.waist 0.98)

/-- Placement certificate. See `Lift` for ribbon parts. -/
structure Prepared (o : Office R j) (v : ℋ Site) (s : ℋ Shape) : Prop
    extends Fits R j v.a s o.B, Extended (o.panel v s), Quality v where
  width : K.Mag (- Ep.a * Ep.dr) (v.width s) ∧ Ev (0 < v.width s)
  off : let p : ℋ Warp.Panel := o.panel v s
        Ev (∀ x ∈ p.dom, p.w < |x 0| → p.act.g (p.host.y x) = p.host.g (p.host.y x))
  ribbon : Ev (v.dummy = false) → Lift.Found o.B R (o.panel v s) v.lens

  sees : R = .interior → j.quick → Ev (v.dummy = false) →
    let p : ℋ Warp.Panel := o.panel v s
    ∀ x y : ℋ (X 4), Ev (x ∈ p.dom) → K.Negl (y - p.host.y x) →
      Profile.sees y ∧ Ev (p.w < |x 0| → y ∉ Region.interior.seen)

/-- A segment to run along (in sweeps). Read `μ` as:
center label, clock offset, center transverse coordinates. -/
structure Segment where
  l : Ruling
  clock : X 4 → ℝ
  lo : ℝ
  hi : ℝ
  μ : X 4
  deriving Inhabited

def Segment.center (h : Segment) (t : ℝ) : X 4 :=
  Function.update h.μ 1 (h.clock (h.l.pt t) - h.μ 1)

/-- Tests that a host chart runs along a segment, with room for
a loft. -/
structure Runs (p : ℋ Warp.Panel) (h : ℋ Segment) : Prop where
  time : Cv ((h.clock (h.l.pt h.hi) - h.clock (h.l.pt h.lo)) / Real.log H.val) 0
  clock : Ev (ContinuousOn (h.clock ∘ h.l.pt) (Icc h.lo h.hi) ∧
    MonotoneOn (h.clock ∘ h.l.pt) (Icc h.lo h.hi) ∧
    ∀ x ∈ p.dom, h.clock (p.host.y x) = x 1 + h.μ 1)
  room : ∃ r : ℋ ℝ, K.Lo 0 r ∧ Ev (0 < r ∧
    ∀ t ∈ Icc h.lo h.hi, Metric.closedBall (h.center t) r ⊆ p.target)
  track (t : ℋ ℝ) : Ev (t ∈ Icc h.lo h.hi) →
    K.g.Dom (p.host.y (h.center t) - h.l.pt t) shutter
  depth (x : ℋ (X 4)) : Ev (x ∈ p.target) → K.Mag 0 (p.d x)

def Task.k (j : Task) : ℕ∞ := if j.quick then ⊤ else 25

/-- Output of the charting procedure. See `Warp`:
in particular the actual chart uses the host embedding
composed with the label shift; `Frame.Input` is available. -/
structure Result (o : Office R j) (v : ℋ Site) (s : ℋ Shape) : Prop
    extends Warp.Success K (o.panel v s) j.k (Lift.rate o.B)
      (o.move v s) (o.strong v s) where
  /-- The short-case inputs for `Table`. -/
  short : j.quick → Frame.Short K (o.pack v s) (Lift.loss R) j.cost
  fast : Fast (o.deck v s)
  transfer : R = .interior → j.quick → Ev (v.dummy = false) →
    Transfers (o.deck v s)
  coarse : j.quick = false →
    ∀ k : List (Fin 4),
      Ev (∀ x ∈ s.target, CoarseAt (o.deck v s).act x k (j.cost ^ (k.length + 1)))
  close (x : ℋ (X 4)) : Ev (x ∈ s.target) →
    K.g.Dom ((o.deck v s).act.y x - (o.deck v s).host.y x) shutter
  /-- Make a Loft over the requested segment, in one sweep. -/
  loft : (j = .sweep ∨ j = .narrow) → Ev (v.dummy = false) →
    ∀ h : ℋ Segment, Runs (o.panel v s) h →
      ∀ ps N, Sweep.Single R h.l h.clock h.lo h.hi ps N

/-- Assembly guarantee. Given prepared data the office yields
the chart result. Also has the ambient estimates for its ledger. -/
structure Valid (o : Office R j) : Prop extends Paid R j o.B where
  ambient : Ambient R j o.B
  run (v : ℋ Site) (s : ℋ Shape) : Prepared o v s → Result o v s

/-! ## Passing the sheet -/

section
variable [Cur] (j : Task) (v : Site) (s : Shape)

/-- "Physical" transverse coordinate (in tails: original angular units). -/
def side (x : X 4) := j.χ v.a s * (X.tail (X.tail x) - s.mid)

/-- A hem around service domain, including room in
physical transverse directions.
This need not be in the straight chart domain itself. -/
def hem (R : Region) (j : Task) (v : Site) (s : Shape) : Set (X 4) :=
  {x | ∃ z ∈ s.dom,
    dist (x 0) (z 0) ≤ (Real.sqrt (light R))⁻¹ ∧
    dist (x 1) (z 1) ≤ (Real.sqrt (light R))⁻¹ ∧
    dist (side j v s x) (side j v s z) ≤ (Real.sqrt (light R))⁻¹}

def error (x : X 4) : X 2 := X.tail (X.tail (s.q x)) - side j v s x

end

section
variable (j : Task) (v : ℋ Site) (s : ℋ Shape)

/-- At x in the hem: estimates on the map giving the straight chart
(but not requiring a chart in the whole hem). See the `χ` gains on
first and second screen derivatives. In tails the final two coordinates
are angular: after subtracting `side`, even a depth gain in the
`Stroke` estimates. -/
structure Sewn (B : Ledger) (x : ℋ (X 4)) : Prop where
  jac : K.g.Dom (jac s.q x) 1
  first (i) : K.g.Dom (pd (screen i) s.q x) (j.χ v.a s i)
  second (i k) :
    K.g.Dom (pd (screen i) (pd (screen k) s.q) x)
      (B.loss .sharp 500 * j.χ v.a s i * j.χ v.a s k)
  path : B.Stroke 37 500 s.q x 1 1
  tail :
    B.Stroke 37 500 (error j v s) x 1 (j.d v.a (s.q x 0) ^ (0.6 : ℝ))

  tail_first (i) :
    K.g.Dom (pd (screen i) (error j v s) x)
      (B.loss .sharp 500 * j.d v.a (s.q x 0) ^ (0.6 : ℝ) * j.χ v.a s i)

end

/-- Ribbon labels covered by the axis data. -/
def range [Cur] (u : ℝ) := |u| ≤ 7.8 * shutter

/-- Ribbon labels for which we ask for matching. -/
def innerRange [Cur] (u : ℝ) := |u| ≤ 7.4 * shutter

/-- Spatial momentum pairing with a spacetime tangent, projected
along the axis motion to equal time. -/
def contact (v : Site) (u t : ℝ) (w : X 4) : ℝ :=
  (v.ray u t).2 ⬝ᵥ (X.tail w - w 0 • (deriv (v.ray u) t).1)

/-- Matching test (only required if site active).

* Given location x in service domain and ribbon label u, compare the image
  of x in outer coordinates to ray u at same cylinder time. If close, must
  be near-axis: x near its transverse center (in physical units), and
  `ν` times its label near u, at comparable accuracy (in powers
  and allowing a waist-cubed residual).
* At transverse center, must in fact match the ray of label `ν` times
  own label; includes contact pairing against screen tangents.
  To negligible error; through hem.
* Both are only needed for ribbon labels in `innerRange`. -/
structure Hemmed (o : Office R j) (v : ℋ Site) (V : ℋ (Set (X 4))) (s : ℋ Shape) : Prop where
  venue : Ev (MapsTo s.q (hem R j v s) V)
  clock : j ≠ .sweep → Ev (∀ x ∈ hem R j v s, s.q x 0 = s.lag + x 1)
  sewn (x : ℋ (X 4)) : Ev (x ∈ hem R j v s) → Sewn j v s o.B x
  middle (x : ℋ (X 4)) : Ev (x ∈ hem R j v s) →
    Ev (X.tail (X.tail x) = s.mid ∧ innerRange (v.ν * x 0)) →
      K.Negl (X.tail (s.q x) - (v.ray (v.ν * x 0) (s.q x 0)).1) ∧
      ∀ i, K.Negl (contact v (v.ν * x 0) (s.q x 0) (pd (screen i) s.q x))

  compare (x : ℋ (X 4)) (u : ℋ ℝ) :
    Ev (x ∈ s.dom) → Ev (innerRange u) →
      K.g.Dom (X.cons (v.ν * x 0 - u) (side j v s x))
        (dist (X.tail (s.q x)) (v.ray u (s.q x 0)).1 + v.ℓ ^ 3)

/-- Through-ribbon protocol. One supplies a straight chart as
in `Ambient`, also passing the matching test. -/
structure Request (o : Office R j) (v : ℋ Site) (V : ℋ (Set (X 4))) (s : ℋ Shape) :
    Prop extends Extended (o.panel v s) where
  shape : Ev (Straight R j v.a s)
  venue : Ev (MapsTo s.q s.dom V)
  builds (x : ℋ (X 4)) : Ev (x ∈ s.dom) → Builds j v.a s o.B x
  active : Ev (v.active = true) → Hemmed o v V s

/-- Conclusions of the protocol: charting succeeds; also
identification (or exclusion) of strong-force regions in genuine quick tasks. -/
structure Honors (o : Office R j) (v : ℋ Site) (s : ℋ Shape) : Prop
    extends Fits R j v.a s o.B, Result o v s where
  empty : j = .short → Ev ((o.deck v s).strong = ∅)
  pins : j = .crossing → Ev (v.dummy = false) →
    Pins R (v.lens.ruling R) (o.deck v s)

/-- Cleared to use the protocol in an outer coordinate venue. -/
structure Venue (o : Office R j) (v : ℋ Site) (V : ℋ (Set (X 4))) : Prop extends Quality v where
  permit (q : ℋ (X 4)) : Ev (q ∈ V) → Permit R j v.a q
  honors (s : ℋ Shape) : Request o v V s → Honors o v s

/-! ## Axis data -/

section
variable (R : Region) (j : Task) (v : ℋ Site)

/-- Axis curves for the front construction, on an allowed set of times.
For an active site these are trajectories of `j.field` to negligible error. The
momentum pairs to −1 against label variation, to negligible error. -/
structure AxisOK (times : ℋ (Set ℝ)) : Prop where
  smooth : Ev (∀ u t : ℝ, range u → t ∈ times →
    CAt ⊤ (Function.uncurry v.ray) (u, t))
  flow (u t : ℋ ℝ) : Ev (v.active = true) → Ev (range u) → Ev (t ∈ times) →
    K.Negl (deriv (v.ray u) t - j.field v.a R (t, v.ray u t))
  contact (u t : ℋ ℝ) : Ev (range u) → Ev (t ∈ times) →
    K.Negl ((v.ray u t).2 ⬝ᵥ (deriv (fun z => v.ray z t) u).1 + 1)
  high (u t : ℋ ℝ) : Ev (range u) → Ev (t ∈ times) →
    K.g.Sym ⊤ (fun z => v.ray z t) u (fun _ => light R) 1

/-- Low estimates on the axis curves: size, first derivatives,
momentum nonvanishing. -/
def MildAxis (G : Gauge) (u t : ℋ ℝ) : Prop :=
  G.Sym 1 (Function.uncurry v.ray) (u, t) 1 1 ∧
  G.Dom (1 : ℋ ℝ) ‖(v.ray u t).2‖

end

/-! ## Regular cylinder sites -/

def Margin (δ : ℋ ℝ) := K.Mag 0 δ ∧ Ev (0 < δ)

namespace Regular

/-- Halo in time around each allowed point. -/
def times [Cur] (R : Region) (l : Ruling) (δ r : ℝ) :=
  {t | ∃ τ ∈ l.times, R.safeAt δ (l.pt τ) ∧ dist t τ ≤ r}

/-- Outer venue: within spatial clearance of the ideal center. -/
def space [Cur] (R : Region) (l : Ruling) (δ r : ℝ) :=
  {q : X 4 | q 0 ∈ times R l δ r ∧ dist (X.tail q) (l.x (q 0)) ≤ r}

/-- A site for regular cylinders. Its axis tracks the ideal ruling
to shutter accuracy in powers (position and direction). Low
estimates ordinary for compact arcs (in X or at bounded time from bend);
otherwise low estimates in K gauge. -/
structure Live (o : Office R j) (i : ℋ Lens) (l : ℋ Ruling) (δ r : ℋ ℝ)
    (v : ℋ Site) : Prop extends Venue o v (space R l δ r), AxisOK R j v (times R l δ r) where
  site : Ev (v.active = true ∧ v.dummy = false ∧ v.lens = i ∧ v.ν = 1)
  during : Ev (times R l δ r ⊆ l.times)
  axis (u t : ℋ ℝ) : Ev (range u) → Ev (t ∈ times R l δ r) →
    MildAxis v K.g u t ∧
    ((R = .interior → ordinary.Dom (t - i.t) 1) → MildAxis v ordinary u t)
  track (u t : ℋ ℝ) : Ev (range u) → Ev (t ∈ times R l δ r) →
    K.g.Dom ((v.ray u t).1 - l.x t) shutter ∧
    K.g.Dom ((Ray.dir (v.ray u t)).2 - l.dir t) shutter

end Regular

/-- Sites for macro crossings and compact pieces of sweeps.
The radius r here is uniform for each clearance margin. -/
def RegularSites (o : Office R j) : Prop :=
  ∃ (blank : ℋ Site) (line : ℋ (Lens → Site)),
    Ev (blank.active = false ∧ blank.dummy = true) ∧
    ∀ δ : ℋ ℝ, Margin δ →
      Venue o blank {q | R.safeAt δ q} ∧
      ∃ r : ℋ ℝ, Margin r ∧ ∀ (i : ℋ Lens) (l : ℋ Ruling),
        Ev i.Ok → Ev (l = i.ruling R) → Regular.Live o i l δ r (line i)

/-! ## Tail sites -/

section
variable (j : Task) (v : ℋ Site)

/-- Additional estimates for tail axes. The comoving longitudinal
coordinate is almost affine in the label at the level of first
derivatives. The angular coordinate is very close to its limit. -/
structure TailAxis (times : ℋ (Set ℝ)) : Prop
    extends AxisOK .interior j v times where
  ratio : ordinary.Dom v.ν j.N ∧ ordinary.Dom j.N v.ν
  dive (u t : ℋ ℝ) : Ev (range u) → Ev (t ∈ times) →
    ordinary.Sym 1 (fun z => v.ray z t) u 1 1 ∧
    Ev ((v.ray u t).2 0 < 0) ∧ ordinary.Dom (1 : ℋ ℝ) ((v.ray u t).2 0)
  intercept (u t : ℋ ℝ) : Ev (range u) → Ev (t ∈ times) →
    ∃ ε : ℋ ℝ, ¬ ordinary.Dom (1 : ℋ ℝ) ε ∧ ordinary.Drift 1
      (fun z => (v.ray z t).1 0 - j.N / v.ν * z) u 1 ε
  angular (u t : ℋ ℝ) : Ev (range u) → Ev (t ∈ times) →
    ordinary.Sym 1 (fun z => X.tail (v.ray z t).1 - v.y) u 1
      (j.d v.a t ^ (0.67 : ℝ)) ∧
    K.g.Sym ⊤ (fun z => X.tail (v.ray z t).1 - v.y) u
      (fun _ => light .interior) (j.d v.a t ^ (0.67 : ℝ))

end

namespace Narrow

def times (s e r : ℝ) := Icc (s - r) (e + r)

def space (s e r : ℝ) (v : Site) :=
  {q : X 4 | q 0 ∈ times s e r ∧ dist (X.tail q) (v.ray 0 (q 0)).1 ≤ r}

/-- A site to sweep the segment in a single deep chart:
macroscopic depth (in K powers) and tracking of the ruling. -/
structure Live (o : Office .interior .narrow)
    (l : ℋ Ruling) (s e r : ℋ ℝ) (v : ℋ Site) :
    Prop extends Venue o v (space s e r v), TailAxis .narrow v (times s e r) where
  site : Ev (v.active = true ∧ v.dummy = false)
  depth (t : ℋ ℝ) : Ev (t ∈ times s e r) → K.Mag 0 (Task.narrow.d v.a t)
  track (t : ℋ ℝ) : Ev (t ∈ Icc s e) →
    K.g.Dom (Task.narrow.place v.a (Ray.event t (v.ray 0 t)) - l.pt t) shutter

end Narrow

/-- Sites on safe arcs through times infinitely before the bend.
Here only interior is used. -/
def NarrowSites (o : Office .interior .narrow) : Prop :=
  ∀ (i : ℋ Lens) (l : ℋ Ruling) (s e δ : ℋ ℝ),
    Ev i.Ok → Ev (l = i.ruling .interior) →
    Ev (s ≤ e) → Ev (Icc s e ⊆ l.times) →
    Bad.Room δ → Ev (Bad.tube l s e δ ⊆ Region.interior.safe) →
    (∀ c : ℝ, Ev (e < i.t - c)) →
      ∃ r v, Margin r ∧ Narrow.Live o l s e r v

namespace Sector

def times [Cur] (ζ : ℝ) (c : Mild.Center) :=
  {t | Mild.threshold ^ 2 ≤ c.d t ∧ c.d t ≤ ζ}

/-- Sector centered in comoving coordinates. -/
def space [Cur] (ζ w : ℝ) (c : Mild.Center) :=
  {q : X 4 | q 0 ∈ times ζ c ∧ |q 1| ≤ 0.55 * Ep.rimWidth ∧
    dist (X.tail (X.tail q)) c.y ≤ 2 * w}

/-- Depth ceiling `ζ` is macroscopic in **powers**, but
must be very deep relative to sector width `w` and inverse rim width. -/
structure Climate (ζ w : ℋ ℝ) : Prop where
  pos : Margin ζ
  width : Margin w
  small : Cv w 0
  deep : Deep w⁻¹ ζ
  rim : Deep Ep.rimWidth ζ

/-- A site for a whole sector. May be inactive (still not dummy).
Also has ambient clearance in a larger sector. -/
structure Live (o : Office .interior j) (ζ w : ℋ ℝ) (c : ℋ Mild.Center)
    (v : ℋ Site) : Prop extends Venue o v (space ζ w c), TailAxis j v (times ζ c) where
  site : Ev (v.dummy = false ∧ v.a = c.time ∧ dist v.y c.y ≤ 3 * w)
  extra (q : ℋ (X 4)) : Ev (q ∈ space ζ (5 * w) c) →
    Permit .interior j v.a q

end Sector

/-- Sites across wide tail sectors. -/
def SectorSites (o : Office .interior j) (ζ w : ℋ ℝ) : Prop :=
  ∃ site : ℋ (Mild.Center → Site),
    ∀ c : ℋ Mild.Center, Ev c.ok → Sector.Live o ζ w c (site c)

/-! ## Site availability -/

/-- Office and clearance guarantee, for all uses. -/
structure Openings : Prop where
  regular (R : Region) (j : Task) : (j = .crossing ∨ j = .sweep) →
    ∃ o : Office R j, Valid o ∧ RegularSites o
  narrow : ∃ o, Valid o ∧ NarrowSites o
  sector : ∃ ζ w, Sector.Climate ζ w ∧
    ∀ j : Task, (j = .short ∨ j = .wide) →
      ∃ o : Office .interior j, Valid o ∧ SectorSites o ζ w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front
