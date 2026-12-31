module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraSight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.AxisWindow

/-!
# Geometry of a show

Basic facts, Arc probes, and the windows on which we'll work.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc T.Glide
variable [Request] [Design] [Forecast] [Zoom]

namespace Place
namespace Book
variable (b : Book)

/-- Slightly wider depth domain. -/
def orifice := {p : KV 4 | High b.d (p 2)}

abbrev baseboard := 1e-20 * b.dial.Ldiam
abbrev stepup := 1e-19 * b.dial.Ldiam

structure Aperture : Prop where
  wide : b.orifice ⊆ b.ann.pocketBand
  shutter {p} : b.Shutter p → p ∈ b.orifice
  ap {t y z} : b.dial.Ap b.ann t y → Price (0.8*b.d) (z-y) → b.dial.Ap b.ann t z
  level {p} : p ∈ b.orifice → b.ann.level (b.ann.pocketChart p) = p 2
  lit {p} : p ∈ b.orifice → (b.Lit (b.ann.pocketChart p) ↔ b.Shutter p)
  lit_iff (X) :
    b.Lit X ↔ b.dial.Admit b.ann 600 X ∧ Price (2*b.d) (b.ann.level X) ∧
      Fuzzy b.baseboard (b.ann.level X)
  depth {p} : b.Shutter p →
    Fuzzy b.baseboard (p 2) ∧ 0 < p 2 ∧ Low (2*b.d) (p 2)
  fuzzy {p q : KV 4} : b.Shutter p → Price (2*b.d) (q 2) → Fuzzy (p 2) (q 2) →
    Price (0.8*b.d) (q 3-p 3) → b.Shutter q
  cart : LiftsOn b.ann.pocketChart b.orifice
  descent {A R B S : Type} [Reps A R] [Reps B S] [Zero B]
    {U : Set A} {f : A → KV 4 → B} :
    (∀ a ∈ U, ∀ X, f a X ≠ 0 → Price (2*b.d) (b.ann.level X)) →
    LiftsOn (fun z : A × KV 4 => f z.1 (b.ann.pocketChart z.2)) (U ×ˢ b.orifice) →
    LiftsOn (Function.uncurry f) (U ×ˢ Set.univ)
  fly {p} : p ∈ b.orifice → ∀ v,
    b.ann.pocketChart (b.fly v p) = Engine.Aurora.flight v (b.ann.pocketChart p)

end Book

namespace Atlas
variable {b : Book} (a : Atlas b)

/-- Cells in physical coordinates. Deck costs are only needed
for identification of the axial phase. -/
structure Seating : Prop where
  ap {c p} : p ∈ a.window c → b.dial.Ap b.ann 600 (p 3)
  here {c p} : p ∈ a.window c → p ∈ b.orifice
  neighbors {c c' p p'} : p ∈ a.window c → p' ∈ a.window c' →
    b.ann.pocketChart p = b.ann.pocketChart p' → a.Neighbors c c'
  deck {c p p'} : p ∈ a.window c → p' ∈ a.window c →
    b.ann.pocketChart p = b.ann.pocketChart p' →
      ∃ z, Turn (b.ann.pocketUnit*z/3) ∧ Turn (b.cashUnit*z) ∧ p' = slide 0 z p
  pull {p} : p ∈ b.orifice → ∀ c,
    a.pull c p ∈ b.orifice ∧ b.ann.pocketChart (a.pull c p) = b.ann.pocketChart p

  pull_window {p p' c} : p ∈ b.orifice → p' ∈ a.window c →
    b.ann.pocketChart p = b.ann.pocketChart p' → a.pull c p ∈ a.window c
  pull_self {p c} : p ∈ a.window c → a.pull c p = p
  lifts_pull : LiftsOn (Function.uncurry a.pull)
    {z | Price (0.1*b.d) ((a.pull z.1 z.2) 3 - a.y z.1)}
  in_pull (r : ℝ) : 0.1*b.d ≤ r → DetectOn Set.univ
    (fun z : a.Cell × KV 4 => High r ((a.pull z.1 z.2) 3 - a.y z.1))
  out_pull (r : ℝ) : 0.1*b.d ≤ r → DetectOn Set.univ
    (fun z : a.Cell × KV 4 => ¬ Price r ((a.pull z.1 z.2) 3 - a.y z.1))
  /-- Pulse dial near a slot limits to the interior of the unit interval. -/
  dial {c job ξ} : High 0 (ξ - a.pulse c job) → Engine.Aurora.dial ξ = ξ
  lifts_dial : LiftsOn Engine.Aurora.dial
    {ξ | Engine.Aurora.dial ξ ∈ Set.Icc 0.1 0.9}
  in_dial (r : ℝ) : 0 ≤ r → DetectOn Set.univ
    (fun z : a.Cell × Job b.page × K => High r
      (Engine.Aurora.dial z.2.2 - a.pulse z.1 z.2.1))
  out_dial (r : ℝ) : 0 < r → DetectOn Set.univ
    (fun z : a.Cell × Job b.page × K => ¬Price r
      (Engine.Aurora.dial z.2.2 - a.pulse z.1 z.2.1))
  translate (c) (t z) : ∃ u v, ∀ q,
    (a.lensAt c).port (slide u v q) = slide t z ((a.lensAt c).port q)
  same_screen {c q q'} : q ∈ Glass.patch → q' ∈ Glass.patch →
    a.screen c q = a.screen c q' →
      ∃ z, Turn (b.cashUnit*z) ∧ q' = a.tram c z q ∧
        ∀ v ∈ Glass.patch, a.screen c v = a.screen c (a.tram c z v)
  lifts_screen :
    LiftsOn (Function.uncurry a.screen) (Set.univ ×ˢ Glass.patch)

end Atlas
end Place

namespace Engine.Aurora.Jar
open Place
variable {b : Book} (j : Jar b)

def pen (c : j.a.Cell) (job : Job b.page) (d : SeatPoint) (q : KV 4) :=
  j.a.unroll c job (j.beat d) (j.booth c d q)

def time (c : j.a.Cell) (job : Job b.page) (d : SeatPoint) (q : KV 4) :=
  j.a.time c job (j.beat d) (j.booth c d q)

/-- Conditions at one point. -/
structure Seated (c : j.a.Cell) (d : SeatPoint) (q : KV 4) : Prop where
  lit : b.Lit d.2.2
  window : j.here c d ∈ j.a.window c
  shutter : b.Shutter (j.here c d)
  here : b.ann.pocketChart (j.here c d) = flight d.1 d.2.2
  deck : ∃ z, Turn (b.cashUnit * z) ∧ j.booth c d q = slide 0 z (j.here c d)
  view : j.booth c d q ∈ j.a.window c
  screen : b.ann.pocketChart (j.booth c d q) = flight d.1 d.2.2
  level : b.ann.level d.2.2 = j.here c d 2
  pen_slide (job) : ∃ t z, j.pen c job d q = slide t z q
  intercept (r) :
    j.a.intercept c r ((j.a.lensAt c).back (j.here c d)) = j.a.intercept c r q
  node (w n) : j.a.OnNode c ((j.a.lensAt c).back (j.here c d)) w n ↔ j.a.OnNode c q w n
  /-- Moving as patron with beat safely away from endpoints.
  The pen offset stays fixed as long as the lamp shift stays small. -/
  patron (job) {q'} : q' ∈ j.a.Stalls c →
    High 0 (j.beat d - j.a.pulse c job) →
    High 0 (j.a.mark c job q' - j.a.mark c job q) →
      j.beat (j.patron c d q') - j.beat d = j.a.mark c job q' - j.a.mark c job q ∧
      j.pen c job (j.patron c d q') q' - q' = j.pen c job d q - q ∧
      j.time c job (j.patron c d q') q' = j.time c job d q

/-- Recognition at a point. -/
structure Seating : Prop where
  yaw (v) {p} : b.Shutter p →
    IntK (j.yaw v (b.ann.pocketChart p) - j.a.lamp.χ (b.fly v p))
  seated ⦃c d q⦄ : j.Point c d q → j.Seated c d q
  center ⦃c⦄ ⦃d : SeatPoint⦄ : b.Lit d.2.2 → j.here c d ∈ j.a.window c →
    ∃ q, j.Point c d q ∧ j.booth c d q = j.here c d
  point ⦃c⦄ ⦃d : SeatPoint⦄ ⦃p⦄ : b.Shutter p → p ∈ j.a.window c →
    b.ann.pocketChart p = flight d.1 d.2.2 →
    ∃ q, j.Point c d q ∧ j.booth c d q = p

  unique ⦃s t : Show j⦄ : s.Sound → t.Sound →
    ∀ ⦃d c c' job job'⦄, s.Active d c job → t.Active d c' job' → c = c' ∧ job = job'

end Engine.Aurora.Jar

namespace Engine.Aurora.Jar

open Place
variable {b : Book} (j : Jar b)

/-- Estimates on a track. -/
structure Tracking (w : Widths) (u : ℝ) (c : j.a.Cell) (d : K → SeatPoint)
    (q : K → KV 4) : Prop where
  arc : Arc fun t => j.booth c (d t) (q t)
  week {t} : t ∈ delta →
    let dp := j.booth c (d t) (q t) - j.booth c (d 0) (q 0)
    High w.time (dp 0) ∧ (¬w.axial → High w.time (dp 1)) ∧
      High (2*b.d + w.x) (dp 2) ∧ High (b.d + w.x) (dp 3)
  pen (job) : Arc fun t => j.pen c job (d t) (q t)
  time (job) : Arc fun t => j.time c job (d t) (q t)
  spatial {t} : t ∈ delta → High w.x (q t 2 - q 0 2) ∧ High w.x (q t 3 - q 0 3)
  vert (job) {t} : t ∈ delta →
    High (b.clock + u)
      (j.a.vert (j.pen c job (d t) (q t)) - j.a.vert (j.pen c job (d 0) (q 0)))
  time_width (job) {t} : t ∈ delta →
    High w.time (j.time c job (d t) (q t) - j.time c job (d 0) (q 0))

  mark (r : Ray b.page) : j.a.works c r.node.job → w.x ≤ u →
    let f := fun t => mark j.a c r (j.beat (d t)) (j.booth c (d t) (q t)) ((d t).1 2)
    Arc f ∧ Set.MapsTo f delta (box (w.spark b) (f 0))
  /-- Active slot stability. -/
  active ⦃s : Show j⦄ : s.Sound → ∀ ⦃job t t'⦄, t ∈ delta → t' ∈ delta →
    s.Active (d t) c job → s.Active (d t') c job
  hit ⦃s : Show j⦄ : s.Sound → ∀ ⦃job⦄, j.a.works c job → ∀ ⦃t t' r⦄, t ∈ delta → t' ∈ delta →
    s.program.Hit c job (j.here c (d t)) r → s.program.Hit c job (j.here c (d t')) r
  node {n t t' z} : z ≤ w.x → t ∈ delta → t' ∈ delta →
    j.a.OnNode c (q t) z n → j.a.OnNode c (q t') z n
  seats {t t'} : t ∈ delta → t' ∈ delta → q t ∈ j.a.Seats c → q t' ∈ j.a.Seats c
  rowSeats (r : Ray b.page) : j.a.works c r.node.job → ∀ {t t'}, t ∈ delta → t' ∈ delta →
    q t ∈ j.a.rowSeats c r → q t' ∈ j.a.rowSeats c r
  open_iff (s : Show j) {t t'} : t ∈ delta → t' ∈ delta →
    (s.Open (d t).2.2 ↔ s.Open (d t').2.2)

structure Weather : Prop where
  tracking ⦃w : Widths⦄ ⦃u c d q⦄ :
    w.Moderate b u → j.Track w u c d q → j.Tracking w u c d q
  /-- A posed slot gives a track as soon as it's at the cell
  at some time and safely in the pulse interval. -/
  pose ⦃s : Show j⦄ ⦃w : Widths⦄ ⦃d c t q₀ job⦄ :
    w.Moderate b s.x → s.ZoomPose (w.scope b) d →
    t ∈ delta → j.Point c (d t) q₀ → High 0 (j.beat (d t) - j.a.pulse c job) →
      ∃ q, j.Track w s.x c d q ∧ q t = q₀
  zoom ⦃s : Show j⦄ ⦃w : Widths⦄ ⦃c d q⦄ :
    j.Track w s.x c d q → s.ZoomPose (w.scope b) d
  /-- Shift a track along one ray. Can use narrower beat width here
  by increasing x as well, but day resolution always suffices. -/
  shift ⦃w : Widths⦄ ⦃u c d q⦄ (r : Ray b.page) :
    w.Moderate b u → u ≤ b.band → j.Track w u c d q →
    High 0 (j.beat (d 0) - j.a.pulse c r.node.job) →
    j.a.works c r.node.job → ∀ (v : K → K), Arc v → Price 0 (v 0) →
    Set.MapsTo v delta (disc w.x (v 0)) →
    let q' := fun t => move j.a c r (q t) (v t)
    (∃ t ∈ delta, q' t ∈ j.a.Stalls c) →
    j.Track w u c (fun t => j.patron c (d t) (q' t)) q'

  small ⦃w : Widths⦄ ⦃u c d job⦄ :
    w.Moderate b u →
    High 0 (j.beat d - j.a.pulse c job) →
    ∀ (q : K → KV 4), Arc q → ∀ ⦃t⦄, t ∈ delta →
    j.Point c d (q t) →
    Set.MapsTo q delta (disc (max w.x (b.clock + u)) (q t)) →
    j.Track w u c (fun r => j.patron c d (q r)) q

end Engine.Aurora.Jar

namespace Place.Atlas

variable {b : Book} (a : Atlas b)

/-- Useful for small perturbations of a cell. -/
structure Layout : Prop where
  /-- Beat slip from pen perturbations. -/
  mark ⦃c job q q' u⦄ : q ∈ Glass.patch → q' ∈ Glass.patch →
    0 ≤ u → u ≤ 0.2*b.d → High (b.clock + u) (q' - q) →
    High u (a.mark c job q' - a.mark c job q)
  /-- Extent and wide areas. -/
  neighbors ⦃c q q'⦄ : q ∈ a.Stalls c → High 0 (q' - q) →
    q' ∈ a.Stalls c ∧
    High (2*b.d) ((a.lensAt c).port q' 2 - (a.lensAt c).port q 2) ∧
    Price (0.8*b.d) ((a.lensAt c).port q' - (a.lensAt c).port q)
  seats ⦃c q q'⦄ : q ∈ a.Seats c → High 0 (q'-q) → q' ∈ a.Seats c
  wide ⦃c⦄ (r : Ray b.page) : a.works c r.node.job →
    ∀ ⦃q q'⦄, q ∈ a.rowSeats c r → High 0 (q'-q) → q' ∈ a.rowSeats c r

  born ⦃c⦄ (r : Ray b.page) : a.works c r.node.job → ∀ ⦃q⦄,
    q ∈ a.Stalls c → High 0 (a.intercept c r q) →
      q ∈ a.rowSeats c r ∧
      Fuzzy ((a.lensAt c).port q 2) (a.depth (a.birth c r.node))
  /-- Incidence in pen coordinates. -/
  node ⦃c⦄ (n : Node b.page) : a.works c n.job → ∀ ⦃q w⦄, 0 < w →
    a.OnNode c q w n →
    (∀ r ∈ n.wing, Price w (a.intercept c r q)) ∧
    (∀ r : Ray b.page, r.node.job = n.job → High 0 (a.intercept c r q) → r ∈ n.wing)
  wing ⦃c⦄ (n : Node b.page) : a.works c n.job → ∀ ⦃r s q w⦄,
    r ∈ n.wing → s ∈ n.wing → r ≠ s →
    Price w (a.intercept c r q) → Price w (a.intercept c s q) → a.OnNode c q w n
  born_node ⦃c⦄ (n : Node b.page) : a.works c n.job → ∀ ⦃q w⦄, 0 < w → w ≤ 0.2*b.d →
    a.OnNode c q w n →
      q ∈ a.Seats c ∧
      Price w (a.day ((a.lensAt c).port q) - a.birth c n) ∧
      Fuzzy (a.depth (a.birth c n)) ((a.lensAt c).port q 2) ∧
      Fuzzy ((a.lensAt c).port q 2) (a.depth (a.birth c n))

  later ⦃c⦄ (n : Node b.page) : a.works c n.job →
    (n.date.val : K) - 0.33 ≤ a.birth c n
  earlier ⦃c⦄ (n : Node b.page) : a.works c n.job →
    n.date.val ≠ Rung.steps b.page → a.birth c n ≤ (n.date.val : K) + 0.73
  cut ⦃c⦄ (n : Node b.page) : a.works c n.job →
    n.kind = .cut → |a.birth c n| ≤ 0.20
  /-- Calendar depth of any born ray here exceeds threshold~.1δ². -/
  tall ⦃c⦄ (n : Node b.page) : a.works c n.job →
    Low (2*b.d) (a.depth (a.birth c n))

end Place.Atlas

namespace Place.Book
variable (b : Book)

/-- A cover tacked down at the floor. -/
structure Taper (t : K → K) : Prop where
  lift : Lifts t
  hol (x) : Hol t (disc (2*b.d) x)
  price (x) : Price 0 (t x)
  floor {x} : t x ≠ 0 → Fuzzy b.baseboard x
  one {x} : Fuzzy b.stepup x → t x = 1

end Place.Book

namespace Place.Atlas
variable {b : Book} (a : Atlas b)

/-- A pair of nested masks certified for lifting.

`descent`: to produce a joint lift at cartesian points, suffice lifts of
the formulas in cell coordinates; the formula can be set to zero away
from any cells at hand.
-/
structure Mask (f g : a.Cell → KV 4 → K) : Prop where
  inner : LiftsOn (Function.uncurry f) (Set.univ ×ˢ Glass.patch)
  outer : LiftsOn (Function.uncurry g) (Set.univ ×ˢ Glass.patch)
  one {c q} : q ∈ a.Seats c → f c q = 1
  nest {c q} : q ∈ Glass.patch → f c q ≠ 0 → g c q = 1
  slide (c q) : q ∈ Glass.patch → ∀ t z,
    f c (T.Glide.slide t z q) = f c q ∧ g c (T.Glide.slide t z q) = g c q
  hol {c q} : q ∈ Glass.patch → Hol (f c) (disc 0 q) ∧ Hol (g c) (disc 0 q)
  descent {A R B S : Type} [Reps A R] [Reps B S] [Zero B]
    {U : Set A} {useCell : A → a.Cell → Prop} {F : A → KV 4 → B} :
    LiftsOn (Function.uncurry useCell) (U ×ˢ Set.univ) →
    (∀ i ∈ U, ∀ X, F i X ≠ 0 → ∃ c, useCell i c ∧
        ∃ q ∈ Glass.patch, a.screen c q = X ∧ g c q ≠ 0) →
    LiftsOn (fun z : A × a.Cell × KV 4 => F z.1 (a.screen z.2.1 z.2.2))
      {z | z.1 ∈ U ∧ useCell z.1 z.2.1 ∧ z.2.2 ∈ Glass.patch} →
    LiftsOn (Function.uncurry F) (U ×ˢ Set.univ)

end Place.Atlas

namespace Engine.Aurora
open Place

/-! ## Rails

A rail in each row. For the starter packets (cut and star), use a
spreading hinge; otherwise use the left endpoint as hinge.

The `Schedule` supplies *also* alternative descriptions of the rail
operators, as sums of two path integrals, each sampling along known
steps. The steps can be chosen particularly simple on the starter
packets, not even depending on initial point.
-/

variable {b : Book}

structure Hinge where
  left : K
  right : K
  switch : K → K

def Hinge.slope (h : Hinge) (s : K) := difZ h.switch s 1

structure Schedule (a : Atlas b) where
  hinge : a.Cell → Node b.page → Hinge
  sample : Bool → a.Cell → Node b.page → K → K → K
  weightC : Bool → a.Cell → Node b.page → K → K → K
  weightT : Bool → a.Cell → Node b.page → K → K → K

namespace Schedule

variable {a : Atlas b} (i : Schedule a)

def rail (c : a.Cell) (r : Ray b.page) (q : KV 4) : Axis.Rail where
  now := q 3
  curve := fun s => move a c r q (s - q 3)
  left := (i.hinge c r.node).left
  right := (i.hinge c r.node).right
  switch := (i.hinge c r.node).switch
  domain := {s | move a c r q (s - q 3) ∈ a.rowSeats c r}

abbrev interval (c : a.Cell) (n : Node b.page) :=
  Set.Icc (i.hinge c n).left (i.hinge c n).right

/-- Properties depending just on one hinge. -/
structure Licensed (c : a.Cell) (n : Node b.page) : Prop where
  ends : (i.hinge c n).left ≤ (i.hinge c n).right
  locus {s} : s ∈ i.interval c n → s - a.s c n ≺ₖ 1
  hol (x) : Hol (i.hinge c n).switch (disc 0 x) ∧ Hol (i.hinge c n).slope (disc 0 x)
  price (x) : Price 0 ((i.hinge c n).switch x) ∧ Price 0 ((i.hinge c n).slope x)
  spot : ¬ (n.kind = .cut ∨ n.kind = .star) →
    (i.hinge c n).left = a.s c n ∧ (i.hinge c n).right = a.s c n ∧
    (i.hinge c n).switch = fun _ => 0
  spread : (n.kind = .cut ∨ n.kind = .star) →
    (i.hinge c n).left < (i.hinge c n).right ∧
    (∀ x ≤ (i.hinge c n).left, (i.hinge c n).switch x = 0) ∧
    (∀ x ≥ (i.hinge c n).right, (i.hinge c n).switch x = 1)
  sample_price (b s t) : Price 0 s → Price 0 (i.sample b c n s t)
  sample_width (b t s) : Price 0 s →
    Hol (fun x => i.sample b c n x t) (disc 0 s) ∧
    (∀ (v : ℝ), 0 ≤ v → ∀ s' ∈ disc v s, i.sample b c n s' t ∈ disc v (i.sample b c n s t))
  weight (b t s) : Price 0 s →
    Hol (fun x => i.weightC b c n x t) (disc 0 s) ∧
    Hol (fun x => i.weightT b c n x t) (disc 0 s)
  fixed : (n.kind = .cut ∨ n.kind = .star) →
    ∀ b t s, i.sample b c n s t - s = i.sample b c n 0 t

def span (c : a.Cell) (n : Node b.page) (s : K) : Set K :=
  Set.uIcc s (i.hinge c n).left ∪ Set.uIcc s (i.hinge c n).right

/-- Claims at every point in the row. -/
structure Ready (c : a.Cell) (r : Ray b.page) (q : KV 4) : Prop where
  good (v : ℝ) : 0 ≤ v → (i.rail c r q).Good v (a.rowSeats c r) q
  spans ⦃s⦄ : s ∈ i.span c r.node (q 3) → (i.rail c r q).curve s ∈ a.rowSeats c r
  extent ⦃s⦄ : s ∈ i.span c r.node (q 3) →
    let p := (a.lensAt c).port q
    let p' := (a.lensAt c).port ((i.rail c r q).curve s)
    Price (0.8*b.d) (p'-p) ∧ Fuzzy (p 2) (p' 2)

  birth ⦃s⦄ : s ∈ i.interval c r.node →
    let p := (a.lensAt c).port ((i.rail c r q).curve s)
    Fuzzy (p 2) (a.depth (a.birth c r.node)) ∧ Fuzzy (a.depth (a.birth c r.node)) (p 2)
  sample (b t) :
    (i.weightC b c r.node (q 3) t ≠ 0 ∨ i.weightT b c r.node (q 3) t ≠ 0) →
      i.sample b c r.node (q 3) t ∈ i.span c r.node (q 3)
  average (f : K → SW.Lane KC) : LiftsOn f {s | Price 0 s} →
    (i.rail c r q).average f =
      ∑ b : Bool, ∫ᶻ t in 0..1, i.weightC b c r.node (q 3) t • f (i.sample b c r.node (q 3) t)
  take (f : K → SW.Lane KC) : LiftsOn f {s | Price 0 s} →
    (i.rail c r q).take f (q 3) =
      ∑ b : Bool, ∫ᶻ t in 0..1, i.weightT b c r.node (q 3) t • f (i.sample b c r.node (q 3) t)

structure Valid : Prop where
  licensed ⦃c⦄ (n) : a.works c n.job → i.Licensed c n
  ready ⦃c⦄ (r) : a.works c r.node.job → ∀ ⦃q⦄, q ∈ a.rowSeats c r → i.Ready c r q

  left : Lifts (fun z : a.Cell × Node b.page => (i.hinge z.1 z.2).left)
  right : Lifts (fun z : a.Cell × Node b.page => (i.hinge z.1 z.2).right)
  switch : Lifts (fun z : a.Cell × Node b.page × K => (i.hinge z.1 z.2.1).switch z.2.2)
  slope : Lifts (fun z : a.Cell × Node b.page × K => (i.hinge z.1 z.2.1).slope z.2.2)
  sample (p) : Lifts
    (fun z : a.Cell × Node b.page × K × K => i.sample p z.1 z.2.1 z.2.2.1 z.2.2.2)
  weightC (p) : Lifts
    (fun z : a.Cell × Node b.page × K × K => i.weightC p z.1 z.2.1 z.2.2.1 z.2.2.2)
  weightT (p) : Lifts
    (fun z : a.Cell × Node b.page × K × K => i.weightT p z.1 z.2.1 z.2.2.1 z.2.2.2)

end Schedule

namespace Jar
variable (j : Jar b)

structure Geometry : Prop where
  aperture : b.Aperture
  atlas : j.a.Seating
  seating : j.Seating
  weather : j.Weather
  layout : j.a.Layout
  move ⦃c⦄ (r : Ray b.page) : j.a.works c r.node.job → ∀ ⦃q⦄, q ∈ Glass.patch →
    ∀ ⦃z⦄, Price 0 z →
    let q' := move j.a c r q z
    q' ∈ Glass.patch ∧ High b.band (j.a.mark c r.node.job q' - j.a.mark c r.node.job q)
  taper : ∃ f, b.Taper f
  mask : ∃ f g, j.a.Mask f g
  schedule : ∃ i : Schedule j.a, i.Valid

end Jar
end Engine.Aurora

end

namespace Engine
open ZoomCalc Place

class ShowtimeTheory [Request] [Design] [Forecast] [FrameTheory] : Prop where
  geometry [Zoom] {b : Book} {j : Aurora.Jar b} {s : Sprite b j.g} {o tests} :
    j.a.Record s o tests → j.Geometry

end Engine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
