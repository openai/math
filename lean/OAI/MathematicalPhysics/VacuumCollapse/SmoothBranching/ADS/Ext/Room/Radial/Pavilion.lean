module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DeT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore

/-!
# Sweeps: iteration of the short-chamber radial correction

See ADS `rattach`, radial sweep lemma. This file specifies the PDE engine.
Users supply zone geometry, aperture modes, effective operator and
its Lipschitz/locality/divergence properties. It is used on one width
prefix at a time.

* `Scheme`: solver; `Scheme.run`, `output`: deterministic construction over K.
* `Agenda`: certificates of geometry, prices and symmetry.
* `SweepLaw`: what must be shown before using the solver.
* `Printer`: real version of the algorithm.
* `Pavilion`: theorems. Includes the comparison theorem for sweeps
  across an overlap; doesn't require identifying terms in a series.

Density convention `EE.Spot.density`, with factor two. The gauge used
for uniqueness is a DeTurck covector (`DeT.w`); the gauge's background
needn't be constant.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Ultra ZoomCalc EE.Spot
open scoped Matrix

section
variable [Zoom]

/-- Spectator coordinate (e.g., a slow phase) and spacetime point. -/
abbrev Spot := K × Point
/-- Real symmetric rank-two fields are among these. -/
abbrev Sheet := Spot → Mat

def slice {A : Type} (f : Spot → A) (v : K) : Point → A :=
  fun x => f (v,x)

/-- Ordinary spatial radius (matches `Hall.radius`). -/
def radius (x : Point) : K :=
  let y := fun i : Fin 3 => x i.succ
  (y ⬝ᵥ y).sqrt

/-- Radial unit vector. -/
def ray (x : Point) : Point :=
  (radius x)⁻¹ • Fin.cons 0 (fun i : Fin 3 => x i.succ)

def shifted (x : Spot) (t : K) : Spot :=
  (x.1, x.2 + t • ray x.2)

/-- `true`: data from outside; `false`: data from inside. -/
def side (upper : Bool) : K := bif upper then 1 else -1

/-- Einstein density. -/
def ein (Λ : K) (g : Point → Mat) : Point → Mat :=
  density Λ (vol g) g

def gaugeGap (bg f g : Sheet) (v : K) : Point → Point :=
  DeT.w (slice g v) (slice bg v) - DeT.w (slice f v) (slice bg v)

def symmetric (g : Sheet) : Prop := ∀ x, (g x).IsSymm

/-- Uniform price bound. -/
def small (p : ℝ) {A : Type} [Prices A] (f : Spot → A) : Prop :=
  ∀ x, Price p (f x)

abbrev Paths := Set (K → Spot)

def tracked (P : Paths) {A : Type} [Arcs A] (f : Spot → A) : Prop :=
  ∀ a ∈ P, Arc (f ∘ a)

end

/-! ## Algorithm -/

abbrev Loc (A : Type) := Fin 4 → A
abbrev MetricSlice (A : Type) := Loc A → Matrix (Fin 4) (Fin 4) A

/-- Geometry inputs for one correction.
`take` cuts off the impulse; `put` cuts off the primitive. -/
structure Pattern (A X : Type) where
  take : X → A
  put : X → A
  conormal : X → Loc A

/-- Solver inputs at a fixed spectator. -/
structure SceneData (A : Type) where
  upper : Bool
  turns : ℕ
  pattern : ℕ → Pattern A (Loc A)
  background : MetricSlice A
  seed : MetricSlice A
  residual : MetricSlice A → MetricSlice A

section
variable [Zoom]

namespace SceneData

/-- Normal symbol inverse on a residual `e` (to be cancelled) and gauge gap
`gap` (whose radial derivative is to be cancelled too). See `Strip.impulse`. -/
def impulse (c : Point → Point) (g e : MetricSlice K) (gap : Point → Point)
    (x : Point) : Mat :=
  (Strip.sq (g x) (c x))⁻¹ •
    ((-(vol g x)⁻¹) • EE.rev (g x) (g x)⁻¹ (EE.raise (g x) (- e x)) +
     EE.sym (c x) (- difZ gap x (ray x)))

/-- Double primitive in r. Used on the spatial belt 2.6 to 3.4;
the integrand vanishes already at a radial displacement of 1 in either direction. -/
def double (upper : Bool) (f : MetricSlice K) (x : Point) : Mat :=
  integralZ (boxZ 0 1) (fun t => t • f (x + (side upper * t) • ray x))

variable (D : SceneData K)

def force (i : ℕ) (g : MetricSlice K) (x : Point) : Mat :=
  (D.pattern i).take x •
    impulse (D.pattern i).conormal g (D.residual g)
      (DeT.w g D.background - DeT.w D.seed D.background) x

def correction (i : ℕ) (g : MetricSlice K) (x : Point) : Mat :=
  (D.pattern i).put x • double D.upper (D.force i g) x

def run : ℕ → MetricSlice K
  | 0 => D.seed
  | i+1 =>
    let g := run i
    g + D.correction i g

end SceneData

/-- Solver inputs in the zoom. -/
structure Scheme where
  upper : Bool
  turns : ℕ
  pattern : ℕ → Pattern K Spot
  background : Sheet
  seed : Sheet
  residual : K → MetricSlice K → MetricSlice K

namespace Scheme

variable (S : Scheme)

def data (v : K) : SceneData K where
  upper := S.upper
  turns := S.turns
  pattern i := {
    take := slice (S.pattern i).take v
    put := slice (S.pattern i).put v
    conormal := slice (S.pattern i).conormal v }
  background := slice S.background v
  seed := slice S.seed v
  residual := S.residual v

def run (i : ℕ) (x : Spot) : Mat := (S.data x.1).run i x.2

def output : Sheet := S.run S.turns

def error (g : Sheet) (x : Spot) : Mat := S.residual x.1 (slice g x.1) x.2

def load (Λ : K) (g : Sheet) (x : Spot) : Mat :=
  S.error g x - ein Λ (slice g x.1) x.2

def gap (g : Sheet) (v : K) : Point → Point :=
  gaugeGap S.background S.seed g v

end Scheme

/-! ## Symmetries -/

/-- Rigid changes acting isometrically on spacetime coordinates and
preserving radial rays. Includes time shifts. The spectator change need
not be an isometry, or even invertible. -/
structure Turn where
  O : Mat
  orth : Oᵀ * O = 1
  preserve (i : Fin 3) : O i.succ 0 = 0
  time : K → K
  spectator : K → K

def Turn.act (h : Turn) (x : Spot) : Spot :=
  (h.spectator x.1, h.O *ᵥ x.2 + Pi.single 0 (h.time x.1))

def invariant (group : Set Turn) (g : Sheet) : Prop :=
  ∀ h ∈ group, ∀ x, g (h.act x) = h.O * g x * h.Oᵀ

/-! ## Certificates -/

/-- Price parameters shared across the iteration. -/
structure Scale where
  /-- Width of the global holomorphy tests. -/
  width : ℝ
  /-- Positive gain per correction (the chambers' `fee`). -/
  fee : ℝ
  /-- Starting price of the residual, and required price of closeness to seed. -/
  start : ℝ
  /-- Required price of the residual. -/
  goal : ℝ
  Λ : K

def Scale.price (a : Scale) (i : ℕ) : ℝ :=
  min a.goal (a.start + i * a.fee)

/-- Agenda for a moment of the iteration: where is accuracy required,
where no change, which estimates must be maintained? -/
structure Stage where
  zone : Set Spot
  cold : Set Spot
  probes : Paths

/-- The area of active radial correction. -/
structure Sleeve where
  /-- Hot zone, includes support of take. -/
  hot : Set Spot
  /-- Test arcs for the integrand in the hot zone. -/
  paths : Paths
  /-- Short chambers in a slice in which accuracy is proved. -/
  strips : K → Set Strip

structure Agenda where
  scale : Scale
  group : Set Turn
  stage : ℕ → Stage
  sleeves : ℕ → Sleeve

/-! ## Geometry duties -/

def Belt (x : Spot) : Prop := 2.6 ≤ radius x.2 ∧ radius x.2 ≤ 3.4

/-- Geometric test for exact vanishing of the primitive (before applying
the putting mask). -/
def cleared (upper : Bool) (p : Pattern K Spot) (x : Spot) : Prop :=
  ∀ t ∈ Set.Icc (0:K) 1, p.take (shifted x (side upper * t)) = 0

def dormant (upper : Bool) (p : Pattern K Spot) : Set Spot :=
  {x | p.put x = 0 ∨ cleared upper p x}

/-- A family of radial paths to a given test arc, starting in the clear.
`d` is signed radial displacement relative to the endpoint. The motion
lets one follow, e.g., a narrow cutoff within the integrand while varying
the endpoint. -/
structure Travel (upper : Bool) (p : Pattern K Spot) (P : Paths)
    (a : K → Spot) (d vel : K → K → K) : Prop where
  lifts (u) (hu : u ∈ delta) : LiftsOn (d u) (Set.Icc 0 1)
  liftsVel (u) (hu : u ∈ delta) : LiftsOn (vel u) (Set.Icc 0 1)
  velocity (u) (hu : u ∈ delta) (t) (ht : t ∈ Set.Ioo (0:K) 1) :
    HasDifZ (d u) t 1 (vel u t)
  start (u) (hu : u ∈ delta) :
    cleared upper p (shifted (a u) (d u 0))
  stop (u) (hu : u ∈ delta) : d u 1 = 0
  belt (t) (ht : t ∈ Set.Icc (0:K) 1) (u) (hu : u ∈ delta) :
    Belt (shifted (a u) (d u t))
  test (t) (ht : t ∈ Set.Icc (0:K) 1) :
    (fun u => shifted (a u) (d u t)) ∈ P ∨
      ∀ u ∈ delta, p.take (shifted (a u) (d u t)) = 0
  forward (u) (hu : u ∈ delta) (t) (ht : t ∈ Set.Icc (0:K) 1) : -1 ≤ d u t
  arc (t) (ht : t ∈ Set.Icc (0:K) 1) : Arc (fun u => d u t)
  arcVel (t) (ht : t ∈ Set.Icc (0:K) 1) : Arc (fun u => vel u t)
  arcTake (t) (ht : t ∈ Set.Icc (0:K) 1) :
    Arc (fun u => p.take (shifted (a u) (d u t)))

/-- Reachability test; the correction will be regular along such arcs. -/
def reach (upper : Bool) (p : Pattern K Spot) (P : Paths) (a : K → Spot) : Prop :=
  Set.MapsTo a delta (dormant upper p) ∨
  (Set.MapsTo a delta {x | Belt x} ∧ Arc (p.put ∘ a) ∧ ∃ d vel, Travel upper p P a d vel)

/-- Geometry for one of the short chambers. -/
structure StripFits (σ : Scale) (now : Stage) (sl : Sleeve)
    (upper : Bool) (p : Pattern K Spot) (v : K) (s : Strip) : Prop where
  short : s.Short
  fee : s.fee = σ.fee
  hot (x) (hx : x ∈ s.zone) : (v,x) ∈ sl.hot
  puts (x) (hx : x ∈ s.zone) : p.put (v,x) = 1
  n (x) (hx : x ∈ s.zone) : s.n x = ray x
  c (x) (hx : x ∈ s.zone) : s.c x = p.conormal (v,x)
  takes (x) (hx : x ∈ s.zone) : p.take (v,x) = 1 ∨ (v,x) ∈ now.cold
  cold (x) (hx : x ∈ s.inlet) : (v,x) ∈ now.cold
  quiet (x) (hx : x ∈ s.inlet) : NearZ x {y | (v,y) ∈ dormant upper p}
  path {U} (hU : U ∈ s.boxes) {a : K → Point} (ha : Arc a) (hm : Set.MapsTo a delta U) :
    (fun u => (v, a u)) ∈ sl.paths
  reachable {U} (hU : U ∈ s.boxes) {a : K → Point} (ha : Arc a) (hm : Set.MapsTo a delta U) :
    reach upper p sl.paths (fun u => (v, a u))

/-- Geometric requirements at a correction.
Remark on masks: the taking mask needn't preserve arcs on all of `sl.paths`.
For instance if it includes a cutoff near a zone boundary, we can demand
reachability via paths strictly inside, where the cutoff is inactive. -/
structure Layout (σ : Scale) (now next : Stage) (sl : Sleeve)
    (upper : Bool) (p : Pattern K Spot) : Prop where
  hotZone : sl.hot ⊆ now.zone
  belt (x) (hx : x ∈ sl.hot) : Belt x
  stable (x) (hx : x ∈ sl.hot) : disc σ.width x ⊆ sl.hot

  old : sl.paths ⊆ now.probes
  inHot (a) (ha : a ∈ sl.paths) : Set.MapsTo a delta sl.hot
  arc : tracked sl.paths id
  fat (a) (ha : a ∈ sl.paths) :
    ∃ w, ∀ z, High w z → (fun u => a u + z) ∈ sl.paths
  broad {x} (hx : x ∈ sl.hot) {a : K → Spot} (ha : Arc a)
    (hm : Set.MapsTo a delta (disc σ.width x)) : a ∈ sl.paths

  take : UniformZ σ.width p.take
  put : UniformZ σ.width p.put
  takePrice : small 0 p.take
  putPrice : small 0 p.put
  takeSupp (x) (hx : p.take x ≠ 0) : x ∈ sl.hot
  putSupp (x) (hx : p.put x ≠ 0) : Belt x
  conormalLift : LiftsOn p.conormal sl.hot
  conormalArc : tracked sl.paths p.conormal
  conormalPrice (x) (hx : x ∈ sl.hot) : Price 0 (p.conormal x)

  shrinks : next.probes ⊆ now.probes
  moves (a) (ha : a ∈ next.probes) :
    reach upper p sl.paths a ∨ (Arc a ∧ ∃ x, Set.MapsTo a delta (disc σ.width x))
  retreat : next.cold ⊆ now.cold
  dormantNext (v x) (hx : (v,x) ∈ next.cold) : NearZ x {y | (v,y) ∈ dormant upper p}

  fits (v s) (hs : s ∈ sl.strips v) : StripFits σ now sl upper p v s
  cover (v x) (hx : (v,x) ∈ next.zone) :
    (v,x) ∈ next.cold ∨ ∃ s ∈ sl.strips v, x ∈ s.zone

/-! ## Sweep hypotheses -/

structure Scale.Good (σ : Scale) (turns : ℕ) : Prop where
  width : 0 ≤ σ.width
  fee : 0 < σ.fee
  start : 4 * σ.width + 100000 * σ.fee ≤ σ.start
  goal : σ.start ≤ σ.goal
  ends : σ.goal ≤ σ.start + turns * σ.fee
  cosmological : Price 0 σ.Λ

/-- Regularity at a location, in addition to broad and probe regularity. -/
structure TameHot (sl : Sleeve) (g : Sheet) : Prop where
  pay (x) (hx : x ∈ sl.hot) : Price 0 (g x)
  det (x) (hx : x ∈ sl.hot) : Low 0 (g x).det
  pay_d (v s) (hs : s ∈ sl.strips v) : s.Pays (-s.base) (dm (slice g v))
  pay_dd (v s) (hs : s ∈ sl.strips v) : s.Pays (-(2 * s.base)) (ddm (slice g v))

/-- Cheap eligibility at the `i`-th stage. -/
structure Ready (S : Scheme) (a : Agenda) (i : ℕ) (g : Sheet) : Prop where
  symm : symmetric g
  invariant : invariant a.group g
  broad : UniformZ a.scale.width g
  probe : tracked (a.stage i).probes g
  close : small a.scale.start (g - S.seed)
  cold (v x) (hx : (v,x) ∈ (a.stage i).cold) : NearZ x {y | g (v,y) = S.seed (v,y)}

structure Accurate (S : Scheme) (zone : Set Spot) (p : ℝ) (g : Sheet) : Prop where
  residual (x) (hx : x ∈ zone) : Price p (S.error g x)
  gauge (v x) (hx : (v,x) ∈ zone) : Price p (S.gap g v x)
  gauge_d (v x) (hx : (v,x) ∈ zone) : Price p (dv (S.gap g v) x)

structure TurnLaw (h : Turn) (sl : Sleeve) (p : Pattern K Spot)
    (bg : Sheet) : Prop where
  take (x) : p.take (h.act x) = p.take x
  put (x) : p.put (h.act x) = p.put x
  conormal (x) (hx : x ∈ sl.hot) (hy : h.act x ∈ sl.hot) :
    p.conormal (h.act x) = h.O *ᵥ p.conormal x
  background (x) (hx : x ∈ sl.hot) (hy : h.act x ∈ sl.hot) :
    bg (h.act x) = h.O * bg x * h.Oᵀ

structure CorrectionLaw (S : Scheme) (a : Agenda) (i : ℕ) : Prop where
  layout : Layout a.scale (a.stage i) (a.stage (i+1)) (a.sleeves i) S.upper (S.pattern i)
  seedTame : TameHot (a.sleeves i) S.seed
  normal (x) (hx : x ∈ (a.sleeves i).hot) :
    Low 0 (Strip.sq (S.seed x) ((S.pattern i).conormal x))

  bgLift : LiftsOn S.background (a.sleeves i).hot
  bgArc : tracked (a.sleeves i).paths S.background
  bgTame : TameHot (a.sleeves i) S.background
  turns (h) (hh : h ∈ a.group) : TurnLaw h (a.sleeves i) (S.pattern i) S.background

  -- Operator properties
  lift (g) (hg : Ready S a i g) : LiftsOn (S.error g) (a.sleeves i).hot
  probe (g) (hg : Ready S a i g) : tracked (a.sleeves i).paths (S.error g)
  symm (g) (hg : Ready S a i g) (x) (hx : x ∈ (a.sleeves i).hot) : (S.error g x).IsSymm
  equivariance (g) (hg : Ready S a i g) (h) (hh : h ∈ a.group)
    (x) (hx : x ∈ (a.sleeves i).hot) (hy : h.act x ∈ (a.sleeves i).hot) :
    S.error g (h.act x) = h.O * S.error g x * h.Oᵀ
  divergence (g) (hg : Ready S a i g)
    (accurate : Accurate S (a.stage i).zone (a.scale.price i) g)
    (v x) (hx : (v,x) ∈ (a.sleeves i).hot) :
    Price (a.scale.price i) (divDen (slice g v) (slice (S.error g) v) x)
  /-- Improvement for load differences: comparing the metrics at one
  price compares the loads at the next. Needed only on the new zone where
  short-chamber correction is used. -/
  gain (g g') (hg : Ready S a i g) (hg' : Ready S a (i+1) g')
    (h : small (a.scale.price i) (g' - g)) (x)
    (hx : x ∈ (a.stage (i+1)).zone) (hh : x ∈ (a.sleeves i).hot) :
    Price (a.scale.price (i+1)) (S.load a.scale.Λ g' x - S.load a.scale.Λ g x)

/-- Eligibility doesn't include the high residual estimates, so one
can for example infer `cold` from `Ready.cold`, locality of the residual in
the cold zone, and accuracy for the seed there. -/
structure SweepLaw (S : Scheme) (a : Agenda) : Prop where
  scale : a.scale.Good S.turns
  ready : Ready S a 0 S.seed
  starts (x) (hx : x ∈ (a.stage 0).zone) : Price a.scale.start (S.error S.seed x)
  correction (i) (hi : i < S.turns) : CorrectionLaw S a i
  cold (i) (hi : i ≤ S.turns) (g) (hg : Ready S a i g)
    (x) (hx : x ∈ (a.stage i).cold) (hz : x ∈ (a.stage i).zone) :
    Price (a.scale.goal + 100000 * a.scale.fee) (S.error g x)

/-! ## Rendering

To use solver results as part of real predicates, there's also a
real version (`printer`) of the algorithm. Only its correctness on
specimens with the required certificates is asserted.
-/

/-- Conditions to print one slice. No operator agreement at other slices
is needed; in particular the statement works at a specialization of a
spectator. -/
structure ModelsData (S : Scheme) (a : Agenda) (v : K) (D : Hy (SceneData ℝ)) : Prop where
  upper : Ev (D.upper = S.upper)
  turns : Ev (D.turns = S.turns)
  seed : ModelsOn (slice S.seed v) D.seed Set.univ
  take (i) (hi : i < S.turns) :
    ModelsOn (slice (S.pattern i).take v) (D.pattern i).take Set.univ
  put (i) (hi : i < S.turns) :
    ModelsOn (slice (S.pattern i).put v) (D.pattern i).put Set.univ
  background (i) (hi : i < S.turns) :
    ModelsOn (slice S.background v) D.background {x | (v,x) ∈ (a.sleeves i).hot}
  conormal (i) (hi : i < S.turns) :
    ModelsOn (slice (S.pattern i).conormal v) (D.pattern i).conormal
      {x | (v,x) ∈ (a.sleeves i).hot}
  residual (i) (hi : i < S.turns) (g) (hg : Ready S a i g) (r : Hy (MetricSlice ℝ))
    (hm : ModelsOn (slice g v) r Set.univ) :
    ModelsOn (slice (S.error g) v) (D.residual r) {x | (v,x) ∈ (a.sleeves i).hot}

end

abbrev Printer := ℝ → SceneData ℝ → MetricSlice ℝ

def Printer.Correct (draw : Printer) : Prop :=
  ∀ [Zoom] (S : Scheme) (a : Agenda), SweepLaw S a →
    ∀ (v : K) (D : Hy (SceneData ℝ)), ModelsData S a v D →
    ∀ (k : Hy ℝ) (κ : K), Reads κ k → 0 < κ → High a.scale.width κ →
    ModelsOn (slice S.output v) (draw k D) Set.univ

/-- Real solver. First argument: small parameter (positive with price above the chamber width). -/
def printer : Printer := Classical.epsilon Printer.Correct

/-! ## Comparison -/

section
variable [Zoom]

/-- Low-order tame estimates for a field, with common fee and base rate
(as in `Strip.Sound` but without symmetry or normal test). -/
structure MildOn (fee base : ℝ) (U : Set Point) (g : Point → Mat) : Prop where
  nice : ∀ x ∈ U, Cal.niceM g x
  pay : ∀ x ∈ U, Price (-fee) (g x)
  det : ∀ x ∈ U, Low fee (g x).det
  pay_d : ∀ x ∈ U, Price (-base) (dm g x)
  pay_dd : ∀ x ∈ U, Price (-(2 * base)) (ddm g x)

end

/-! ## Results -/

class Pavilion : Prop where
  /-- Result at each step of the solver. -/
  run_success [Zoom] (S : Scheme) (a : Agenda) (h : SweepLaw S a) (i : ℕ)
      (hi : i ≤ S.turns) :
      Ready S a i (S.run i) ∧ Accurate S (a.stage i).zone (a.scale.price i) (S.run i)

  /-- Result on the final zone. -/
  sweep [Zoom] (S : Scheme) (a : Agenda) (h : SweepLaw S a) :
      Ready S a S.turns S.output ∧ Accurate S (a.stage S.turns).zone a.scale.goal S.output

  prints : Printer.Correct printer

  /-- Short-strip uniqueness from inlet agreement and accuracy of
  the density and gauge. Bootstraps within the short chamber; not
  uniqueness for actual analytic or smooth solutions. -/
  strip_compare [Zoom] {s : Strip} (hs : s.Short)
      {bg f g : Point → Mat} (hb : MildOn s.fee s.base s.zone bg)
      (hf : s.Sound f) (hg : s.Sound g)
      (hr : s.Reg (g-f))
      {Λ : K} (hΛ : Price (-s.fee) Λ) {p : ℝ}
      (he : s.Pays p (ein Λ g - ein Λ f))
      (hgauge : s.Pays p (dv (DeT.w g bg - DeT.w f bg)))
      (h0 : s.AtInlet (p + 3*s.len) (g-f))
      (h1 : s.AtInlet (p + 3*s.len) (dm (g-f)))
      (h2 : s.AtInlet (p + 3*s.len) (ddm (g-f))) :
      s.Pays p (g-f)

  /-- Ordinary disc estimate (e.g. to compare inlet data). -/
  disc_compare [Zoom] {bg f g : Point → Mat} {w : ℝ} (hw : 0 ≤ w) {x : Point}
      (hcost : ∀ m : Point → Mat, m = bg ∨ m = f ∨ m = g →
        Hol m (disc w x) ∧ ∀ y ∈ disc w x, Price 0 (m y) ∧ Low 0 (m y).det)
      {p : ℝ} (h : ∀ y ∈ disc w x, Price p ((g-f) y)) :
      Price (p-w) (dm (g-f) x) ∧
      Price (p-2*w) (ddm (g-f) x) ∧
      Price (p-w) ((DeT.w g bg - DeT.w f bg) x) ∧
      Price (p-2*w) (dv (DeT.w g bg - DeT.w f bg) x) ∧
      ∀ Λ, Price 0 Λ → Price (p-2*w) ((ein Λ g - ein Λ f) x)

export Pavilion (run_success sweep prints strip_compare disc_compare)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial
