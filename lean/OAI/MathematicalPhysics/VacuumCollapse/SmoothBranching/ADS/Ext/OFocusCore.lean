module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkSnap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OFocusKnot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Lucid.Scope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Glass.Core

/-!
# Focusing the optical primitive

For a pen in the exterior WKB proof (ADS bchirp, breact), here are
definitions for the optical eliminations on one axis.

At each nonzero clock mode we need to invert the Hamilton field of
the leading symbol. We use a **scalar** Fourier multiplier
as a first approximation; the derivative on stripped amplitudes
costs much less. To pay this cost we reuse the **same oscillator
window** as in the vacuum calculation, although we can choose a
different window at each point and mode. `Flash` is the main
geometric condition on the window and the multiplier. It's designed
to do double duty, working for ordinary momenta and (in one patch)
for a *much* wider cone.

There are two parts to the multiplier.

* A microscopic factor `μ` depending on spacetime, not momentum.
  It needs to respect spacetime grammars.
* A relatively slow factor, for the angular division, depending
  on the whole phase point. Admitted as a background in the tensor
  construction.

See also `Lucid.Scope` for the underlying amplitude tests and
`Avg` for the optical solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
namespace Pen

open ZoomCalc DSL Wing
open Avg (Port)
open Raw (PriceOn)
open OpticK (Phase)

/-- Which note of a pen packet? -/
inductive Which
  | hard
  | mask
  | tile
deriving DecidableEq

variable [Zoom]
variable {s : Staff}

/-- Plan and coefficient, for a microscopic optical primitive. -/
structure Focus (i : Type) where
  plan : Axis.Plan i
  μ : Bool → Clock i → K4 → KC

/-! ### Flash -/

/-- Large angular scale in the aperture argument. -/
def Snap.scale (p : Snap s K) : K := p.mill.q / p.mill.α

/-- Positive offset band in a snapshot. -/
def Snap.flashBand (p : Snap s K) : Set K :=
  {z | ∃ r : Stave.Gear, p.stave.tiled = r.tiled ∧ p.stave.port = r.port ∧
    z ∈ r.band (1 / 10) (9 / 10)}

theorem Snap.flashBand_eq {p : Snap s K} {r : Stave.Gear}
    (ht : p.stave.tiled = r.tiled) (hp : p.stave.port = r.port) :
    p.flashBand = r.band (1 / 10) (9 / 10) := by
  ext z
  refine ⟨?_, fun hz => ⟨r, ht, hp, hz⟩⟩
  rintro ⟨r', ht', hp', h⟩
  unfold Stave.Gear.band at h
  rwa [← ht', ← hp', ht, hp] at h

namespace Focus

/-- Diagonal scaling, in Rosen frame order. -/
def D (β : K) (j : Fin 4) : K := if j = 0 then β ^ 2 else if j = 3 then 1 else β

/-- Momentum budget per velocity component. -/
def S (L : K) (j : Fin 4) : K := if j = 0 then 1 else if j = 3 then L ^ 2 else L

/-- Representative logarithmic derivative. -/
def tone (w : Axis.Window) (y : K4) (j : Fin 4) : KC :=
  KC.I * w.n * w.k y j

/-- Adjust the microscope coefficient by velocity budget and
inverse boost. -/
def toll (L β : K) (u : KC) (j : Fin 4) : KC :=
  2 * u * S L j / D β j

def lane (L β : K) (u : KC) (w : Axis.Window) (y : K4) (j : Fin 4) : KC :=
  toll L β u j * tone w y j

structure TileFlash (k : Key) (p : Snap s K) (x : K4) (u : Bool → KC)
    (w : Axis.Window) (y : K4) : Prop where
  flag : 1 / 3 ≤ p.stave.sail.flag x
  other : u true = 0
  coeff : Price (-k.w 10) (u false)
  rate : w.rate ≤ k.w 10000
  chart : w.chart = id
  direction (j) : 2 * u false * tone w y j = p.stave.sail.freq x j

/-- Flash geometry at a hard or mask clock. Only the Jacobian
at one pivot must be *exactly* the boosted Rosen frame. We also
require it to stay light on a small disc. -/
structure HMFlash (k : Key) (p : Snap s K) (ct : K) (x : K4) (u : Bool → KC)
    (w : Axis.Window) (y : K4) (e : Bool) (z : K) (a : Coord K) (β : K) : Prop where
  place : (p.stave.wing e).Places e ct x z a
  band : z ∈ p.flashBand
  pad : 1 / 3 ≤ (p.stave.wing e).chart.pad x
  other : u (!e) = 0
  ne : β ≠ 0
  rate : w.rate ≤ k.w 145000
  jac : PriceOn (disc (k.w 145000) y) (-k.w 10) w.jac
  frame (i j) : w.jac y i j = ((p.stave.wing e).frame 0 z a i j * D β j : K)
  cheap (j) : Price (k.w 155000) (toll p.scale β (u e) j)
  moderate (j) : Price 0 (lane p.scale β (u e) w y j)
  main : Price (k.w 155000) (lane p.scale β (u e) w y 0 - 1)
  ruling : Price (k.w 155000) (lane p.scale β (u e) w y 3)

structure Flash (k : Key) (p : Snap s K) (kind : Which) (ct : K) (x : K4) (u : Bool → KC)
    (w : Axis.Window) (y : K4) : Prop where
  good : w.Good
  mem : y ∈ w.S
  center : w.chart y = x
  rep : PriceOn (disc w.rate y) 0 w.e
  rep_inv : PriceOn (disc w.rate y) 0 (fun y => (w.e y)⁻¹)
  tile : kind = .tile → TileFlash k p x u w y
  hm : kind ≠ .tile → ∃ e z a β, HMFlash k p ct x u w y e z a β

variable {i : Type} [Finite i]

/-- Microscopic requirements in one snapshot, at a fixed setting
of slower clocks (`ct` is tile clock; unused in tile case).
There must be appropriate Flash geometry for each active mode and
on its face only. -/
structure Align (k : Key) (p : Snap s K) (kind : Which) (ct : K)
    (f : Focus i) : Prop where
  entropy : Clock.Weight {κ | f.plan.Has κ} (k.w 800000)
  lifts (e) : Clock.LiftsSeq (f.μ e)
  dc (e) : f.μ e 0 = 0
  flash {κ} : κ ≠ 0 → f.plan.Has κ → ∀ x ∈ f.plan.face κ,
    ∃ w ∈ f.plan.windows κ, ∃ y,
      Flash k p kind ct x (fun e => f.μ e κ x) w y

end Focus

/-! ### Iris and guard -/

/-- Iris for an optical device. The multiplier splits as a sum of
angular fares times microscopic coefficients. The movement set
for amplitude tests can depend on the origin. -/
structure Iris where
  cut : OH
  fare : Bool → OH
  through : Phase 4 → Port

/-- Width for ordinary tests. -/
def Which.width (k : Key) (kind : Which) : ℝ :=
  if kind = .tile then k.w 10 else k.w 70000

omit [Zoom] in
theorem Which.le_width (k : Key) (kind : Which) : k.w 10 ≤ kind.width k := by
  unfold width
  split
  · exact le_rfl
  · exact k.mono (by decide)

theorem Which.wide {k : Key} {Ω : Port} (kind : Which) (h : Avg.Wide (k.w 10) Ω) :
    Avg.Wide (kind.width k) Ω :=
  fun _ hz => Set.Subset.trans (disc_anti (kind.le_width k)) (h _ hz)

namespace Snap
variable (p : Snap s K)

def cut (kind : Which) : OH :=
  if kind = .tile then fun z => p.glass.χT z
  else fun z => p.glass.χH z

def fare (kind : Which) (e : Bool) : OH :=
  if kind = .tile then fun z => p.glass.it z
  else fun z => p.glass.ih e z

def iris (k : Key) (kind : Which) : Iris where
  cut := p.cut kind
  fare := p.fare kind
  through z := disc (kind.width k) z

/-- Metric used for trace adjustment; adjust only on hard note. -/
def traceM (kind : Which) : Fin 4 → Fin 4 → OH :=
  if kind = .hard then (fun i j z => p.nom z.1 i j) else 0

end Snap

def Iris.zone (I : Iris) : Port :=
  {z | ¬ NearZ z {v | I.cut v = 0}}

namespace Focus
variable {i : Type}

def weight (I : Iris) (f : Focus i) (κ : Clock i) (z : Phase 4) : KC :=
  ∑ e, I.fare e z * f.μ e κ z.1

variable [Finite i]

/-- Signal readout: useful for rendering and matching runs of
the algorithm. At a phase point we have the multiplier formula
for `J`. The unprocessed signal has only the prescribed modes,
apart from its mean. -/
structure Signal (I : Iris) (f : Focus i) (z : Phase 4) (H JH : OP i) : Prop where
  periodic : PeriodicZ (fun t => H (t, z))
  lifts : Lifts (fun t => H (t, z))
  periodic_J : PeriodicZ (fun t => JH (t, z))
  lifts_J : Lifts (fun t => JH (t, z))
  mode {κ} : CartInt κ → Clock.mode JH κ z = f.weight I κ z * Clock.mode H κ z
  active {κ} : CartInt κ → κ ≠ 0 → Clock.mode H κ z ≠ 0 →
    f.plan.Has κ ∧ z.1 ∈ f.plan.face κ

open Lucid

/-- Tests through a window. The scalar on the test path divides out
the representative phase. -/
def scope (I : Iris) (f : Focus i) : Scope i where
  freq := {κ | f.plan.Has κ}
  miss κ := {z | z.1 ∉ f.plan.face κ}
  test κ z := {q | Set.MapsTo q.γ delta (I.through z) ∧
      ∃ w ∈ f.plan.windows κ, ∃ y : K → K4, Arc y ∧ y 0 ∈ w.S ∧
        ∀ t ∈ delta,
          y t ∈ disc w.rate (y 0) ∧ w.chart (y t) = (q.γ t).1 ∧
          q.u t = w.e (y 0) * (w.e (y t))⁻¹}

def dev (p : Snap s K) (kind : Which) (I : Iris) (f : Focus i) : Avg.Device i :=
  Scope.device (f.weight I) I.cut (p.traceM kind)

def watch (I : Iris) (f : Focus i) : Port → Avg.Guard i :=
  (f.scope I).guardOn I.zone

def device (k : Key) (p : Snap s K) (kind : Which) (f : Focus i) : Avg.Device i :=
  f.dev p kind (p.iris k kind)

def guard (k : Key) (p : Snap s K) (kind : Which) (f : Focus i) : Port → Avg.Guard i :=
  f.watch (p.iris k kind)

end Focus

/-! ### Grammar conditions -/

open Lucid
variable {σ β ρ : Type} {t : Tune}

/-- Requirements on the microscopic multipliers on a family.
On a sheet oscillating on this note they preserve the scalar grammar.
A separate fine condition uses the same plan as for the vacuum axis. -/
structure Focus.Tint (D : Set (MI σ)) (G : Score.Gr t σ β ρ) (a : t.Note)
    (f : Panel β ρ → Clocks t.key → Focus (t.key a)) : Prop where
  stable (b θ θ') : (∀ c, a < c → θ c = θ' c) → f b θ = f b θ'
  lifts (b : β) (e) : Clock.LiftsSeq
    (fun κ (z : Clocks t.key × (ρ → K) × K4) =>
      (f (b, z.2.1) z.1).μ e κ z.2.2)
  fine {n y} : n ∈ D → G n y → (∀ b, Clocks.Only a (y b)) →
    ∀ b θ, (f b θ).plan.Fine (Clocks.focus a (y.slice b) θ)
  paint {n y} : n ∈ D → G n y → (∀ b, Clocks.Only a (y b)) →
    ∀ e, G n (Scope.paintSheet a (fun b θ => (f b θ).μ e) y)

/-- Expose aligned foci for a note. -/
def AxisVisible (k : Key) (p : Panel β ρ → Snap s K) (kind : Which)
    (ct : Clocks t.key → K) (D : Set (MI σ)) (G : Score.Gr t σ β ρ) (a : t.Note)
    (pilot : Panel β ρ → Clocks t.key → Score.Pilot (t.key a)) : Prop :=
  ∃ f, Focus.Tint D G a f ∧ ∀ b θ, (f b θ).Align k (p b) kind (ct θ) ∧
    (pilot b θ).device = (f b θ).device k (p b) kind ∧
    (pilot b θ).guard = (f b θ).guard k (p b) kind

/-- Ordinary grammar hypotheses used alongside `Focus.Tint`.
Full DSL soundness isn't required; this makes the result available
also on suitable slices and in auxiliary optical computations. -/
structure Focus.Stock (D : Set (MI σ)) (G : Score.Gr t σ β ρ) (a : t.Note)
    (p : Panel β ρ → Snap s K) : Prop where
  zero_mem : 0 ∈ D
  one : G 0 1
  sub {n y z} : n ∈ D → G n y → G n z → G n (y - z)
  before {n y} : n ∈ D → G n y → G n (Sheet.before (Set.Iio a) y)
  mean {n y} : n ∈ D → G n y → G n (Sheet.before (Set.Iic a) y)
  nominal (i j) : G 0 (fun b z => (p (b, z.2.1)).nom z.2.2 i j)
  broad : Broad D G

/-! ### Eligibility -/

/-- Geometry and angular requirements over a port. No width here;
in particular this is available also over smaller ports. -/
structure Snap.IllumAt (k : Key) (r : Stave.Gear) (p : Snap s K) (Ω : Port) : Prop where
  aligned : Aligned k r p.mill
  rich : Stave.Rich r p.nom p.stave
  mast : ∃ m : Mast, m.Legal r p.stave
  test : Glass.Test r p.mill.τ p.nom p.stave p.glass
  price (z) : z ∈ Ω → Price (-k.w 0) z.2
  low (z) : z ∈ Ω → Low r.b z.2
  cut (kind z) : z ∈ Ω → Hol (p.cut kind) (disc (k.w 10) z)
  fare (kind e z) : z ∈ Ω → Hol (p.fare kind e) (disc (k.w 10) z)

def Snap.Illum (k : Key) (p : Snap s K) (Ω : Port) : Prop :=
  ∃ r, p.IllumAt k r Ω

theorem Snap.IllumAt.mono {k r} {p : Snap s K} {Ω Ω' : Port} (h : p.IllumAt k r Ω)
    (hΩ : Ω' ⊆ Ω) : p.IllumAt k r Ω' where
  price _ hz := h.price _ (hΩ hz)
  low _ hz := h.low _ (hΩ hz)
  cut kind _ hz := h.cut kind _ (hΩ hz)
  fare kind e _ hz := h.fare kind e _ (hΩ hz)
  __ := h

theorem Snap.Illum.mono {k} {p : Snap s K} {Ω Ω' : Port} (h : p.Illum k Ω)
    (hΩ : Ω' ⊆ Ω) : p.Illum k Ω' :=
  h.imp fun _ hr => hr.mono hΩ

/-- Eligibility in a family. The angular factors are backgrounds. -/
structure Aura (k : Key) (p : Panel β ρ → Snap s K)
    (A : Ether β ρ) (Ω : Panel β ρ → Port) : Prop where
  illum (b) : (p b).Illum k (Ω b)
  wide (b) : Avg.Wide (k.w 10) (Ω b)
  covers : A.Covers Ω (k.w 10)
  χH : A (fun b z => (p (b, z.1)).glass.χH z.2)
  χT : A (fun b z => (p (b, z.1)).glass.χT z.2)
  ih (e) : A (fun b z => (p (b, z.1)).glass.ih e z.2)
  it : A (fun b z => (p (b, z.1)).glass.it z.2)

end Pen
end

/-!
## Pen optics and the large angular studio

The `Pen.FocusTheory` contract. See above for primitive design.

* Optical requirements on a chamber (charge, eligibility, mode
  readout, etc.).
* The frame theorem `axis` for using such a primitive at a
  given note with a given grammar.
* Studio theorem. At a **single** wing pose, build an auxiliary
  chamber for hard and mask supporting a much wider angular
  aperture. It is a local construction: a neighborhood for position
  and a large set of momenta. Shutter always open (cutoff 1),
  with a different angular denominator; we include overlap facts
  for comparing *exact* solves in the two chambers.
* `Capsule.Wide` is vocabulary for the resulting angular
  extensions in the applications.

This serves the variational/optical calculations of ADS bchirp and
their use in breact; in particular it supports angular interpolation
and high divided differences over the zoom field.
-/

open ZoomCalc
open Avg (Port)
open Raw (PriceOn)
open OpticK (Phase)

section
variable [Zoom]

/-- Screen angle normalized to a large aperture `L`. -/
def KnotFrame.screenArg (f : KnotFrame) (L : K) (u : K4) : KnotFrame.Y :=
  L⁻¹ • f.angle u

namespace Capsule

def angles (δ : ℝ) : Set KnotFrame.Y :=
  {z | Price δ z}

/-- On a slit of null momenta, agreement with a priced analytic
function at aperture close to L, extended by homogeneity of
degree two. No uniqueness or compatibility of these extensions is
required. -/
structure Wide (L : K) (f : KnotFrame) (ok : Set K4) (w : ℝ) (Y : K4 → KC) : Prop where
  extend (δ : ℝ) : 0 < δ →
    ∃ U : KnotFrame.Y → KC,
      LiftsOn U (angles δ) ∧ Hol U (angles δ) ∧ PriceOn (angles δ) w U ∧
      ∀ u ∈ ok, f.quad u = 0 → f.amp u ≠ 0 → f.screenArg L u ∈ angles δ →
        Y u = (f.factor u)^2 • U (f.screenArg L u)

end Capsule
end

namespace Pen
open Lucid

section
variable [Zoom] {s : Staff}

/-- Slit with the hard-mask shutter wide open. -/
def Snap.lamp (k : Key) (p : Snap s K) (Ω : Port) (x : K4) (f : KnotFrame) : Set K4 :=
  {u | (x, u) ∈ Ω ∧ NearZ (x, u) {z | p.glass.χH z = 1} ∧
    Low (k.w 10000) (f.amp u)}

/-- For the special large-angular solve, the denominator
is a height on the chamber. Use momentum strata to avoid
paying any angular analyticity cost for dividing by height.
We also have the height defined globally, to allow
extensions of the inverse as background. -/
structure Focus.Studio where
  Ω : Port
  height : Phase 4 → K

namespace Focus.Studio

def stratum (S : Studio) (h : ℝ) : Port :=
  {z | z ∈ S.Ω ∧ ExactPrice h (S.height z)}

/-- Iris with both fare factors using the same inverse. -/
def iris (S : Studio) (I : OH) : Iris where
  cut := 1
  fare _ := I
  through z := {v | ∃ h, z ∈ S.stratum h ∧ v ∈ S.stratum h}

/-- Calibrated studio. Supplies the frame theorem at **any**
hard or mask note working in this snapshot, with this tile
clock, using an ether satisfying the following:
* Analyticity on momentum strata;
* Admission of the inverse (some extension outside the
  chamber).
Use with the *nominal* leading metric. -/
structure Valid (S : Studio) (k : Key) (p : Snap s K) (ct : K) (δ : ℝ) : Prop where
  wide : Avg.Wide (k.w 500000) S.Ω
  momentum (z) : z ∈ S.Ω → Price (-k.w 450000) z.2
  bounded : ∃ v, ∀ z, Price v (S.height z)
  uniform : ∃ v, UniformZ v S.height
  price (z) : z ∈ S.Ω → Price (-k.w 10000) (S.height z)
  low (z) : z ∈ S.Ω → Low (k.w 10000) (S.height z)
  hol : Hol S.height S.Ω
  wide_stratum (h) : Avg.Wide (k.w 500000) (S.stratum h)
  scale {x u} {c : K} : (x, u) ∈ S.Ω → (x, c • u) ∈ S.Ω →
    S.height (x, c • u) = c * S.height (x, u)
  axis {t : Tune} {σ β ρ : Type} [Finite σ] [Finite ρ]
      {D : Set (MI σ)} {G : Score.Gr t σ β ρ} {a : t.Note}
      {A : Ether β ρ} {I : OH} {w : ℝ} {kind : Which} {f} :
    k.w 900000 ≤ w →
    Stock D G a (fun _ => p) → A.Fluid →
    (∀ c, A c → ∀ b h, Hol (Backdrop.slice c b) (S.stratum h)) →
    A (fun _ z => I z.2) → (∀ z ∈ S.Ω, I z = ((S.height z)⁻¹ : K)) →
    kind ≠ .tile →
    Tint D G a f → (∀ b θ, (f b θ).Align k p kind ct) →
    (frame A D G (fun _ => S.Ω) w δ).At a
      (fun b θ => (f b θ).dev p kind (S.iris I))
      (fun b θ => (f b θ).watch (S.iris I) S.Ω)
      (fun _ => Score.Q p.nominal)

/-- Access to the studio from a lamp. -/
structure Entry (S : Studio) (k : Key) (p : Snap s K) (x : K4) (f : KnotFrame)
    (Ω : Port) (δ : ℝ) : Prop where
  knots (z) : z ∈ Capsule.angles δ →
    let v : Phase 4 := (x, f.send (p.scale • z))
    v ∈ S.Ω ∧ S.height v = f.rho
  overlap (u) : u ∈ p.lamp k Ω x f →
    let U := disc (k.w 60000) (x, u)
    U ⊆ Ω ∧ (∀ v ∈ U, p.glass.χH v = 1) ∧ ∃ h, U ⊆ S.stratum h

end Focus.Studio
end

open DSL

class FocusTheory : Prop where
  /-- Illumination from a geometry and glass family. -/
  illum [Zoom] {s : Staff} {k : Key} {r : Stave.Gear} {m : Mill s K}
      {ρ : Type} [Finite ρ] {p : (ρ → K) → Snap s K} {M : (ρ → K) → Mast} :
    Good r p M → Aligned k r m → (∀ v, (p v).mill = m) →
    Glass.Deserves r m.τ (fun v => (p v).nom)
      (fun v => (p v).stave) (fun v => (p v).glass) →
    ∀ (v : ρ → K) (Ω : Port),
    (∀ z ∈ Ω, Price (-k.w 0) z.2) →
    (∀ z ∈ Ω, Low r.b z.2) →
    (p v).IllumAt k r Ω

  /-- In one snapshot with one focus. For hard and mask,
  works on somewhat smaller chambers too. -/
  secures [Zoom] {s : Staff} {i : Type} [Finite i] {k : Key} {p : Snap s K}
      {Ω : Port} {kind : Which} {ct : K} {f : Focus i} {g : MF} :
    p.Illum k Ω → Avg.Wide (kind.width k) Ω →
    p.Weather k g → (∀ x, (g x).IsSymm) → (∃ v, UniformZ v g) →
    f.Align k p kind ct →
    (f.guard k p kind Ω).Secures Ω (k.w 900000) (k.w 0) (f.device k p kind) (Score.Q g)

  /-- Axis theorem for ordinary chambers. -/
  axis [Zoom] {s : Staff}
      {t : Tune} {σ β ρ : Type} [Finite σ] [Finite ρ]
      {D : Set (MI σ)} {G : Score.Gr t σ β ρ} {a : t.Note}
      {k : Key} {p : Panel β ρ → Snap s K}
      {A : Ether β ρ} {Ω : Panel β ρ → Port} {w ε : ℝ}
      {kind : Which} {f} {g : Panel β ρ → MF} :
    k.w 900000 ≤ w → 0 < ε → ε ≤ k.w 0 →
    Focus.Stock D G a p → A.Fluid → Aura k p A Ω →
    Focus.Tint D G a f → (∀ b θ, ∃ ct, (f b θ).Align k (p b) kind ct) →
    (∀ b, (p b).Weather k (g b)) →
    (∀ b x, (g b x).IsSymm) → (∀ b, ∃ v, UniformZ v (g b)) →
    (frame A D G Ω w ε).At a
      (fun b θ => (f b θ).device k (p b) kind)
      (fun b θ => (f b θ).guard k (p b) kind (Ω b))
      (fun b => Score.Q (g b))

  /-- A large-angular studio at a fixed wing pose. -/
  studio [Zoom] {s : Staff} {k : Key} {r : Stave.Gear} {p : Snap s K}
      {Ω : Port} {ct : K}
      {e : Bool} {x : K4} {z : K} {a : Coord K} {d : K4}
      {δ : ℝ} :
    let f := (p.stave.wing e).poseFrame p.nom d z a
    p.IllumAt k r Ω → Avg.Wide (k.w 10) Ω →
    (p.stave.wing e).Places e ct x z a → z ∈ r.band (1 / 10) (9 / 10) →
    f.Test r.b → 0 < δ → δ ≤ k.w 0 →
    f.Valid r.b ∧ p.scale ≠ 0 ∧
      ∃ S : Focus.Studio, S.Valid k p ct δ ∧ S.Entry k p x f Ω δ

  /-- Mode readout at the much lower cost of only alignment of the focus;
  works with any iris. -/
  signal [Zoom] {s : Staff} {i : Type} [Finite i] {k : Key} {p : Snap s K}
      {kind : Which} {ct : K} {f : Focus i} {I : Iris} {Ω : Port} {H : OP i} {z} :
    f.Align k p kind ct → (f.watch I Ω).good H → z ∈ Ω →
    f.Signal I z H ((f.dev p kind I).J H)

/-! ### Comparing admissions -/

section
variable [Zoom] {s : Staff} {i : Type} [Finite i]
variable {k : Key} {p : Snap s K} {kind : Which} {f : Focus i}

variable {I : Iris} {Ω Ω' : Port} {H : OP i}

theorem Focus.admit_mono (h : (f.watch I Ω).Admit Ω H) (hΩ : Ω' ⊆ Ω) :
    (f.watch I Ω').Admit Ω' H :=
  Scope.admit_mono h hΩ

theorem Focus.linear :
    Score.LinearOn (f.watch I Ω) (f.dev p kind I) Ω where
  admit_smul c h := Scope.admit_smul h c
  J_smul c _ _ _ := congrFun (Scope.paint_smul _ c _) _
  J_sub _ _ _ _ := congrFun (Scope.paint_sub _ _ _) _

theorem Focus.admit_guard_mono (h : (f.guard k p kind Ω).Admit Ω H) (hΩ : Ω' ⊆ Ω) :
    (f.guard k p kind Ω').Admit Ω' H :=
  Focus.admit_mono h hΩ

theorem Focus.linear_guard :
    Score.LinearOn (f.guard k p kind Ω) (f.device k p kind) Ω :=
  Focus.linear

theorem Focus.Align.signal [FocusTheory] {ct : K} {z}
    (h : f.Align k p kind ct) (hg : (f.guard k p kind Ω).good H) (hz : z ∈ Ω) :
    f.Signal (p.iris k kind) z H ((f.device k p kind).J H) :=
  FocusTheory.signal h hg hz

theorem Iris.mem_zone {z} (hz : I.cut z ≠ 0) : z ∈ I.zone := by
  intro h
  have := NearZ.mem h
  exact hz this

/-- On an overlap where the ordinary shutter is open,
studio admission implies ordinary admission. The point is just that
the ordinary probe tests here also count as studio probe tests. -/
theorem Focus.Studio.admit_guard
    {S : Studio} {I : OH} {Ω : Port} {H : OP i}
    (hΩ : ∃ h, Ω ⊆ S.stratum h)
    (hχ : ∀ z ∈ Ω, p.cut kind z = 1)
    (h : (f.watch (S.iris I) Ω).Admit Ω H) :
    (f.guard k p kind Ω).Admit Ω H := by
  obtain ⟨v, hv⟩ := hΩ
  have g : (f.scope (S.iris I)).Good Ω H := h.good
  refine ⟨⟨g.regular, g.periodic, ⟨g.pass.vanish, ?_⟩⟩, h.hard.mean, ?_⟩
  · intro z κ q hit test valid
    refine g.pass.arc ?_ ⟨?_, test.2⟩ valid
    · exact ⟨hit.here, hit.int, hit.ne, hit.freq, hit.not_miss⟩
    · exact fun _ ht => ⟨v, hv hit.here, hv (valid.stays ht)⟩
  · intro z hz
    have hc : (p.iris k kind).cut z.2 = 1 := hχ _ hz.1
    exact (hz.2 (Iris.mem_zone (hc.symm ▸ one_ne_zero))).elim

end
end Pen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
