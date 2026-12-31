module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.Latch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.PassCover
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BCreditBoard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OFocusKnot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon.Width

/-!
# Preparing work for the wings

This is for activation in the compact exterior construction (ADS,
breact, e.g., “Localization and successive passes”, “Splitting a physical
request”). The scenery includes a family of wings of tiles,
and accuracy regions. There's an optical and a physical step.
Before trying to solve either step, we'd like to set up individual
tasks for the wings:

* give the wing a workspace mask (`Spool`);
* divide an optical request among wings, with a window;
* divide a physical request among wings, with modulation that keeps
  divergence under control.

Here we specify hypotheses and conclusions of this preparation.
The last point builds on the tensor splitting law `Cover.Problem.Coverage`
but goes further: we must restrict to poses on a strip and still
recover the request (after taking means).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Credit DSL
open Rotate (Iso RM)
open Cover (Z)
open scoped Matrix

section
variable [Zoom] [Request] [Design] [Forecast]

/-! ## Geometric hypotheses -/

/-- Spectator for Tone. -/
abbrev spectator (v : K) : Unit → K := fun _ => v

/-- Nominal backdrop. -/
abbrev backdrop (e : Venue) : Tone.Backdrop Unit where
  g s := e.nom (s.1 ()) s.2
  map s := e.map s.2

/-- Nominal momentum. -/
abbrev ray (e : Venue) (v : K) (x : K4) := (backdrop e).ray (spectator v, x)

/-- Knot frame (reference covector dt). -/
abbrev knot (e : Venue) (w : e.Wings) (v : K) :=
  (e.wing w v).poseFrame (e.nom v) (Pi.single 0 1)

/-- High bare vacuum accuracy. -/
def Bare (e : Venue) (v : K) (x : K4) : Prop :=
  Price (e.y.x * c 180) (Raw.E e.Λ (fun x => (e.nom v x).map KC.ofK) x)

/-- Input aperture condition at a pose. -/
structure Apron (e : Venue) (w : e.Wings) (v z : K) (a : Coord K)
    (waste : Z → K) : Prop where
  bare : Bare e v ((e.wing w v).hit z a)
  clean : waste (v, (e.wing w v).hit z a) < 0.92 → 0.9 ≤ (e.wing w v).canvas a
  low : Low (e.gear w.1).b ((knot e w v z a).amp (Pi.single 0 1))
  exactPrice : ExactPrice 0 ((knot e w v z a).send 0)
  hard : NearZ ((e.wing w v).hit z a, (knot e w v z a).send 0)
    {q | (e.glass w.1 v).χH q = 1}

/-- Regions for the task. We need extra accuracy when waste is low,
and optical accuracy on `query`. -/
structure Tray where
  waste : Z → K
  need : Set Z
  query : Set (Z × KV 3)
  safe : Set Z

/-- Basic range, regularity and symmetry; queries are away from high waste,
on the sphere, and their nominal momenta are null and of price exactly zero. -/
structure Tray.OK (r : Tray) (e : Venue) : Prop where
  range (z) : r.waste z ∈ Set.Icc 0 1
  uniform : UniformZ (1e6 * e.y.B0) r.waste
  jumps : ∀ ⦃v v' t z⦄, e.group.Jump v v' t z → ∀ x,
    r.waste (v', (Iso.az t z).pos x) = r.waste (v, x)
  query {z P} : (z, P) ∈ r.query → P ∈ Tone.sphere ∧ r.waste z ≤ 0.9
  ray_exact {v x P} : ((v, x), P) ∈ r.query → ExactPrice 0 (ray e v x P)
  ray_quad {v x P} : ((v, x), P) ∈ r.query → quadForm (e.nom v x) (ray e v x P) = 0

/-- Access to a wing, formulated using the central ruling. The function
`χ` is a penalty for leaving the safe region. -/
def Through (e : Venue) (w : e.Wings) (χ : Z → K) (v : K) (x : K4) : Prop :=
  let f := e.wing w v
  ∃ a, f.chart.pos a = x ∧ 0.98 ≤ f.shine a.1 ∧ 0.9 ≤ f.canvas a ∧
    ∀ s, 0.05 ≤ f.canvas (a.1, s) → χ (v, f.chart.pos (a.1, s)) = 0

/-- Coverage and workspace. A through wing comes with a whole marked
line inside the safe region (where bright enough). -/
structure Route (r : Tray) (e : Venue) (P : Cover.Problem e.Wings)
    (χ : Z → K) : Prop where
  b : P.b = e.y.B0
  lattice : P.lattice = e.group
  nom : P.nom = Function.uncurry e.nom
  need : r.need ⊆ P.demand
  waste {z} : z ∈ P.waste → 0.92 ≤ r.waste z
  coverage : P.Coverage
  range (z) : χ z ∈ Set.Icc 0 1
  jumps : ∀ ⦃v v' t z⦄, e.group.Jump v v' t z → ∀ x,
    χ (v', (Iso.az t z).pos x) = χ (v, x)
  uniform : UniformZ (1e6 * e.y.B0) χ
  safe {z} : z ∉ r.safe → χ z = 1
  thru (w) {v x} : (v, x) ∈ P.thru w → Through e w χ v x

/-- Supplementary geometry for either step. -/
structure Manifest (r : Tray) (e : Venue) : Prop where
  ok : r.OK e
  route : ∃ P χ, Route r e P χ
  jac {v x} : r.waste (v, x) < 0.99 →
    let j := (backdrop e).jac (spectator v, x)
    j.det ≠ 0 ∧ Price (-e.y.B0) j⁻¹
  apron (w : e.Wings) {v z a} : z ∈ (e.gear w.1).band (-1) 1 →
    0.05 ≤ (e.wing w v).shine a.1 → 0.05 ≤ (e.wing w v).canvas a →
    Apron e w v z a r.waste
  hard (w : e.Wings) {v x P} : ((v, x), P) ∈ r.query →
    0.24 ≤ (e.wing w v).chart.pad x →
    NearZ (x, ray e v x P) {q | (e.glass w.1 v).χH q = 1}
  tile (w : e.Wings) {v x P} : ((v, x), P) ∈ r.query →
    (e.gear w.1).tiled = true → 0.9 ≤ (e.mast w.1 v).mark x →
    NearZ (x, ray e v x P) {q | (e.glass w.1 v).χT q = 1}

/-! ## Working room on one wing -/

/-- Workspace mask. Independent of ruling parameter. -/
abbrev Spool := K → K → Launch K → K

/-- Aperture available in the workspace. -/
structure Aperture (e : Venue) (w : e.Wings) (v z : K) (a : Coord K)
    (waste : Z → K) : Prop extends Apron e w v z a waste where
  test : (knot e w v z a).Test (e.gear w.1).b
  lamp : ∀ q ∈ disc (Tone.room e.y e.j) ((e.wing w v).hit z a, (knot e w v z a).send 0),
    (e.glass w.1 v).χH q = 1

/-- Workspace available on one wing. Under just the coarse mask and
canvas thresholds here, we have the indicated lighting, reservation
respect and aperture. -/
structure Spool.Works (r : Tray) (e : Venue) (w : e.Wings) (F : Spool) : Prop where
  range (v z l) : F v z l ∈ Set.Icc 0 1
  latched : Latched e.group (e.wing w) (fun p => F p.1 p.2.1 p.2.2.1)
  mate {v a b} : (e.wing w v).Mate a b → ∀ z, F v z a.1 = F v z b.1
  periodic (v l) {z z'} : IntK (z - z') → F v z l = F v z' l
  untiled : (e.gear w.1).tiled = false → ∀ v z z' l, F v z l = F v z' l
  lifts : Lifts (fun p : K × K × Launch K => F p.1 p.2.1 p.2.2)
  hol (v z l) : Hol (fun p : K × K × Launch K => F p.1 p.2.1 p.2.2)
    (disc (1e9 * e.y.B0) v ×ˢ disc (e.y.uThin / 100) z ×ˢ disc (1e9 * e.y.B0) l)
  lights {v z l} : 0.01 ≤ F v z l →
    z ∈ (e.gear w.1).band 0.45 0.55 ∧ 0.92 ≤ (e.wing w v).shine l
  safe {v z} {a : Coord K} :
    0.01 ≤ F v z a.1 → 0.116 ≤ (e.wing w v).canvas a →
    (v, (e.wing w v).chart.pos a) ∈ r.safe ∧ (v, (e.wing w v).hit z a) ∈ r.safe
  aperture {v z} {a : Coord K} :
    0.02 ≤ F v z a.1 → 0.06 ≤ (e.wing w v).canvas a →
    Aperture e w v z a r.waste
  query {v x P} : ((v, x), P) ∈ r.query →
    ∀ {x' p'}, (x', p') ∈ disc (Tone.room e.y e.j) (x, ray e v x P) →
    ∀ {z a}, (e.wing w v).hit z a = x' →
      0.02 ≤ F v z a.1 → 0.06 ≤ (e.wing w v).canvas a →
        0.9 ≤ (e.wing w v).canvas a ∧
        NearZ (x', p') {q | (e.glass w.1 v).χH q = 1} ∧
        Low (2 * (e.gear w.1).b) ((knot e w v z a).amp p')

/-! ## Profile requirements -/

/-- Tile-clock value on a pose. -/
abbrev slot (e : Venue) (w : e.Wings) (v z : K) (a : Coord K) : K :=
  Wing.sign w.2 * (z - (e.wing w v).theta a.1)

/-- Woven width for a physical field: good extension from the lit poses. -/
def WovenPull {A A' : Type} [Arcs A] [Reps A A'] (e : Venue) (w : e.Wings)
    (R u : ℝ) (F : K → K → K4 → A) : Prop :=
  ∃ F' : Ribbon.Pos → A, Ribbon.Woven (e.wing w) R u F' ∧
    ∀ v z a, (e.wing w v).Lit a →
      F' (v, z, a) = F v (slot e w v z a) ((e.wing w v).hit z a)

/-- A point reached by a pose with this tile clock,
with lower bounds for workspace mask and canvas. -/
def Spool.Spot (e : Venue) (w : e.Wings) (F : Spool) (f c : K)
    (v t : K) (x : K4) : Prop :=
  ∃ z a, (e.wing w v).Places w.2 t x z a ∧
    f ≤ F v z a.1 ∧ c ≤ (e.wing w v).canvas a

/-! ## Optical task -/

/-- Optical request. -/
abbrev Goal := Z × KV 3 → K

/-- Radial width, with increment fraction `f`. -/
abbrev width (e : Venue) (i : Fin e.y.steps) (f : ℝ) :=
  radial e.y e.j i.val + f * e.y.step

/-- Request conditions on the sphere. -/
structure Goal.Fit (r : Tray) (e : Venue) (i : Fin e.y.steps) (d : ℝ) (D : Goal) : Prop where
  price (s P) : P ∈ Tone.sphere → Price d (D (s, P))
  support (s P) : P ∈ Tone.sphere → D (s, P) ≠ 0 → s ∈ r.need ∧ r.waste s ≤ 0.97
  jumps : ∀ ⦃v v' t z⦄, e.group.Jump v v' t z →
    ∀ x P P', P ∈ Tone.sphere → P' ∈ Tone.sphere →
      (Iso.az t z).m *ᵥ ktx 0 P = ktx 0 P' →
      D ((v', (Iso.az t z).pos x), P') = D ((v, x), P)
  lifts : LiftsOn D (Set.univ ×ˢ Tone.sphere)
  hol (s P) : P ∈ Tone.sphere →
    Hol D (disc (width e i 0.10) s ×ˢ (disc (angular e.y e.j i.val) P ∩ Tone.sphere))

/-- At a query with live launch. -/
structure LitQuery (e : Venue) (w : e.Wings) (D : Tone.Demand Unit)
    (win : K → Tone.Window) (v : K) (x : K4) (P : KV 3) : Prop where
  speed : Low (Tone.fee e.y e.j) (D.speed (spectator v, x) (ray e v x P))
  mark : (e.gear w.1).tiled = true → (e.mast w.1 v).mark x = 1
  lamp : (e.gear w.1).tiled = true →
    ∀ q ∈ disc (Tone.room e.y e.j) (x, ray e v x P), (e.glass w.1 v).χT q = 1
  pulse : (e.gear w.1).tiled = true →
    let g := e.gear w.1
    ∀ φ : K4 → K, (Hol φ (disc g.b x) ∧ ∀ y ∈ disc g.b x,
      (∀ h, difZ φ y h = (e.stave w.1 v).sail.freq y ⬝ᵥ h) ∧
      ∀ k, g.Freq k → (e.mast w.1 v).tile k y = KC.wave (k * φ y)) →
    Tone.PulseFits e.y e.j x ⟨g.pitch, φ⟩ (fun y => D.u (spectator v, y)) ∧
      Tone.WindowFits e.y e.j x ⟨g.pitch, φ⟩ (win v) (D.noise (spectator v, x))

/-- Prescription task for an optical contribution from this wing.
Includes `win`, the tile window to use with the waveform. The pulse
requirement is only for Live queries. -/
structure Optical (r : Tray) (e : Venue) (i : Fin e.y.steps) (d : ℝ) (w : e.Wings)
    (F : Spool) (D : Tone.Demand Unit) (win : K → Tone.Window) : Prop where
  eligible : Tone.Eligible e.y e.j (angular e.y e.j i.val + e.y.step / 4) D
  bg : D.toBackdrop = backdrop e
  d_eq : D.d = d
  w_eq : D.w = width e i 0.10
  a_eq : D.a = angular e.y e.j i.val
  rotated : ∀ ⦃v v' t z⦄, e.group.Jump v v' t z → ∀ x, ∃ m,
    D.Rotated (spectator v, x) (spectator v', (Iso.az t z).pos x) (Iso.az t z).m m
  jumps : ∀ ⦃v v' t z⦄, e.group.Jump v v' t z → ∀ u x,
    win v' (u, (Iso.az t z).pos x) = win v (u, x)
  periodic (v x) : PeriodicZ (fun u => win v (u, x))
  mean (v x) : D.η (spectator v, x) ≠ 0 → Clock.mean (win v) x = 1
  price (v u x) : Price (-Tone.fee e.y e.j) (win v (u, x))
  uniform : UniformZ (2 * (e.gear w.1).pitch) (Function.uncurry win)
  woven : WovenPull e w (width e i 0.10) e.y.uThin
    (fun v t x => win v (fun _ => t, x))
  support (v u x) : D.η (spectator v, x) ≠ 0 → win v (u, x) ≠ 0 →
    F.Spot e w 0.9 0.85 v (u 0) x
  untiled : (e.gear w.1).tiled = false → win = 1 ∧ D.noise = 0
  query {v x P} : ((v, x), P) ∈ r.query → Tone.Live e.y e.j D (spectator v) x →
    LitQuery e w D win v x P

/-! ## Physical task -/

/-- Physical request to be serviced. We need high accuracy for
the divergence where waste isn't too high. -/
structure Want (r : Tray) (e : Venue) (i : Fin e.y.steps) (d : ℝ) (S : Z → RM) : Prop where
  symm (z) : (S z).IsSymm
  uniform : UniformZ (width e i 0.51) S
  price (z) : Price (d - e.y.x * c 160) (S z)
  jumps : Film.Turns e.group (Function.curry S)
  support (z) : S z ≠ 0 → z ∈ r.need
  div {z} : r.waste z < 0.92 →
    Price (d + e.y.x * c 175) (Cover.div (Function.uncurry e.nom) S z)

/-- Physical request for one wing, allowing dependence on the tile clock. -/
abbrev Dye := K → K → K4 → RM

/-- Tile mean. -/
def Dye.mean (T : Dye) : Film :=
  fun v => Clock.mean (i := Fin 1) (fun p => T v (p.1 0) p.2)

/-- Modulation with good support and local divergence control. -/
structure Dye.Good (r : Tray) (e : Venue) (i : Fin e.y.steps) (d : ℝ) (w : e.Wings)
    (F : Spool) (T : Dye) : Prop where
  symm (v t x) : (T v t x).IsSymm
  jumps (t) : Film.Turns e.group (fun v => T v t)
  periodic (v) {t t'} : IntK (t - t') → T v t = T v t'
  untiled : (e.gear w.1).tiled = false → ∀ v t t', T v t = T v t'
  uniform : UniformZ (2 * (e.gear w.1).pitch)
    (fun p : K × K × K4 => T p.1 p.2.1 p.2.2)
  woven : WovenPull e w (width e i 0.53) e.y.uThin T
  price (v t x) : Price (d - e.y.x * c 163) (T v t x)
  div {z} : r.waste z ≤ 0.8 → ∀ t,
    Price (d + e.y.x * c 173)
      (Cover.div (Function.uncurry e.nom) (fun y => T y.1 t y.2) z)
  support (v t x) : T v t x ≠ 0 → F.Spot e w 0.8 0.7 v t x

end

/-- Both the optical and the physical request can be divided among
wings, with the lighting, support and sharp widths specified above. -/
class Theory : Prop where
  latch : ∀ [Request] [Design] [Forecast] [Zoom] {e : Venue}, e.OK →
    ∀ (w : e.Wings) ⦃v v' t z⦄, e.group.Jump v v' t z →
      LatchLaw (e.gear w.1) (e.wing w v) (e.wing w v') (Iso.az t z)
  brush : ∀ [Request] [Design] [Forecast] [Zoom] {r : Tray} {e : Venue} {i d} {D : Goal},
    e.OK → Manifest r e → D.Fit r e i d →
    ∃ (F : e.Wings → Spool) (G : e.Wings → Tone.Demand Unit) (win : e.Wings → K → Tone.Window),
      (∀ w, (F w).Works r e w ∧ Optical r e i d w (F w) (G w) (win w)) ∧
      ∀ v x P, P ∈ Tone.sphere →
        ∑ w, (G w).goal ((spectator v, x), P) = D ((v, x), P)
  paint : ∀ [Request] [Design] [Forecast] [Zoom] {r : Tray} {e : Venue} {i d S},
    e.OK → Manifest r e → Want r e i d S →
    ∃ (F : e.Wings → Spool) (T : e.Wings → Dye),
      (∀ w, (F w).Works r e w ∧ (T w).Good r e i d w (F w)) ∧
      ∀ v x, ∑ w, (T w).mean v x = S (v, x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass
