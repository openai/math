module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisButton
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BHardWing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.PoseChart.OFocusChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerGold

/-!
# Hard and mask pixels for a stave

Two of the axes in bchirp and their ingredients for a fixed pen snapshot.
They play the roles of the rapid differential equations for nonzero
phases (hard), and for rapid oscillations in the slot clock (mask).

* For a single pixel we compute moments, the boosted model, then the
  coefficient fields of a pulse. The hard pixel is `hPixel`; the mask
  one is `mPixel` for the unit frequency, easy to shift. These are formulas
  at a spot.
* Across spots on a wing we give an actual pulse prescription, without
  first calling for a choice of an admissible spot for spacetime points.
  This is wrapped up in `hButton`, `mButton`, with their ruling responses.
* There is also a lighting coefficient for the optical solver:
  `hLight`, `mLight`.
* For the hard waves we give the seeds (`page`) via the nib labels and
  the readings on the spots.

These are low-level formulas; later calibration checks where and
how they work. Later one can also learn how to get at such formulas
in real applications.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Axis ZoomCalc DSL SW.Rosen
open scoped Matrix

variable [Zoom]

variable {s : Staff}

namespace Armor

def Active (tests : ℕ) (h : Label) : Prop :=
  h ≠ 0 ∧ h.Small tests

def Alive (k : Key) (j : K) : Prop :=
  j ≠ 0 ∧ IntK j ∧ Price (-k.w 101000) j

/-- First, transverse and matrix moments for a counted weight.

For conserving weights of a transaction these are determined by the
label (changing all counts together makes no difference). We can just
use the canonical voice. When the weights are adjusted for payment,
the matrix moment can depend on the voice. -/
structure Moment where
  a : K
  T : Vec2 K
  L : Mat K

def moments (t : Velocity K) (wt : Weights K) (h : Label) : Moment :=
  let w := counts wt h.canon
  ⟨momentA w, momentT t w, momentL t w⟩

/-- Metadata for a pixel. In the hard case we specify the lane as well
as the label. Later we will admit only labels the lane takes. -/
inductive Flavor (s : Staff) where
  | hard (i : s.Lane) (h : Label)
  | mask (j : K)

namespace Flavor

def secular : Flavor s → Prop
  | .hard _ h => h.Vertex
  | .mask _ => True

/-- Boost scale. -/
def β (m : Mill s K) : Flavor s → K
  | .hard .. => m.α
  | .mask _ => K.sqrt (m.n / m.toDials.ratio)

/-- Nominal oscillation frequency, in radians. Can be signed for the mask. -/
def ν (m : Mill s K) : Flavor s → K
  | .hard .. => m.n
  | .mask j => 2 * K.pi * j * m.n

/-- Narrow longitudinal gap of an optical pencil. -/
def shadow (m : Mill s K) : Flavor s → Prop
  | .hard i h => (m.paint i).optic = true ∧ h.Half
  | .mask _ => False

/-- Index for a vertex; arbitrary otherwise. -/
def column (h : Label) : Fin 24 :=
  Classical.epsilon (fun i => ∃ n, h = Label.single i n)

/-- Velocity in the resonant case. -/
def vel (m : Mill s K) : Flavor s → Vec2 K
  | .hard i h => (m.paint i).t (column h)
  | .mask _ => 0

def conserved (m : Mill s K) : Flavor s → Moment
  | .hard i h => moments (m.paint i).t (m.paint i).wt h
  | .mask _ => ⟨1, 0, 0⟩

def adjusted (p : Snap s K) (e : Bool) (q : Spot) : Flavor s → Moment
  | .hard i h => moments (p.mill.paint i).t (p.weights e i q) h
  | .mask _ => ⟨1, 0, 0⟩

open Classical in
/-- The secular equation uses the detuned (paid) momentum. For a
virtual equation we can use the conserving one. -/
def model (f : Flavor s) (p : Snap s K) (e : Bool) (q : Spot) : Moment :=
  if f.secular then f.adjusted p e q else f.conserved p.mill

theorem model_mask (j : K) (p : Snap s K) (e : Bool) (q : Spot) :
    (mask j).model p e q = ⟨1, 0, 0⟩ := by
  rw [model, ite_eq_left (show (mask j : Flavor s).secular from trivial)]
  rfl

omit [Zoom] in section

theorem column_single (i : Fin 24) {n : ℤ} (hn : n ≠ 0) :
    column (Label.single i n) = i := by
  let h := Label.single i n
  have hex : ∃ j, ∃ m, h = Label.single j m := ⟨i, n, rfl⟩
  obtain ⟨m, e⟩ := Classical.epsilon_spec hex
  exact (Label.single_inj hn e).1.symm

theorem column_neg (h : Label) : column (-h) = column h := by
  unfold column
  congr 1
  funext i
  apply propext
  constructor <;> rintro ⟨n, e⟩ <;> refine ⟨-n, ?_⟩
  · rw [Label.single_neg, ← e, neg_neg]
  · rw [Label.single_neg, ← e]

end

end Flavor

/-- The geometrical data used for a pixel. -/
structure Sheet where
  F : Wing.M4
  iF : Wing.M4
  Γ : Wing.M2
  G : Wing.M2
  pol : Wing.M2
  area : K
  amp : K
  ivol : K

/-- Data from a patch, at resolution `δ`. At `δ = 0` we get ordinary
inverses. For use as total formulas we can set it to a tiny positive
quantity, to allow good lifts even through the dark. -/
def sheet (p : Snap s K) (δ : K) (e : Bool) (q : Spot) : Sheet :=
  let w := p.wing e
  let F := w.frame δ q.z q.a
  let Γ := w.screen p.nom δ q.z q.a
  let area := w.area p.nom δ q.z q.a
  ⟨F, clipMat δ F, Γ, clipMat δ Γ, w.pol q.z q.a,
    area, clipInv δ area, clipInv δ (Stave.volume (p.nom (p.hit e q)))⟩

namespace Sheet

variable (d : Sheet)

def p (m : Moment) : K4 :=
  R.press d.G m.a m.T m.L

def iq (δ : K) (m : Moment) : K :=
  clipInv δ (SW.sq (metric d.G) (d.p m))

open Classical in
/-- Gauge vector. -/
def v (δ : K) (m : Moment) (shadow : Prop) : K4 :=
  if shadow then
    d.iq δ m • (metric d.G *ᵥ d.p m)
  else
    gauge (clipInv δ m.a)

def h (vel : Vec2 K) : Fin 2 → Wing.M4 :=
  SW.pols (co d.Γ d.pol vel)

open Classical in
def b (δ : K) (m : Moment) (shadow : Prop) : K :=
  if shadow then 0 else -clipInv δ m.a

def pixel (δ β ν : K) (vel : Vec2 K) (m : Moment) (shadow : Prop) : Pixel KC where
  jac := KC.cmat (d.F * PoseChart.boost β)
  ijac := KC.cmat (PoseChart.boost β⁻¹ * d.iF)
  scale := KC.ofK ((β ^ 2)⁻¹)
  iscale := KC.ofK (β ^ 2)
  m := KC.cmat (metric d.Γ)
  u := KC.cmat (metric d.G)
  p := KC.cvec (d.p m)
  v := KC.cvec (d.v δ m shadow)
  iq := KC.ofK (d.iq δ m)
  h j := KC.cmat (d.h vel j)
  amp := KC.ofK d.amp
  iamp := KC.ofK d.area
  b := KC.ofK (b δ m shadow)
  factor := KC.ofK (β ^ 4 * d.ivol)
  n1 := KC.I / KC.ofK ν
  n2 := ((KC.ofK ν) ^ 2)⁻¹

end Sheet

def Flavor.pixel (f : Flavor s) (p : Snap s K) (δ : K) (e : Bool) (q : Spot) : Pixel KC :=
  (sheet p δ e q).pixel δ (f.β p.mill) (f.ν p.mill) (f.vel p.mill)
    (f.model p e q) (f.shadow p.mill)

def hPixel (p : Snap s K) (e : Bool) (i : s.Lane) (h : Label) (q : Spot) : Pixel KC :=
  (Flavor.hard i h).pixel p 0 e q

def mPixel (p : Snap s K) (e : Bool) (q : Spot) : Pixel KC :=
  (Flavor.mask 1).pixel p 0 e q

theorem mPixel_congr (p : Snap s K) (e : Bool) (z : K) (a : Coord K) (t t' : K) :
    mPixel p e (z, a, t) = mPixel p e (z, a, t') := rfl

/-! ## Pulse responses -/

open Classical in
/-- Use this oscillation for a hard label. **Virtual** means no TT send
or return; in that case toning it doesn't matter. -/
def oscillate (d : Pixel KC) (h : Label) (r : KC) : Pulse KC :=
  if h.Vertex then d.along.tone r r⁻¹ else d.virtual

/-- Full spot time from the mask clock and the launch point. -/
def timed (p : Snap s K) (cm : K) (e : Bool) (z : K) (a : Coord K) : Spot :=
  (z, a, cm + (p.wing e).mask p.mill.toDials.ratio z a.1)

/-- Finite buttons to listen to (lane-label pairs). -/
def Keys (s : Staff) (tests : ℕ) : Type :=
  { ih : s.Lane × Label // Active tests ih.2 ∧ s.Takes ih.1 ih.2 }

namespace Keys

variable {tests : ℕ}

def lane (a : Keys s tests) : s.Lane := a.val.1
def label (a : Keys s tests) : Label := a.val.2

end Keys

omit [Zoom] in
theorem active_finite (tests : ℕ) : { h | Active tests h }.Finite := by
  apply (Set.finite_Icc (α := Label) (fun _ => -(tests : ℤ)) (fun _ => tests)).subset
  intro h (ha : Active tests h)
  have b : ∀ j, -(tests : ℤ) ≤ h j ∧ h j ≤ tests := fun j => by
    have := ha.2 j
    omega
  exact ⟨fun j => (b j).1, fun j => (b j).2⟩

instance {tests : ℕ} : Fintype (Keys s tests) := by
  have h : { ih : s.Lane × Label | Active tests ih.2 ∧ s.Takes ih.1 ih.2 }.Finite :=
    (Set.finite_univ.prod (active_finite tests)).subset (fun _ h => ⟨trivial, h.1⟩)
  exact h.fintype

/-- Frequency selector for a hard label on the clock lattice. -/
def select (κ : Clock (Fin 23)) (h : Label) : K :=
  ∏ j, max 0 (1 - |κ j - h.band j|)

def gate (p : Snap s K) (κ : Clock (Fin 23)) (e : Bool) (q : Spot)
    (i : s.Lane) (h : Label) : K :=
  select κ h * (p.badge e i q).taper

/-- Hard pulse, listening with specified test cap (a finite set of labels). -/
def listen (tests : ℕ) (p : Snap s K) (κ : Clock (Fin 23)) (e : Bool) (q : Spot) :
    Pulse KC :=
  Pulse.pile fun a : Keys s tests =>
    let i := a.lane
    let h := a.label
    let d := (Flavor.hard i h).pixel p p.mill.clip e q
    (oscillate d h (p.rep e i h q)).gate (gate p κ e q i h)

def hButton (p : Snap s K) (ct cm : K) (κ : Clock (Fin 23)) : Button where
  stave := p.stave
  clk := ct
  pulse e z a := listen p.mill.tests p κ e (timed p cm e z a)

def mButton (p : Snap s K) (ct : K) (κ : Clock (Fin 1)) : Button where
  stave := p.stave
  clk := ct
  pulse e z a :=
    let d := (Flavor.mask 1).pixel p p.mill.clip e (z, a, 0)
    d.along.shift (κ 0 : KC)⁻¹

theorem oscillate_linear (d : Pixel KC) (h : Label) (r : KC) : (oscillate d h r).Linear := by
  unfold oscillate
  split
  · exact d.linear_along.tone _ _
  · exact d.linear_virtual

theorem hButton_linear (p : Snap s K) (ct cm : K) (κ : Clock (Fin 23)) :
    (hButton p ct cm κ).Linear :=
  fun _ _ _ => Pulse.Linear.pile fun _ => (oscillate_linear ..).gate _

theorem mButton_linear (p : Snap s K) (ct : K) (κ : Clock (Fin 1)) :
    (mButton p ct κ).Linear :=
  fun _ _ _ => Pulse.Linear.shift (Pixel.linear_along _) _

/-! ## Optical lighting

While the pulse sends signals along rulings, the optical response to
each frequency uses just a pointwise multiplier. On a spot where this
frequency is playing, use the conserving longitudinal component.
-/

def lamp (m : Mill s K) (f : Flavor s) : KC :=
  KC.ofK ((f.β m) ^ 2) / (2 * KC.I * KC.ofK (f.ν m) * KC.ofK (f.conserved m).a)

def hLamp (m : Mill s K) (i : s.Lane) (h : Label) : KC :=
  lamp m (.hard i h)

/-- Unit-frequency lamp for the mask. -/
def mLamp (m : Mill s K) : KC := lamp m (.mask 1)

/-- Pickup using a broader marker in the patch and the share rule in
`Stave.sound`. -/
def pickup {A : Type} [AddCommMonoid A] [Module KC A] (u : Stave K) (ct : K)
    (d : Bool → K → Coord K → A) : K4 → A :=
  u.sound ct fun e z a =>
    KC.ofK (u.shutter e z a.1 * (u.wing e).lining a) • d e z a

def listenLamp (tests : ℕ) (p : Snap s K) (κ : Clock (Fin 23)) (e : Bool) (q : Spot) : KC :=
  ∑ a : Keys s tests, KC.ofK (gate p κ e q a.lane a.label) * hLamp p.mill a.lane a.label

def hLight (p : Snap s K) (ct cm : K) (o : Bool) (κ : Clock (Fin 23)) : K4 → KC :=
  pickup p.stave ct fun e z a =>
    if o = e then listenLamp p.mill.tests p κ e (timed p cm e z a)
    else 0

def mLight (p : Snap s K) (ct : K) (o : Bool) (κ : Clock (Fin 1)) : K4 → KC :=
  pickup p.stave ct fun e _ _ =>
    if o = e then mLamp p.mill / KC.ofK (κ 0)
    else 0

/-! ## The seed -/

/-- Return a resonant polarization to the original frame. -/
def thread (x : Pixel KC) (j : Fin 2) : KM :=
  x.back (x.amp • x.h j)

def weave (p : Snap s K) (δ : K) (n : Nib s) (q : Spot) : KM :=
  thread ((Flavor.hard n.lane n.label).pixel p δ n.wing q)
    ((p.mill.paint n.lane).pol n.i)

def ribbon (p : Snap s K) (n : Nib s) (q : Spot) : KM :=
  weave p 0 n q

/-- The glyph at a spot. -/
def mark (p : Snap s K) (δ : K) (ch : Clock (Fin 23)) (n : Nib s) (q : Spot) : Glyph :=
  { p.record n.wing n.lane q with
    base := p.baseScalar n.wing n.lane n.label ch q • weave p δ n q }

def blank : Glyph := ⟨0, 0, 0, 0, 0⟩

def ticket (p : Snap s K) (e : Bool) (i : s.Lane) (x : K4) (ct cm : K) : Spot :=
  Classical.epsilon (fun q => p.fit e x ct cm q ∧ p.live e i q)

open Classical in
/-- Page for the hard seed. If the nib is active and the point admits
a spot in that lane (on its wing, with the given clocks), take any one
of these spots and use the ideal resolution. -/
def page (p : Snap s K) (ct cm : K) (ch : Clock (Fin 23)) (x : K4) : Page s :=
  fun n =>
    if n.Active then
      if p.hardFoot n.wing n.lane x ct cm then mark p 0 ch n (ticket p n.wing n.lane x ct cm)
      else blank
    else blank

/-- For rendering one wants to execute a glyph without explicit
choices. For an active nib we can read it by picking up the writes
in patch coordinates; also, use the clipped resolution then.
Agreement later, under suitable assumptions. -/
def pickupWrite (p : Snap s K) (ct cm : K) (ch : Clock (Fin 23))
    (n : Nib s) (f : Fog s) (d : Drum KC) (ink : Ink K KC) (j : Bool → ℕ) :
    K4 → KM :=
  pickup p.stave ct fun e z a =>
    if n.wing = e then
      (mark p p.mill.clip ch n (timed p cm e z a)).write f n d ink j
    else 0

end Armor

/-! ## Independence of choice for programs

If the glyphs obtained in two ways match, then good period conventions
for the trial and actual ink ensure agreement of the writes, given also
agreement of the bases.
-/

namespace Glyph.Matches

variable {g g' : Glyph} {p : Snap s K} {f : Fog s} {u : Ink K KC}
    {l : s.Lane} {e t : Bool} {n : Nib s} {d : Drum KC} {j : Bool → ℕ}

private theorem take_eq (h : g.Matches g') (hu : p.Periodic u) :
    (g.flare : KC) * u l e t g.take = (g'.flare : KC) * u l e t g'.take := by
  rw [← h.flare]
  by_cases h0 : g.flare = 0
  · simp only [h0, KC.ofK_zero, zero_mul]
  · have ha := hu.eq l e t g.take.2 (h.offset h0)
    rw [Prod.mk.eta, h.pos h0, Prod.mk.eta] at ha
    rw [ha]

theorem mark_eq (h : g.Matches g') (hu : p.Periodic u) :
    g.mark f l e u t = g'.mark f l e u t := by
  rw [mark, mark, mul_assoc _ (g.flare : KC), h.take_eq hu, h.psi, h.leg,
    ← mul_assoc]

theorem trial_eq (h : g.Matches g') (hf : p.Periodic f.trial) :
    g.trial f l e = g'.trial f l e := by
  simp only [trial, h.mark_eq hf]

theorem twist_eq {a : Label} (h : g.Matches g') (hf : p.Periodic f.trial) :
    g.twist f l e a = g'.twist f l e a := by
  rw [twist, twist, h.trial_eq hf]

theorem dial_eq (h : g.Matches g') (hf : p.Periodic f.trial) :
    g.dial f n d = g'.dial f n d := by
  rw [dial, dial, h.twist_eq hf, h.psi]

theorem spot_eq (h : g.Matches g') (hu : p.Periodic u) :
    g.spot f n u t = g'.spot f n u t := by
  rw [spot, spot, h.take_eq hu, h.mark_eq hu]

theorem extra_eq (h : g.Matches g') (hu : p.Periodic u) :
    g.extra f n u j = g'.extra f n u j := by
  simp only [extra, h.spot_eq hu]

theorem write_eq (h : g.Matches g') (hf : p.Periodic f.trial) (hu : p.Periodic u)
    (hb : g.base = g'.base) :
    g.write f n d u j = g'.write f n d u j := by
  rw [write, write, h.dial_eq hf, h.extra_eq hu, hb]

end Glyph.Matches

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
