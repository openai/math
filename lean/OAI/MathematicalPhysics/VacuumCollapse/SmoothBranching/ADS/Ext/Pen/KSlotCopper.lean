module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerGlint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tile.Theory

/-!
# Slot waveform classes

See bchirp, especially the chirp slots, effective kernels,
and dormant waves. As part of compiling an ordinary pen (one packet)
in the exterior expansion, we need an auxiliary grammar.
Here is the contract for it, `CopperTheory`.

Recall that the grammar stack cuts across the clocks of this pen,
in order from fast to slow: hard, mask, tile. Right after the pen
we have a theory in the language of effective kernels; the grammar,
free of these three clocks, is called the post grammar here.
Right after mask we have the **thermal grammar**, with the tile modes
present. (This includes the no-tile case.)

We want to add the rapid waves on the hard and mask clocks.
We work with these on apertures, in patch coordinates, at a given
address like "wing e, hard, lane i, label h". The promised
**waveform classes** are on those spots; they will support all
the needed operations, including an interface to thermal grammar.
In particular this is where chirp pairing and averaging get used.

We give the properties, not the construction, here. The spots
carry all the data here: there need not be a physical field
or even a shift profile giving a waveform by substitution.

We take equipment that's sound in a score, a post grammar at
the cut after the pen, and tile hypotheses (see `Tile.Theory`).
At those inputs:

* Work on spot variables with the scenario, clocks and spectators
  also available, so that all properties are simultaneous.
  The hard representative isn't stripped out. Think of the
  three clock shifts as passive parameters: for instance the
  seed here is for the hard clock set to zero, not read off
  from these shifts.
* The address has to be licensed (hard labels nonzero,
  audible in the degree) and the ticket active in the color
  of that wing, so the post grammar has unlimited ruling moves
  on that wing.
* **At one address and degree** (`Station`):
  stability, width (sharper upon stripping), derivatives
  in physical directions in patch coordinates, ringing,
  speed probes of earlier palettes, preservation of agreements
  between scenarios (when in no-payment mode and without veil).
  And we have gilding: a stock of aperture coefficients we can
  multiply by (see `Gilt`).
* **Mask**: extra operations in absolute mask time — average,
  differentiate, circle primitive, convolution.
* **Generation and closure**:
  seeding with permitted pigment, products including cancellation
  to mask, and multiplication by thermal fields (at a lower ticket).
* **Feeding back into thermal grammar**:
  criterion for a physical field (a sheet of shift profiles) by
  testing it as a mask waveform, with a light marker, from its
  view on the patch coordinates of one wing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open DSL ZoomCalc
open Score (Cases Board)

variable [Zoom] {t : Tune} {σ β ρ : Type} {s : Staff}

namespace Copper

/-! ## Profiles and addresses -/

abbrev Profile (t : Tune) (β ρ : Type) :=
  β → Clocks t.key × (ρ → K) × Spot → KC

local notation "Prof" => Profile t β ρ

/-- Read at a case (scenario and spectators), clocks and spot. -/
def Profile.see (f : Prof) (a : Cases β ρ) (θ : Clocks t.key) (x : Spot) : KC :=
  f a.1 (θ, a.2, x)

/-- Specify these readings. -/
def arrange (g : Cases β ρ → Clocks t.key → Spot → KC) : Prof :=
  fun b x => g (b, x.2.1) x.1 x.2.2

@[simp] theorem see_arrange (g : Cases β ρ → Clocks t.key → Spot → KC) :
    (arrange g).see = g :=
  rfl

theorem Profile.ext {f g : Prof} (e : ∀ a θ x, f.see a θ x = g.see a θ x) : f = g :=
  funext fun b => funext fun y => e (b,y.2.1) y.1 y.2.2

@[simp] theorem see_mul (f g : Prof) (a θ x) :
    (f * g).see a θ x = f.see a θ x * g.see a θ x :=
  rfl

variable (r : Rig t σ β ρ s) (o : Setup t σ β ρ s)

/-- Spot on the aperture (live for hard, face for mask). -/
abbrev On (I : Address s) (a : Cases β ρ) (x : Spot) : Prop :=
  (r.snap a).GiltFace I.wing I.lane x

def rep : Address s → Cases β ρ → Spot → KC
  | .mask _, _, _ => 1
  | .hard e i h, a, x => (r.snap a).rep e i h x

theorem rep_ne (I : Address s) (a x) : rep r I a x ≠ 0 := by
  cases I
  · exact KC.phase_ne_zero _
  · exact one_ne_zero

def License (d : MI σ) : Address s → Prop
  | .mask _ => True
  | .hard _ i h => h ≠ 0 ∧ r.Heard i d h

/-- Multiplication of waves at these addresses results in a
wave targeted at the indicated address. -/
inductive Merge : Address s → Address s → Address s → Prop
  | mask (I) : Merge I (.mask I.wing) I
  | hard (e i) {h k} (hne : h + k ≠ 0) :
      Merge (.hard e i h) (.hard e i k) (.hard e i (h + k))
  | cancel (e i) {h k} (he : h + k = 0) :
      Merge (.hard e i h) (.hard e i k) (.mask e)

/-! ## Basic operations -/

def strip (I : Address s) (f : Prof) : Prof :=
  arrange fun a θ x => f.see a θ x / rep r I a x

/-- Ring after stripping, then mark with the canvas fringe. -/
def toll (I : Address s) (i : Axis.Use) (f : Prof) : Prof :=
  arrange fun a θ x =>
    let w := (r.snap a).wing I.wing
    rep r I a x * ((w.fringe x.a : KC) *
      w.ring x.l i (fun u => (strip r I f).see a θ (x.slide u)) x.r)

/-- Speed probe for transmission through earlier moves. Mark how
fast the optical phase on this wing changes along that earlier ruling. -/
def test (e : Bool) (p : Palette β ρ) (n : ℕ) (χ : K → KC) (m : K) : Prof :=
  arrange fun a _ x =>
    let w := (r.snap a).wing e
    flare n ((p.chart a.1 a.2).pad ((r.snap a).hit e x)) *
      χ (w.speed (p.velocity a.1 a.2) (r.snap a).nom x.z x.a / m)

/-- Gilded coefficients act as multipliers via these profiles. -/
def coat (g : Cases β ρ × Spot → KC) : Prof :=
  arrange fun a _ x => g (a, x)

/-- Seed using a pigment (before multiplying by any additional
coefficients). Compare `Rig.Start`. -/
def seed (n : Nib s) (j : Bool → ℕ) (p : Pigment t β ρ) : Prof :=
  arrange fun a θ x =>
    let g := (r.snap a).record n.wing n.lane x
    (g.dial (r.veil a θ) n r.drum * g.extra (r.veil a θ) n (p a θ) j) *
      (r.snap a).baseScalar n.wing n.lane n.label 0 x

/-- View a thermal sheet in affine patch coordinates. No marker; ignores
absolute mask time. -/
def backdrop (e : Bool) (y : Sheet β t.key ρ) : Prof :=
  arrange fun a θ x =>
    y.slice a (Function.update θ r.seat.tile (Clock.flat ((r.snap a).clkT e x)),
      (r.snap a).hit e x)

def mark (e : Bool) : Prof :=
  arrange fun a _ x => flare 1 (((r.snap a).wing e).chart.light x.a)

/-! ## Absolute mask time calculus -/

/-- Vary just the time in the reading. -/
def Profile.timer (f : Prof) (a : Cases β ρ) (θ : Clocks t.key)
    (x : Spot) (u : K) : KC :=
  f.see a θ (x.z, x.a, u)

def tick (f : Prof) : Prof :=
  arrange fun a θ x => difZ (f.timer a θ x) x.t 1

def conv (χ : K → KC) (m : K) (f : Prof) : Prof :=
  arrange fun a θ x => ∫ᶻ u, χ u * f.timer a θ x (x.t + m * u)

def mean (f : Prof) : Prof :=
  arrange fun a θ x => ∫ᶻ u, f.timer a θ x u ∂unitZ

def pan (f : Prof) : Prof :=
  arrange fun a θ x => ChirpPair.circlePrimitive (f.timer a θ x) x.t

/-! ## Physical differentiation -/

/-- Spot variation at fixed tile and mask clocks in a given patch
coordinate direction. -/
def tangent (p : Snap s K) (e : Bool) (x : Spot) (i : Fin 4) : Spot :=
  let w := p.wing e
  let d := w.direction x.a i
  (d.1, d.2,
    p.mill.ratio * w.opt x.z x.a i +
    difZ w.fine x.l (Wing.unit i).1)

/-- Spot variation in a given physical coordinate direction. -/
def motion (p : Snap s K) (e : Bool) (x : Spot) (i : Fin 4) : Spot :=
  ∑ j, (((p.wing e).jac x.z x.a)⁻¹ j i) • tangent p e x j

def dx (e : Bool) (i : Fin 4) (f : Prof) : Prof :=
  arrange fun a θ x => difZ (f.see a θ) x (motion (r.snap a) e x i)

/-- Motion properties; also the speed formula on a leaf. -/
structure Borne (p : Snap s K) (e : Bool) (x : Spot) : Prop where
  hit (i) : difZ (p.hit e) x (motion p e x i) = Pi.single i 1
  tile (i) : difZ (p.clkT e) x (motion p e x i) = 0
  mask (i) : difZ (p.clkM e) x (motion p e x i) = 0
  u {V : K4 → K4} {h} :
    difZ (p.clkT e) x h = 0 →
    difZ (p.hit e) x h = V (p.hit e x) →
    difZ (fun y : Spot => (p.wing e).u y.z y.l) x h =
      (p.wing e).speed V p.nom x.z x.a

/-! ## Specification -/

variable (B : Board t σ β ρ) (J : B.Page)

local notation "Tk" => Ticket t.Color B.cap

/-- Conditions for the slot grammar at one ticket, degree and address. -/
structure Gate (q : Tk) (d : MI σ) (I : Address s) : Prop where
  degree : d ∈ B.D
  active : q.Active (r.seat.wing I.wing)
  license : License r d I

/-- Gilding independent of offset when untiled. -/
def Plain (I : Address s) (P : Gilt r.snap I.wing I.lane) : Prop :=
  o.gear.tiled = false → ∀ g, P.Gold g →
  ∀ a x y, On r I a x → On r I a y → x.a = y.a → x.t = y.t → g (a,x) = g (a,y)

/-- Waveform class laws at one gate. -/
structure Station (q : Tk) (d : MI σ) (I : Address s)
    (C : Prof → Prop) (P : Gilt r.snap I.wing I.lane) : Prop where
  stable : Hull.Stable C
  lit {f} : C f → ∀ a θ x, f.see a θ x ≠ 0 → On r I a x
  uniform {f} : C f → ∀ b, UniformZ (r.key.w 400010) (f b)
  strip_uniform {f} : C f → ∀ b, UniformZ (r.key.w 100080) ((strip r I f) b)

  dx {f} : C f → ∀ i, C (Copper.dx r I.wing i f)
  toll {f} : C f → ¬I.Virtual → ∀ i, C (Copper.toll r I i f)
  test {f p χ} : C f → r.Admires o p →
    UniformZ p.band χ → (∀ z, χ z ≠ 0 → |z| ≤ 2) →
    ∀ n m, C (Copper.test r I.wing p n χ m * f)
  coat {f g} : C f → P.Gold g → C (Copper.coat g * f)

  /-- Preserve a two-case agreement at matching spots. -/
  echo {f a a' x x'} : C f → o.noPay → r.veil = 0 →
    On r I a x → On r I a' x' →
    x'.z = x.z → x'.t = x.t →
    (r.snap a').hit I.wing x' = (r.snap a).hit I.wing x →
    (r.snap a').center I.wing x' = (r.snap a).center I.wing x →
    (∀ j, IntK (((r.snap a').wing I.wing).knit x'.l j -
      ((r.snap a).wing I.wing).knit x.l j)) →
    (∀ i, I.lane = some i → ∀ c,
      (r.snap a').copy I.wing i c x' = (r.snap a).copy I.wing i c x) →
    Agree (J q d) a a' ((r.snap a).hit I.wing x) →
    ∀ θ, f.see a θ x = f.see a' θ x'

variable (S : Tile.Scene β ρ)

/-- Additional properties at mask. -/
structure Mask (q : Tk) (d : MI σ) (e : Bool) (C : Prof → Prop) : Prop where
  tick {f} : C f → C (Copper.tick f)
  conv {f χ} : C f → UniformZ o.U χ → (∀ z, χ z ≠ 0 → |z| ≤ 2) →
    ∀ m, C (Copper.conv χ m f)
  mean {f} : C f → C (Copper.mean f)
  pan {f} : C f → C (Copper.pan f)
  thermal {y} : Hull.Good y → S.Wrap r.seat y → S.Foot e y →
    C (mark r e * backdrop r e y) →
    S.thermal r.seat (o.offset q) (J q d) y

/-- Classes and gilding. -/
structure Rack where
  wave : Tk → MI σ → Address s → Prof → Prop
  gilt (I : Address s) : Gilt r.snap I.wing I.lane

/-- Slot grammar laws. -/
structure Furnace (c : Rack r B) : Prop where
  borne {a e x} : (r.snap a).face e x → Borne (r.snap a) e x
  plain (I) : Plain r o I (c.gilt I)

  station {q d I} : Gate r B q d I →
    Station r o B J q d I (c.wave q d I) (c.gilt I)
  mask {q d e} : Gate r B q d (.mask e) →
    Mask r o B J S q d e (c.wave q d (.mask e))

  mono {q q' d I f} : Gate r B q d I → Gate r B q' d I → q ≤ q' →
    c.wave q d I f → c.wave q' d I f
  mul {q d d' I I' I'' f f'} : Gate r B q d I → Gate r B q d' I' →
    d + d' ∈ B.D → Merge I I' I'' →
    c.wave q d I f → c.wave q d' I' f' →
    c.wave q (d + d') I'' (f * f')
  mul_thermal {q q' d d' I f y} : Gate r B q' d' I →
    d + d' ∈ B.D → q < q' →
    S.thermal r.seat (o.offset q) (J q d) y →
    c.wave q' d' I f → c.wave q' (d + d') I (backdrop r I.wing y * f)

  seed {n : Nib s} {j q d p} : Gate r B q d n.address →
    n.Takes j → n.degree r.stamp j = d → r.Permitted o B.D p →
    c.wave q d n.address (Copper.seed r n j p)

/-- Hypotheses from a post grammar and its tile interface. -/
structure Input : Prop where
  scene : S = ⟨o.gear, fun b v => (r.snap (b,v)).stave, fun b v => o.mast (b,v)⟩
  sound : r.Sound o B
  post : B.At (Set.Iic r.seat.packet) J
  holds : B.Holds o.book J
  opened {q d f} : d ∈ B.D → J q d f → S.Opened (r.key.w 0) f
  tilt (q) {d} : d ∈ B.D → S.Tilt r.seat (r.key.w 0) (o.offset q) (J q d)

end Copper

open Copper in
class CopperTheory : Prop where
  furnace : ∀ [Zoom] {t : Tune} {σ β ρ : Type} [Finite ρ] {s : Staff}
    {r : Rig t σ β ρ s} {o B J S}, Input r o B J S → ∃ c, Furnace r o B J S c

namespace Copper.Input
export CopperTheory (furnace)
end Copper.Input

namespace Copper

/-! ## Licensing helpers -/

variable {r : Rig t σ β ρ s} {o : Setup t σ β ρ s} {B : Board t σ β ρ}
  {I I' I'' : Address s} {d d' : MI σ} {q : Ticket t.Color B.cap}

omit [Zoom] in
theorem Merge.wing_right (m : Merge I I' I'') : I'.wing = I.wing := by cases m <;> rfl

omit [Zoom] in
theorem Merge.wing (m : Merge I I' I'') : I''.wing = I.wing := by cases m <;> rfl

theorem On.face {a x} (h : On r I a x) : (r.snap a).face I.wing x := by
  cases I
  · exact h.1
  · exact h

theorem Merge.follow (m : Merge I I' I'') {a x} (h : On r I a x) :
    On r I' a x ∧ On r I'' a x := by
  cases m
  · exact ⟨h.face, h⟩
  · exact ⟨h, h⟩
  · exact ⟨h, h.face⟩

theorem License.mono (h : License r d I) (hd : d ≤ d') : License r d' I := by
  cases I
  · exact ⟨h.1, Rig.Heard.mono h.2 hd⟩
  · trivial

theorem License.add (h : License r d I) (h' : License r d' I') (m : Merge I I' I'') :
    License r (d + d') I'' := by
  cases m with
  | mask => exact h.mono le_self_add
  | hard _ _ hne => exact ⟨hne, Rig.Heard.add h.2 h'.2⟩
  | cancel => trivial

theorem Gate.eligible (gate : Gate r B q d I) (h : r.Sound o B) :
    I.Eligible o.mill.tests := by
  cases I
  · exact Rig.Heard.eligible gate.license.2 gate.license.1 (h.tests gate.degree) _
  · trivial

theorem Gate.mono (gate : Gate r B q d I) (hd' : d' ∈ B.D) (hd : d ≤ d') :
    Gate r B q d' I :=
  ⟨hd', gate.active, gate.license.mono hd⟩

theorem Gate.add (g : Gate r B q d I) (g' : Gate r B q d' I')
    (hd : d + d' ∈ B.D) (m : Merge I I' I'') :
    Gate r B q (d + d') I'' :=
  ⟨hd, m.wing.symm ▸ g.active, g.license.add g'.license m⟩

theorem License.nib {n : Nib s} {j} (h : n.Takes j) :
    License r (n.degree r.stamp j) n.address := by
  refine ⟨Label.Vertex.ne_zero ⟨_, _, ?_, rfl⟩, r.heard_nib _ h.1 _ (n.basis_le_degree _ _)⟩
  cases n.neg <;> decide

theorem License.count (h : r.Sound o B) {e i k} (l : License r d (.hard e i k))
    (hd : d ∈ B.D) :
    0 < B.count d (r.seat.wing e) :=
  lt_of_lt_of_le (Rig.Heard.positive l.2 l.1) (h.count hd e)

end Copper

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
