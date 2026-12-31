module

public import Mathlib.Tactic.IrreducibleDef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Bell.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.BellWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.CatalystTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Day
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Core

/-!
# The phases of a day

The profile dictionaries (`stagePrism` etc.) used to carry out
the implicit solution of the high-frequency part of the equations.

In the activation scheme there are different stages of unpacking
the slot library: active groups, monochromatic sidelights from the
next (pending) library, contributions due to prepayment for
not-yet-active groups, and facilities to operate on a single slot
and its harmonics. Accordingly there are a number of dictionaries,
sharing underlying ray geometry, with variations on the available
angle coordinates and on which phases are included as ink.

The present file defines them, as well as phases and data
(`chordNote` etc.) provided by such dictionaries.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section
noncomputable section

open ZoomCalc
open Profile

variable [Zoom] {I I₀ : Type} [Reps I I₀]

namespace WSlot

/-- Group index as a finite index. -/
def act (m : WSlot K) : Act :=
  if h : m.index < nAct then ⟨m.index,h⟩ else ⟨0,nAct_pos⟩

theorem act_val {m : WSlot K} (h : m.index < nAct) : m.act.val = m.index := by
  rw [act, dite_eq_left h]

def plane (m : WSlot K) (s : Bool) : Plane :=
  (s, color m.chord)

/-- The pair of carrier coordinates. -/
def pair (m : WSlot K) (v : Palm) : Fin 2 → K :=
  fun i => v (m.act,i)

/-- The corresponding leaf coordinate. -/
def soloKey (m : WSlot K) (i : Fin 3) (v : Palm) : K :=
  Bell.charge i ⬝ᵥ m.pair v

end WSlot

namespace Bell

/-- A vector pairing to 1 with the charge, for applying an
extra shift when just one leaf is active. -/
def dualCharge (i : Fin 3) : Fin 2 → K :=
  if i = 0 then Pi.single 0 1 else if i = 1 then Pi.single 1 1 else Pi.single 0 (-1)

/-- Liftable and constant along plots (e.g. for slot/label choices). -/
structure Discrete (P : Pad I) {B B₀ : Type} [Reps B B₀] (f : I → B) : Prop where
  lifts : LiftsOn f P.s
  rigid ⦃g⦄ : P.Path g → ∀ t ∈ delta, f (g t) = f (g 0)

end Bell

namespace Day

open Bell

variable (d : Day)

/-! ## Playing options -/

/-- Admissible choice of concert, and of data for the
solo slot or guest label. -/
structure Valid (c : Concert) (l : Label K) : Prop where
  ok : c.Ok
  guest : c.guest = true → l ∈ (d.soon.labels d.booth.beats).set
  solo : c.isSolo = true → l.slot ∈ (d.now.slots d.booth.beats).set

/-- An admissible family of choices. -/
structure Visible (c : Concert) (P : Pad I) (l : I → Label K) : Prop where
  ok : c.Ok
  valid : ∀ i ∈ P.s, d.Valid c (l i)
  discrete : Discrete P l

/-! ## Permissions -/

open Classical in
omit [Zoom] in
irreducible_def tagPair : (WSlot K → K) × (K → WSlot K) :=
  if h : Nonempty (Catalyst.Badge (d.now.slots d.booth.beats).set (-(1 * (200*σG))))
  then (h.some.tag, h.some.read) else (0,0)

/-- Positive integer marker. -/
def tag : WSlot K → K := d.tagPair.1

def readTag : K → WSlot K := d.tagPair.2

/-- Working-phase window. -/
def playing (s : Bool) (j : K) (x : KV 4) : Prop :=
  d.booth.Opal j 0.45 (d.pencil.q s x)

/-- The lit apertures consist of the windows of the given color.
Solo concerts restrict this to their own chord. -/
def lamps (c : Concert) (l : Label K) (p : Plane) : Set (KV 4) :=
  {x | ∃ j ∈ d.booth.ringZ, p.2 = color j ∧
    d.playing p.1 j x ∧ (c.isSolo = true → j = l.slot.chord)}

/-- Aperture for the visitor angle. -/
def welcome (c : Concert) (l : Label K) (s : Bool) : Set (KV 4) :=
  {x | c.guest = true ∧ d.playing s l.slot.chord x}

/-- A clock mask grants access to the hand angles for that slot. -/
def keyMask (c : Concert) (l : Label K) (p : Plane) (a : K) : Set K :=
  {t | ∃ m ∈ (d.now.slots d.booth.beats).set,
    d.tag m = a ∧ p.2 = color m.chord ∧ c.Active l m ∧
    (c.broad = true ∨ m.Near 1 t)}

/-- Locked directions of the hand at this marker.
Dependence is only through the group's pair of coordinates; at
protected slots only through a single leaf coordinate. -/
def keyLocks (c : Concert) (a : K) : Set Palm :=
  let m := d.readTag a
  match c.shelter m with
  | none => {v | m.pair v = 0}
  | some i => {v | m.soloKey i v = 0}

/-! ## Phases -/

/-- Monochromatic phase of a label of the present library. -/
def currentPhase (l : Label K) (s : Bool) : KV 4 → K :=
  mono d.g d.pencil s d.booth.toTicks d.now 1 l

/-- Monochromatic phase of a guest from the pending library.
The phase for the visitor angle. -/
def guestPhase (l : Label K) (s : Bool) : KV 4 → K :=
  mono d.g d.pencil s d.booth.toTicks d.soon HG l

def clockPhase (p : Plane) (x : KV 4) : K :=
  clockHz 1 p.2 * d.booth.u (d.pencil.q p.1 x)

/-- Principal part for the hand, including wall slant. The triad of
these sums to zero. -/
def cipher (m : WSlot K) (i : Fin 3) (u : K) (y : KV 3) : K :=
  d.now.hz 1 m i * leanU 1 m.ell u y + incline d.now 1 m i ⬝ᵥ y

/-- Advance needed by a protected leaf at a fine rate: launch phase
(if first leaf), and diffraction. -/
def cipherShift (m : WSlot K) (i : Fin 3) (u : K) (y : KV 3)
    (D : KMat 3 3) : K :=
  (if i = 0 then m.launchPhase 1 (leanU 1 m.ell u y) y else 0) +
    soloDiff d.now 1 m i D

def cipherPair (c : Concert) (m : WSlot K) (u : K) (y : KV 3)
    (D : KMat 3 3) : Fin 2 → K :=
  (fun i => d.cipher m i.castSucc u y) +
  match c.shelter m with
  | none => 0
  | some i => d.cipherShift m i u y D • dualCharge i

/-- Ink. We can assign the very same pair in all groups, since
its value outside the permitted digit pair is unused. -/
def mural (c : Concert) (s : Bool) (m : WSlot K) (x : KV 4) : Palm :=
  fun i => d.cipherPair c m (d.booth.u (d.pencil.q s x))
    (d.pencil.y s x) (lens d.g d.pencil s x) i.2

/-- Paint. Interpolate in the clock by protectors. For
broad solos we keep this constant in the clock. -/
def muralPaint (c : Concert) (l : Label K) (s : Bool) (t : K) (x : KV 4) : Palm :=
  if c.broad then d.mural c s l.slot x else
  ∫ᶻ m, Catalyst.protector 1 (t - m.mark 1) • d.mural c s m x
    ∂(d.now.slots d.booth.beats)

/-! ## Dictionaries -/

/-- Prism for spacetime (either the bulk or the wall collar). -/
def stagePrism (c : Concert) (l : Label K) : Profile.Prism (KV 4) where
  lit := d.lamps c l
  hosting := d.welcome c l
  mask := d.keyMask c l
  locks _ := d.keyLocks c
  C := d.clockPhase
  Ψ := if c.guest then d.guestPhase l else 0
  ink p a := d.mural c p.1 (d.readTag a)
  paint p := d.muralPaint c l p.1

/-- On the wall, with only the plus angle leg in use. -/
def wallPrism (c : Concert) (l : Label K) : Profile.Prism (KV 4) :=
  (d.stagePrism c l).wall atWall

/-- For optics. -/
def optPrism (c : Concert) (l : Label K) : Profile.Prism (TS K) :=
  (d.stagePrism c l).pull d.booth.seat

/-- Spacetime vector field used for gauge fixing, chosen per frequency
sector to reliably test the wave covector.

* Unequal layers: use the given transversal, since one frequency
  dominates.
* Equal layers (both non-low): the ray of leg minus tests the
  plus-leg phase, with no cancellation to leading order.
* Unused at both layers low. -/
def stem (s : Signal) : KV 4 → KV 4 :=
  if s true = s false then d.pencil.ray d.g false else d.booth.T

/-! ## Wall inputs

Here we give the positively oriented complex waves,
to which one may add a constant phase and take twice the real part.
-/

/-- The hand angle. -/
def pulse (m : WSlot K) (i : Fin 3) : Ang →ₗ[K] K where
  toFun θ := m.soloKey i (key (m.plane true) θ + d.tag m • tagAng (m.plane true) θ)
  map_add' θ ρ := by
    rw [map_add, map_add, smul_add, add_add_add_comm]
    apply dotProduct_add
  map_smul' a θ := by
    rw [map_smul, map_smul, smul_comm (d.tag m), ← smul_add]
    apply dotProduct_smul

theorem pulse_apply (m : WSlot K) (i : Fin 3) (θ) :
    d.pulse m i θ =
      m.soloKey i (key (m.plane true) θ + d.tag m • tagAng (m.plane true) θ) := rfl

/-- Angle for a clock harmonic. -/
def strike (l : Label K) : Ang →ₗ[K] K :=
  d.pulse l.slot l.leaf + l.clock • clk (l.slot.plane true)

theorem strike_apply (l : Label K) (θ) :
    d.strike l θ = d.pulse l.slot l.leaf θ + l.clock * clk (l.slot.plane true) θ := rfl

/-- Input from an active slot leaf (current library). -/
def chordNote (m : WSlot K) (i : Fin 3) (θ : Ang) (x : KV 4) : Potential KC :=
  let u := d.booth.u (d.booth.qWall (atWall x))
  let y := d.booth.yWall (atWall x)
  let shape := mask 1 (clk (m.plane true) θ + m.slotClock 1 u y - m.mark 1)
  let value := KC.I * (d.now.strength 1 d.k m i : KC) *
    KC.wave (d.pulse m i θ + d.now.phase 1 m i u y) * (shape : KC)
  (0, value • Tint.wash (d.booth.silk m i (atWall x)))

/-- A monochromatic input. In summing to the full note
this gets multiplied by the constant phase from offsetting the mask. -/
def chordPart (l : Label K) (θ : Ang) (x : KV 4) : Potential KC :=
  KC.wave (d.strike l θ) • d.booth.wavelet d.now 1 d.k l (atWall x)

/-- Same with normalization: omit mask Fourier coefficient,
stake and amplitude but keep `i α²`. -/
def chordRaw (l : Label K) (θ : Ang) (x : KV 4) : Potential KC :=
  let value := KC.I * (d.now.alpha 1 l.slot : KC)^2 *
    KC.wave (d.strike l θ + d.booth.wallPhase d.now 1 l (atWall x))
  (0, value • Tint.wash (d.booth.silk l.slot l.leaf (atWall x)))

/-- A guest input. -/
def guestNote (l : Label K) (θ : Ang) (x : KV 4) : Potential KC :=
  KC.wave (visitor true θ) • d.booth.wavelet d.soon HG d.height l (atWall x)

end Day

/-! ## Basic properties -/

variable {J J₀ : Type} [Reps J J₀] {P : Pad I} {Q : Pad J}

namespace Bell.Discrete

variable {f : I → J}

theorem const (j : J) : Discrete P (fun _ => j) :=
  ⟨.const _, fun _ _ _ _ => rfl⟩

theorem loose {s : Set I} (h : LiftsOn f s) : Discrete (.loose s) f :=
  ⟨h, fun _ hg _ ht => congrArg f (hg.plot _ ht)⟩

theorem id {s : Set I} : Discrete (.loose s) (fun x => x) :=
  loose .id

theorem map (h : Discrete P f) (m : Set.MapsTo f P.s Q.s) : P.Map Q f :=
  ⟨h.lifts, fun hg =>
    (Pad.Path.const (m hg.zero)).congr (fun _ ht => (h.rigid hg _ ht).symm)⟩

variable {B B₀ : Type} [Reps B B₀]

theorem reindex {f : I → B} (h : Discrete P f) {j} (k : Q.Map P j) :
    Discrete Q (fun x => f (j x)) :=
  ⟨h.lifts.comp k.lift k.maps, fun _ hg => h.rigid (k.path hg)⟩

theorem post (h : Discrete P f) {g : J → B} {s}
    (k : LiftsOn g s) (m : Set.MapsTo f P.s s) :
    Discrete P (fun x => g (f x)) :=
  (loose k).reindex (h.map m)

theorem pair (h : Discrete P f) {g : I → B} (k : Discrete P g) :
    Discrete P (fun i => (f i, g i)) :=
  ⟨h.lifts.pair k.lifts, fun _ hg _ ht => Prod.ext (h.rigid hg _ ht) (k.rigid hg _ ht)⟩

theorem fst {f : I → J × B} (h : Discrete P f) :
    Discrete P (fun i => (f i).1) :=
  ⟨h.lifts.fst, fun _ hg _ ht => congrArg Prod.fst (h.rigid hg _ ht)⟩

theorem snd {f : I → J × B} (h : Discrete P f) :
    Discrete P (fun i => (f i).2) :=
  ⟨h.lifts.snd, fun _ hg _ ht => congrArg Prod.snd (h.rigid hg _ ht)⟩

theorem fringe [Arcs J] [Prices J] (h : Discrete P f) {p}
    (k : ∀ i ∈ P.s, Price p (f i)) : Fringe P p f :=
  ⟨h.lifts, k _, fun hg => (Arc.const _).congr (fun _ ht => (h.rigid hg _ ht).symm)⟩

end Bell.Discrete

namespace Day

open Bell

variable {d : Day} {c : Concert}

theorem Valid.visible {l} (h : d.Valid c l) : d.Visible c P (fun _ => l) :=
  ⟨h.ok, fun _ _ => h, .const _⟩

theorem Visible.reindex {l} (h : d.Visible c P l) {j} (k : Q.Map P j) :
    d.Visible c Q (fun x => l (j x)) :=
  ⟨h.ok, fun _ hx => h.valid _ (k.maps hx), h.discrete.reindex k⟩

end Day

namespace Bell.Concert
open scoped RealArith

variable {c : Concert}

omit [Zoom] in
theorem Ok.rate (h : c.Ok) : c.rate ∈ Set.Icc σG (3 * σG) := by
  cases c with
  | top _ | solo _ =>
    exact ⟨show σG ≤ 3 * σG by rarith, le_rfl⟩
  | fine n _ _ =>
    obtain ⟨a,b⟩ := pace_bounds h.1
    exact ⟨a, b.trans (by rarith)⟩

theorem same_active {l r : Label K} (hs : c.isSolo = true → l.slot = r.slot) :
    c.Active l = c.Active r := by
  cases c with
  | solo _ => funext; rw [Active, Active]; simp only [Admit, hs rfl]
  | top _ | fine _ _ _ => rfl

end Bell.Concert

namespace Day

open Bell

variable (d : Day) {c : Concert}

/-- Irrelevance of unused label data. -/
theorem stagePrism_congr {l r : Label K}
    (hg : c.guest = true → l = r)
    (hs : c.isSolo = true → l.slot = r.slot) :
    d.stagePrism c l = d.stagePrism c r := by
  by_cases h : c.guest = true
  · rw [hg h]
  unfold stagePrism
  have ew : d.welcome c l = d.welcome c r := by funext; rw [welcome, welcome]; simp [h]
  have em : d.keyMask c l = d.keyMask c r := by
    funext; rw [keyMask, keyMask, Concert.same_active hs]
  rw [ite_eq_right h, ite_eq_right h, ew, em]
  have el : d.lamps c l = d.lamps c r := by
    funext; rw [lamps, lamps]
    by_cases he : c.isSolo = true
    · rw [hs he]
    · simp [he]
  have ep : d.muralPaint c l = d.muralPaint c r := by
    funext s t x; rw [muralPaint, muralPaint]
    by_cases hb : c.broad = true
    · rw [hs (by cases c <;> first | rfl | contradiction)]
    · rw [ite_eq_right hb, ite_eq_right hb]
  rw [el, ep]

end Day

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
