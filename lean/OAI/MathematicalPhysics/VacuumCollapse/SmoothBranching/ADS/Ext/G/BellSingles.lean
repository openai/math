module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.BellUI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorWheel

/-!
# Monochromatic phases

Outside the angle-profile solver we too need monochromatic waves:
in particular to compare the old pending phases to the phases
to be used today. This file specifies results about them.

The tests use a window generously larger than necessary. We provide
all tests on any smaller support (for `Leading`, use `solo`).
For clarity we leave support-shape conditions (`Curtain`, `Wick`
etc.) to particular uses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section

noncomputable section

open ZoomCalc AxK
open scoped Matrix

variable [Zoom] {I I₀ : Type} [Reps I I₀]

namespace Bell

/-- Choose the phase (true) or its negative. -/
def signed (o : Bool) (t : K) : K := bif o then t else -t

/-- Ordinary derivative as a vector. -/
def row (f : KV 4 → K) (x : KV 4) : KV 4 :=
  fun j => difZ f x (Pi.single j 1)

/-- A regular field: price zero including the gradient, and
Lipschitz on discs. -/
structure Velvet (S : Set (KV 4)) {A A₀ : Type}
    [AddCommGroup A] [Module K A] [Arcs A] [Prices A] [Reps A A₀]
    (f : KV 4 → A) : Prop where
  soft : Fringe (Mesh.disc σG S).pad 0 f
  slope (v) : Price 0 v → Fringe (Mesh.disc σG S).pad 0 (fun x => difZ f x v)
  hol {x} : x ∈ S → Hol f (disc σG x)
  map {r} : σG ≤ r → ∀ {x}, x ∈ S → Set.MapsTo f (disc r x) (disc r (f x))

end Bell

namespace Day

open Bell

variable (d : Day)

abbrev soloIce : Mesh (KV 4) := Mesh.disc σG (d.booth.Ice d.ret)

abbrev soloReel : Mesh (TS K) := Mesh.disc σG (d.booth.Reel d.ret)

def listening (s : Bool) (j : K) (x : KV 4) : Prop :=
  d.booth.Opal j 0.95 (d.pencil.q s x)

abbrev through (p : Pencil K) (s : Bool) (x : KV 4) : K :=
  d.booth.u (p.q s x)

/-- Basic ingredients. Here p may be a tilted pencil. -/
structure Cushion (p : Pencil K) (s : Bool) : Prop where
  lens_soft : Velvet (d.booth.Ice d.ret) (lens d.g p s)
  U_soft : Velvet (d.booth.Ice d.ret) (d.through p s)
  y_soft : Velvet (d.booth.Ice d.ret) (p.y s)

  lens_period : Tiles d.booth.trueSpace (lens d.g p s)
  U_period : Tiles d.booth.trueSpace (d.through p s)
  y_period : Tiles d.booth.trueSpace (p.y s)

  lens_wall {x} : z x = 0 → lens d.g p s x = 0
  y_wall {x} : z x = 0 → p.y s x = d.booth.yWall x

  opal (j a) (x) : d.booth.Opal j a (p.q s x) ↔ d.booth.Opal j a (d.pencil.q s x)
  listen {j x} : IntK j → d.listening s j x → d.booth.Close d.ret (p.q s x)

  ruling {x} : x ∈ d.booth.Ice d.ret → d.booth.Close d.ret (p.q s x) →
    difZ (lens d.g p s) x (p.ray d.g s x) = (-1/2 : K) • transverse d.g p s x
  row_U {x} : x ∈ d.booth.Ice d.ret → d.booth.Close d.ret (p.q s x) →
    row (d.through p s) x = p.dq s x

structure Plump : Prop where
  cushion (t : Tilt) (s : Bool) : d.Cushion (d.fleet.pen t) s
  q_tilt (t : Tilt) (s : Bool) {x} : z x = 0 →
    (d.fleet.pen t).q s x = d.booth.qWall x + t.amount (d.booth.yWall x)
  q_wall (s : Bool) {x} : z x = 0 → d.pencil.q s x = d.booth.qWall x

/-! ## Tests

`Carol` is for one phase (one orientation), on both legs.
`Canon` in the profile application has related tests.
-/

abbrev soloG (x : KV 4) := (d.g x)⁻¹

abbrev soloV := d.booth.arrow d.g d.seed.a d.seed.hi

structure Carol (P : Pad I) (live : Set I) (j : I → K) (t : Tilt)
    (φ : Bool → I → KV 4 → K) (μ : I → K) : Prop where
  solo {D : Mono.Desk I (KV 4)} (s) :
    D.P ≤ P → D.Reg ⊆ live → D.M ≤ d.soloIce →
    (D.On fun i => d.listening s (j i)) →
    ∃ θ Δ, Mono.Pure D (fun _ => d.soloG) (φ s) μ θ Δ ∧
      Mono.Slice D θ (fun _ => d.booth.T) ∧
      D.On (fun i x => Price 0.010 (θ i x - (d.fleet.pen t).dq s x))

  bounce {D : Mono.Desk I (KV 4)} :
    D.P ≤ P → D.Reg ⊆ live → D.M ≤ d.soloIce →
    (∀ s, D.On fun i => d.listening s (j i)) →
    ∃ θ Δ, Mono.Bounce D (fun _ => d.soloG) φ μ θ Δ
  optical {D : Mono.Desk I (TS K)} (s) :
    D.P ≤ P → D.Reg ⊆ live → D.M ≤ d.soloReel →
    (D.On fun i x => d.listening s (j i) (d.booth.seat x)) →
    ∃ δ, Mono.Optical D (fun _ => d.soloV) (fun i x => φ s i (d.booth.seat x)) μ δ

/-- Two phases added, one for each leg.
In this file only used when they belong to the same chord.
The slice is given by the ray for leg minus. -/
def Duet (P : Pad I) (live : Set I) (j : I → K)
    (φ : I → KV 4 → K) (μ ρ : I → K) : Prop :=
  ∀ {D : Mono.Desk I (KV 4)},
    D.P ≤ P → D.Reg ⊆ live → D.M ≤ d.soloIce →
    (∀ s, D.On fun i => d.listening s (j i)) →
    ∃ θ Δ, Mono.Mixed D (fun _ => d.soloG) φ μ θ ρ Δ ∧
      Mono.Slice D θ (fun _ => d.pencil.ray d.g false)

/-! ## Phases for labels -/

abbrev currentμ (l : Label K) := (2*K.pi * d.now.labelHz 1 l)⁻¹

/-- Current or guest. -/
structure Soloist (c : Catalyst K) (r : ℝ) (φ : Label K → Bool → KV 4 → K) : Prop where
  wall (l s) {x} : z x = 0 → φ l s x = d.booth.wallPhase c r l x
  period (l s) : Tiles d.booth.trueSpace (φ l s)
  fringe {J J₀ : Type} [Reps J J₀] {P : Pad J} {l : J → Label K} :
    Discrete P l → Set.MapsTo l P.s (c.labels d.booth.beats).set →
    ∀ s, Fringe (P.prod d.soloIce.pad) (-1.002*r) (fun t => φ (l t.1) s t.2)
  phase {l} (s) : l ∈ (c.labels d.booth.beats).set →
    ∀ x ∈ d.booth.Ice d.ret, d.listening s l.slot.chord x →
      let k := row (φ l s) x
      Price (-0.70*r) (k - c.labelHz r l • d.pencil.dq s x, k ⬝ᵥ (d.soloG x *ᵥ k))

/-- Phase from the solo prism, for the mode given by a leaf and clock harmonic. -/
def soloChime (l : Label K) (s : Bool) (x : KV 4) : K :=
  l.slot.soloKey l.leaf (d.mural (.solo true) s l.slot x) +
    l.clock * d.clockPhase (l.slot.plane s) x

structure Singles : Prop where
  current : d.Soloist d.now 1 d.currentPhase
  guest : d.Soloist d.soon HG d.guestPhase
  carol {J J₀ : Type} [Reps J J₀] {P : Pad J} {l : J → Label K} :
    Discrete P l → Set.MapsTo l P.s (d.now.labels d.booth.beats).set →
    ∀ o, d.Carol P Set.univ (fun i => (l i).slot.chord) Tilt.flat
      (fun s i x => signed o (d.currentPhase (l i) s x))
      (fun i => signed o (d.currentμ (l i)))

  duet {J J₀ : Type} [Reps J J₀] {P : Pad J} {l : J → Label K} :
    Discrete P l → Set.MapsTo l P.s (d.now.labels d.booth.beats).set →
    ∀ o n, d.Duet P Set.univ (fun i => (l i).slot.chord)
      (fun i x => signed o (d.currentPhase (l i) true x) + signed n (d.currentPhase (l i) false x))
      (fun i => signed o (d.currentμ (l i)))
      (fun i => signed n (d.currentμ (l i)))
  solo {J J₀ : Type} [Reps J J₀] {P : Pad J} {l : J → Label K} :
    Discrete P l → Set.MapsTo l P.s (d.now.labels d.booth.beats).set →
    ∀ s, Fringe (P.prod (Mesh.disc (3*σG) (d.booth.Ice d.ret)).pad) 0
      (fun t => KC.wave (d.currentPhase (l t.1) s t.2 - d.soloChime (l t.1) s t.2))

end Day

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
