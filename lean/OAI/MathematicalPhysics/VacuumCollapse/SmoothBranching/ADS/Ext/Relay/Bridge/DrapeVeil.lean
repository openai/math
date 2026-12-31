module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Inputs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial

/-!
# Painting a bridge pencil

`Veil` gives just a few controls on the slab. `dress` uses them to
paint an individual wing; `build*` combines two such to a painted
deck.

* `L`: launch depth mask. `G`: endpoint mask along the ruling.
  Both at a requested level. See `Veil.Tests`. By nesting these
  masks in level we can control how we light up; their product
  `P` can turn illumination off monotonically on the way out.
* `dial`: stipulates *where* on a ruling the transport turns.
* The tags (our windowing of label space) need no other data; we
  just cut off longitude in an overlapping pair of windows,
  each narrower than one turn.

Here slab coordinates are as for `Bulb`. Use on all four tracks,
independent of crop. Both in raw and zoom.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc DSL Silo Stave Stage
open scoped Matrix

section

abbrev Q (A : Type) := Fin 4 → A

structure Veil (A : Type) where
  L : ℝ → Q A → A
  G : ℝ → Q A → A
  dial : Q A → A

def Veil.P {A : Type} [Mul A] (v : Veil A) (r : ℝ) (q : Q A) : A :=
  v.L r q * v.G r q

class Thimble (A : Type) where
  sig : A → A

instance : Thimble ℝ := ⟨Real.smoothTransition⟩

instance [Zoom] : Thimble K := ⟨K.smoothTransition⟩

open Thimble

section
variable {A : Type} [Field A] [Thimble A]

/-- Windows have center longitude at ±1.6. -/
def panel (j : Branch) (z : A) : A :=
  let x := z - if j = 0 then -(8 / 5) else 8 / 5
  sig (5 - 2 * x) * sig (5 + 2 * x)

def shutter (x : A) := sig (5 * x - 2)

def forward (x : A) := 1 - sig (10 * x - 13 / 2)

def backward (x : A) := sig (10 * x - 5 / 2)

variable [Hall.Scalar A]

def dress (spin : A) (e : Bool) (v : Veil A) (f : Bulb A) : Half A :=
  let q := dec spin e
  { f.half with
    win := { f.half.win with tag := fun j a => v.P 41.5 (q a) * panel j (q a 1) }
    ink a := v.P 41 (q a)
    light a := v.P 42.4 (q a)
    shine l := v.L 43 (q (l, 0))
    canvas a := v.P 42.6 (q a)
    hinge a := shutter (v.dial (q a))
    plus a := forward (v.dial (q a))
    minus a := backward (v.dial (q a))
    flag a := v.P 42 (q a)
    mark _ a := v.P 42.2 (q a)
    haze _ a := v.P 42 (q a) }

def deck (spin band : A) (v : Bool → Veil A) (f : Bool → Bulb A) : Deck A where
  half _ e := dress spin e (v e) (f e)
  band _ _ := band

end

variable [Request] [Design] [Forecast]

class Screen where
  raw : Print → Ledger ℝ → Track → Bool → Veil ℝ
  k [Zoom] : Hy Print → Ledger K → Track → Bool → Veil K

variable [Tube] [Screen] [Block]

def buildRaw (i : Track) (g : Stick) (p : Print) (l : Ledger ℝ) : Deck ℝ :=
  deck p.hall.s (p.hall.d ^ s 630) (Screen.raw p l i) (Tube.raw p l g)

def buildK [Zoom] (i : Track) (g : Stick) (p : Hy Print) (l : Ledger K) : Deck K :=
  let h := (shadowCard p).hall
  deck h.s (h.d ^ s 630) (Screen.k p l i) (Tube.fire p l g)

end

/-!
## Criteria for painting the bridge

* `Orbital`: geometry and locality statements we can already use
  on any of our lanterns when designing the paint.
* `Veil.Tests`: the criteria on the paint primitives we can test
  before building the wings. For symmetry we will use `Sym.Az`
  (time and angle, including the pure deck moves) and
  `Sym.Rev` (reversal).

-/

section
variable [Zoom]

/-- Reversing a slab label (moving also to the other wing). -/
def flipQ (q : Q K) := vec4 (-q 0) (-q 1) (q 2) (q 3)

/-- Reversing a point. -/
def flipX (x : Q K) := vec4 (-x 0) (-x 1) (x 2) (-x 3)

/-- Along a ruling. -/
def along (q : Q K) (u : K) := vec4 (q 0) (q 1) (q 2) u

variable [Request] [Design] [Forecast]

namespace Sym

structure Az (b : Brochure) (v w t z : K) : Prop where
  nom : Rotate.NomMatch (.az t z) Set.univ (b.nom v) (b.nom w)
  x (u r φ) : (b.ledger w).graze.x (u + t) r (φ + z) = (b.ledger v).graze.x u r φ
  ζ (u r φ) : (b.ledger w).graze.ζ (u + t) r (φ + z) = (b.ledger v).graze.ζ u r φ
  a (u φ) : (b.ledger w).graze.a (u + t) (φ + z) = (b.ledger v).graze.a u φ

structure Rev (b : Brochure) (v w : K) : Prop where
  nom : Rotate.NomMatch .rev Set.univ (b.nom v) (b.nom w)
  left : (b.ledger v).graze = .blank
  right : (b.ledger w).graze = .blank

end Sym

section
variable [Tube] [Block]

structure Follows (g : Stick) (b : Brochure) : Prop where
  speed {q} : q ∈ g.plate.slab 0 → ∀ e v,
    let f := bulb g b e v
    f.half.guide.heading (enc b.hall.s e q) =
      tangent b.hall.s (f.run q) (difZ f.run q (vec4 0 0 0 1))
  position {q} : q ∈ g.plate.slab 0 → ∀ e v,
    let f := bulb g b e v
    f.half.guide.Z (enc b.hall.s e q) = cart b.hall.s (f.run q)
  az {v w t z} : Sym.Az b v w t z → ∀ e, ∀ {q}, q ∈ g.plate.slab 0 →
    (bulb g b e w).run (shift t z q) = shift t z ((bulb g b e v).run q)
  rev {v w} : Sym.Rev b v w → ∀ e, ∀ {q}, q ∈ g.plate.slab 0 →
    (bulb g b (!e) w).run (flipQ q) = flipX ((bulb g b e v).run q)
  deck (v) {k} : IntK k → Sym.Az b v v 0 (k * (2 * K.pi))
  same (e v) {q r} : q ∈ g.plate.slab 0 → r ∈ g.plate.slab 0 →
    (cart b.hall.s ((bulb g b e v).run q) = cart b.hall.s ((bulb g b e v).run r) ↔
      ∃ k, IntK k ∧ r = shift 0 (k * (2 * K.pi)) q)
  facts {q} : q ∈ g.plate.slab 0 → ∀ e v,
    let f := (bulb g b e v).half
    let a := enc b.hall.s e q
    f.shot.head 0 a = f.guide.heading a ∧ f.shot.core a = f.guide.jac a ∧
    Geod.bil (f.guide.g (f.guide.Z a)) (f.guide.heading a) (f.guide.heading a) = 0
  meet {v e e' q q'} : q ∈ g.plate.slab 0 → q' ∈ g.plate.slab 0 →
    let f := bulb g b e v
    let f' := bulb g b e' v
    (g.plate ≠ .eq → 0 < Wing.sign e * f.run q 3 ∧ 0 < Wing.sign e' * f'.run q' 3) →
    cart b.hall.s (f.run q) = cart b.hall.s (f'.run q') →
    (Wing.sign e : K) • f.half.guide.heading (enc b.hall.s e q) =
      (Wing.sign e' : K) • f'.half.guide.heading (enc b.hall.s e' q')

structure Repeats (g : Stick) (b c : Brochure) : Prop where
  twin {e v w l} : Lantern.yaw g b e v l = Lantern.yaw g c e w l →
    (bulb g b e v).half.bare.Twin (bulb g c e w).half.bare l
  run {e v w q} : q ∈ g.plate.slab 0 →
    Lantern.yaw g b e v =ᶠ[nhdsZ (enc b.hall.s e q).1] Lantern.yaw g c e w →
    (∀ u ∈ Set.uIcc 0 (q 3),
      let x := cart b.hall.s ((bulb g b e v).run (along q u))
      b.nom v =ᶠ[nhdsZ x] c.nom w) →
    (bulb g b e v).run q = (bulb g c e w).run q

variable [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar]

structure Orbital (p : Province) (g : Stick) : Prop where
  follows {a : Stagebill} : a.OK p → Follows g a.b
  repeats {a a' : Stagebill} : a.OK p → a'.OK p → a.b.toTicket = a'.b.toTicket →
    Repeats g a.b a'.b

end

/-! ## Paint tests -/

def veil [Screen] (i : Track) (b : Brochure) (e : Bool) (v : K) : Veil K :=
  Screen.k b.print (b.ledger v) i e

namespace Veil

abbrev levels : Set ℝ := Set.Icc 41 44

structure Render (v : Veil K) (w : Hy (Veil ℝ)) : Prop where
  L {r} : r ∈ levels → Models (v.L r) (w.L r)
  G {r} : r ∈ levels → Models (v.G r) (w.G r)
  dial : Models v.dial w.dial

structure Wide (h : ℝ) (v : K → Veil K) : Prop where
  L {r} : r ∈ levels → UniformZ h (fun z : K × Q K => (v z.1).L r z.2)
  G {r} : r ∈ levels → UniformZ h (fun z : K × Q K => (v z.1).G r z.2)
  dial : UniformZ h (fun z : K × Q K => (v z.1).dial z.2)

structure Match (v w : Veil K) (q q' : Q K) : Prop where
  L {r} : r ∈ levels → w.L r q' = v.L r q
  P {r} : r ∈ levels → w.P r q' = v.P r q
  dial : w.dial q' = v.dial q

structure Mask (m : ℝ → Q K → K) : Prop where
  bound {r} : r ∈ levels → ∀ q, m r q ∈ Set.Icc 0 1
  nested {r r' q} : r ∈ levels → r' ∈ levels → r + 0.1 ≤ r' → 0 < m r' q → m r q = 1

structure Good (p : Plate) (e : Bool) (f : Bulb K) (v : Veil K) : Prop where
  L : Mask v.L
  G : Mask v.G
  dial (q) : v.dial q ∈ Set.Icc 0 1
  mono (q) : Monotone (fun u => v.dial (along q u))
  label {r} : r ∈ levels → ∀ q u, v.L r (along q u) = v.L r q
  slab {r q} : r ∈ levels → 0 < v.P r q → q ∈ p.slab 0.001
  wing {r q} : r ∈ levels → 0 < v.P r q → p ≠ .eq →
    0.01 ≤ Wing.sign e * f.run q 3
  stretch {r} : r ∈ levels → ∀ q, ∀ u ∈ Set.uIcc 0 (q 3), v.P r q ≤ v.P r (along q u)
  switch {q} : 0 < v.L 43 q →
    ∃ u u', v.P 42.6 (along q u) = 1 ∧ v.P 42.6 (along q u') = 1 ∧
            v.dial (along q u) = 0 ∧ v.dial (along q u') = 1

variable [Tube] [Screen]

structure Year (i : Track) (g : Stick) (b : Brochure) (h : ℝ) : Prop where
  good (e v) : Good g.plate e (bulb g b e v) (veil i b e v)
  wide (e) : Wide h (veil i b e)
  render {v} {l : Hy (Ledger ℝ)} : (b.ledger v).Link l →
    ∀ e, Render (veil i b e v) (Screen.raw b.print l i e)
  opposite : g.plate = .eq → ∀ {r}, r ∈ levels → ∀ e v q,
    (veil i b (!e) v).P r (back q) = (veil i b e v).P r q
  az {v w t z} : Sym.Az b v w t z → ∀ e q,
    Match (veil i b e v) (veil i b e w) q (shift t z q)
  rev {v w} : Sym.Rev b v w → ∀ e q,
    Match (veil i b e v) (veil i b (!e) w) q (flipQ q)

variable [Block] [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar]

def fee (a : Stagebill) : ℝ :=
  10 ^ 38 * (Lantern.cost a + a.b.slip.fee.deep)

structure Tests (p : Province) (i : Track) (g : Stick) : Prop where
  year {a : Stagebill} : a.OK p → Year i g a.b (fee a)
  gate {n : Ensemble} : n.OK p → n.pair → ∀ e v q,
    0 < (veil i n.z.b e v).P 42.4 q → (veil i n.y.b e v).G 42.2 q = 1

end Veil

end

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
  [Grain] [Tube] [Rider]

class OrbitalTheory : Prop where
  orbital [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Stick} :
    p.OK → Lantern.Tests p g → Orbital p g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
