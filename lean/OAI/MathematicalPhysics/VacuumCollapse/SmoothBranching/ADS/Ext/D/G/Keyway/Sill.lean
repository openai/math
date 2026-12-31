module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet

/-!
# Sills

Geometry of a color through an active stance. `Cabin` will be used on
long colors: in the resulting domain we do physical transactions. A
smaller set of launches are **inked**: marker and metric edits are
confined to those. A **drop** is an inked point at which we also have
the probe width appropriate to newly generating a chirp. On any color
we also use these drops for optical transactions.

`Trail` is the active sample motion. The motion statements include
propagation toward the cabin center, with good depth; this allows
taking primitives along the chords.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Head Geo DSL Lyre Grade Grade.Therapy
open scoped Matrix

section

variable [Request] [Design] [Forecast] [Zoom] [Camera] [Flute] [E.Size]

variable {i : Issue} {o : Clinic i} {t : Order o}

namespace Wallet

variable (w : Wallet t)

/-- Radius of rooms for probe purposes. -/
abbrev room (y : Slip) := y.f * db y.page * c 6

abbrev coil (_ : Wallet t) := Wx.chord i.y i.concert i.reel t.h
abbrev wing := w.y.b.wing t.h
abbrev chart := w.wing.chart
abbrev warp := w.wing.warp
abbrev pos := w.chart.pos
abbrev depth (a) := i.h.level (w.pos a)
abbrev J := w.y.b.jac t.h
abbrev dia (_ : Wallet t) := second i (exhibit i)
abbrev edge := w.y.skin.edge t.h

abbrev Trail := Wx.Sample i.y w.coil (Wx.activeGauge i.y t.band)

abbrev Slipstream := Wx.Slipstream w.coil (Wx.activeGauge i.y t.band)

/-- Companion scopes for cartesian motion. -/
abbrev breeze (_ : Wallet t) (d : ℝ) :=
  Wx.activeScope i.y ((exhibit i).down d) t.band

/-- Position of a witness at this shot (before focusing). -/
abbrev Pane (a) := Attached w.wing a ∧ w.pos a ∈ w.y.skin.shutter

abbrev painted (l) := Fuzzy 0.95 (w.wing.shine l)

structure Inked (l : Launch K) : Prop extends Wx.Crown w.coil (K.real t.d.r) l where
  full : Fuzzy 1 (w.wing.shine l)
  admit : admits i t.d.a (w.pos (l,0))

structure Drop (a : Coord K) : Prop where
  pane : w.Pane a
  inked : w.Inked a.1
  hall : w.pos a ∈ hall i
  lit : w.pos a ∈ lit i (exhibit i) t.d.t t.band

/-- For the long colors. -/
structure Cabin (a : Coord K) : Prop where
  pane : w.Pane a
  painted : w.painted a.1
  floor : Fuzzy (2*w.dia) (w.depth a)

abbrev high (a) := Fuzzy (3*w.dia) (w.depth a)

def gleam (l) := K.smoothTransition (40 * w.wing.shine l - 38)

def fade (a) := w.gleam a.1 * K.smoothTransition (10 * w.wing.canvas a - 9)

def curtain (a) := K.smoothTransition ((w.depth a - 2*w.dia) / (0.5*w.dia))

structure Partners (φ : Rotate.Iso) (l k : Launch K) : Prop where
  drop (s) : w.Drop (l,s) ↔ w.Drop (k,s)
  cabin (s) : w.Cabin (l,s) ↔ w.Cabin (k,s)
  pane (s) : w.Pane (l,s) ↔ w.Pane (k,s)
  shine : w.wing.shine l = w.wing.shine k
  inked : w.Inked l ↔ w.Inked k
  slope {s} : w.Pane (l,s) → w.warp.slope (l,s) = w.warp.slope (k,s)
  g (v) : w.warp.g (l,v) = w.warp.g (k,v)
  leg (v) : w.wing.leg (l,v) = w.wing.leg (k,v)
  pos {s} : w.Pane (l,s) → w.pos (k,s) = φ.pos (w.pos (l,s))
  jac {s} : w.Pane (l,s) → w.J (k,s) = φ.m * w.J (l,s)
  depth {s} : w.Pane (l,s) → w.depth (l,s) = w.depth (k,s)
  pol {s} : w.Pane (l,s) → w.wing.pol 0 (l,s) = w.wing.pol 0 (k,s)
  w0 {s} : w.Pane (l,s) → w.wing.w 0 (l,s) = w.wing.w 0 (k,s)

/-- Common allowances for any hue. -/
abbrev SleeveHere (_ : Wallet t) :=
  Sleeve i (exhibit i) t.d.t t.d.r t.d.a t.band t.d.k

structure Flare (a : Coord K) : Prop where
  tint : w.y.tint t.h a = 1
  depth : 0 < w.depth a
  through : w.pos a ∈ hall i
  bed : Wx.Bed i.y w.coil t.band (K.real t.d.r) a.1 (w.warp.slope a)
  fade : w.fade a = 1
  seed (σ) : w.Trail (fun _ => σ) (fun _ => a)

structure Staying (A : K → Sky) (a : K → Coord K) : Prop where
  all {v} : v ∈ delta → w.Drop (a v)
  trip : Wx.Trip i.ann (w.breeze t.d.t) A (w.pos ∘ a)
  nudge {b} : Arc b → (∀ v ∈ delta, b v ∈ disc (room i.y) (a v)) → w.Trail A b

structure Rails : Prop where
  traction : Wx.Traction i.y w.coil t.band
  staging : Wx.Staging i.y i.concert i.reel
  halo : w.y.patch t.h ⊆ {x | Campaign.halo i x}
  closed : WideZ (w.y.patch t.h)
  taper {a} : w.Pane a → w.pos a ∈ hall i → w.y.kit.cut (w.pos a) = 1
  flare {a} : w.Drop a → w.Flare a
  hot {a} : w.Pane a → w.Inked a.1 → w.pos a ∈ t.region
  glaze {a} : w.Pane a → w.Inked a.1 → w.pos a ∈ hall i → w.y.tint t.h a = 1
  slide {a} : w.Pane a → ∀ p q,
    w.Partners (.az p q) a.1 (Wallet.slide i p q t.h a.1)
  duplicate {a b} : w.Pane a → w.Pane b → w.pos a = w.pos b →
    a.2 = b.2 ∧ w.Partners .ident a.1 b.1
  through {x} : w.SleeveHere x → x ∈ w.y.patch t.h
  drop {a} : w.Pane a → w.SleeveHere (w.pos a) → w.Drop a
  fade {a} : w.fade a ≠ 0 → w.pos a ∈ hall i → w.Pane a
  stable {a} : w.Drop a → disc (room i.y) a ⊆ {b | w.Drop b}
  visible {a b} : w.Pane a → w.Pane b → b ∈ disc (room i.y) a →
    (w.Inked a.1 ↔ w.Inked b.1)
  stays {A a} : w.Trail A a → (∃ v ∈ delta, w.Drop (a v)) →
    w.Staying A a
  level : Lifts w.depth

/-! ### Longitudinal cabin -/

structure Place (a : Coord K) : Prop where
  tint : w.y.tint t.h a = 1
  depth : 0 < w.depth a
  through : w.pos a ∈ hall i
  seed (σ) : w.Trail (fun _ => σ) (fun _ => a)
  drop : w.Inked a.1 → w.Drop a
  curtain : w.high a → w.curtain a = 1

structure Carries (A : K → Sky) (a : K → Coord K) : Prop where
  all {v} : v ∈ delta → w.Cabin (a v)
  trips : Wx.Trip i.ann (w.breeze t.d.t) A (w.pos ∘ a) ∧
    Wx.Trip i.ann (w.breeze t.d.r) A (w.pos ∘ a)
  nudge {b} : Arc b → (∀ v ∈ delta, b v ∈ disc (room i.y) (a v)) → w.Trail A b
  inked {v} : v ∈ delta → (w.Inked (a v).1 ↔ w.Inked (a 0).1)
  depth : Arc (w.depth ∘ a)
  drift {v} : v ∈ delta → High (Wx.kappa i.y (w.depth (a 0))) (w.depth (a v) - w.depth (a 0))
  taxi {e} : |e| ≤ w.edge → ∀ {u}, u ∈ Set.Icc (0 : K) 1 →
    w.Trail A (Wx.taxi e u ∘ a) ∧
    w.Cabin (Wx.taxi e u (a 0)) ∧ Fuzzy (w.depth (a 0)) (w.depth (Wx.taxi e u (a 0)))

structure Thresholds (lo hi : K) : Prop where
  need : 3*w.dia ≤ lo
  far : Low (2*i.y.nextDialPrices.δ) lo
  less : lo < hi
  stretch : ∃ c : ℝ, 0 < c ∧ K.real c * hi ≤ hi-lo

structure RailsLong : Prop where
  place {a} : w.Cabin a → w.Place a
  steady {a} : w.Cabin a → disc (room i.y) a ⊆ {b | w.Cabin b}
  center {l} : w.painted l → w.Cabin (l,0)
  slip {A l} : w.Slipstream A l → (∃ v ∈ delta, w.painted (l v)) →
    w.Trail A (fun v => (l v,0)) ∧ ∀ v ∈ delta, w.painted (l v)
  admit {a} : w.Pane a → w.Inked a.1 → w.high a → w.Cabin a
  fade {a} : w.fade a * w.curtain a ≠ 0 → w.Cabin a
  carry {A a} : w.Trail A a → (∃ v ∈ delta, w.Cabin (a v)) →
    w.Carries A a
  enter {j A x} :
    Wx.Trip i.ann (Wx.activeScope i.y ((exhibit i).down t.d.r) j) A x →
    ∀ {τ}, τ ∈ delta → ∀ {a}, w.Cabin a → x τ = w.pos a →
      ∃ b, w.Trail A b ∧ b τ = a ∧ Set.EqOn x (w.pos ∘ b) delta
  diameter : 0 < w.dia ∧ Low (2*i.y.nextDialPrices.δ) w.dia
  edge : 0 < w.edge
  thresholds {lo hi} : Floors i (exhibit i) lo hi → w.Thresholds lo hi
  clopen : WideZ (w.pos '' {a | w.Cabin a ∧ w.Inked a.1})

end Wallet

end

class Sill [Request] [Design] [Forecast] [Camera] [Flute] [Pen.Press] [E.Size] : Prop where
  survey [Zoom] {i : Issue} {o : Clinic i} {t : Order o} {w : Wallet t}
      {z : Slip} :
    t.Valid z → w.Good z → w.Rails ∧ (t.band = 0 → w.RailsLong)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway
