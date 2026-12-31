module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Spool

/-!
# Charts along the arch

The lines in one copy are well organized as a beam. We will need
both ordinary chart estimates and the ability to pass between
very close-by copies — hence the apertures for the chart estimates
need to be somewhat wider than the apertures we actually fill with light.

This file gives the interface for

* chart estimates,
* transversals (represented as covectors),
* depth of beam, an aperture function in physical space,
* a post issue operation — attach to a beam a held value depending on
  transverse label.

See ADS rgeo, shooting with clearance, and the chamber dynamics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Set ZoomCalc AxK Geod DSL
open ZoomCalc.Cart (size)
open scoped Matrix

/-- There are two arch beams per copy (one on each side). -/
structure Beam where
  copy : Copy
  south : Bool
deriving DecidableEq, Inhabited

variable [Request] [Design] [Block]

namespace Forge

/-! ## The line chart -/

abbrev lineAt [Zoom] (f : Forge K) (i : Beam) (g : Background K) (a : Coord K) :=
  (f.fly i.copy i.south g a).1

def lineVelAt [Zoom] (f : Forge K) (i : Beam) (g : Background K) (a : Coord K) :=
  (f.pass i.copy i.south g a).2

section
variable [Zoom]

/-- Coordinates for the copy. -/
def reads (f : Forge K) (i : Beam) (g : Background K) (x : K4) (a : Coord K) : Prop :=
  f.runs a ∧ f.lineAt i g a = x

/-- Deck shift. -/
def rot (z : K) : Coord K := (Turnover.jump 0 z,0)

def loop (z : K) : Prop := IntK (z/(2*K.pi))

/-- Label conormal. It annihilates both the trajectory direction and
the directions of the first two (deck-like) labels. -/
def latch (f : Forge K) (i : Beam) (g : Background K) (a : Coord K) : K4 :=
  (f.spanJac i.copy i.south g a)⁻¹ 2

/-- Margin inside `runs`, still wider than the intended beam. -/
def apron (f : Forge K) (a : Coord K) : Prop :=
  |a.1 2| ≤ f.range / 2 ∧
  a.2 ∈ Icc (f.dial.1.1 - (5/2)*f.toe) (f.dial.1.2 + (5/2)*f.toe)

/-- Use the reference meridian map, reversing if necessary. -/
def folds (f : Forge K) (i : Beam) (x : K4) := f.meridian (sided i.south x)

end

/-! ## Depth function -/

section
variable [Zoom] (f : Forge K) (i : Beam)

/-- Transverse clearance. -/
def border (x : K) := (x - f.bottom i.copy) * (f.w - x) / f.w

def shoulder (t : K) :=
  K.smoothTransition (4*((f.dial.1.1 - t) / f.toe - 1.5)) +
  K.smoothTransition (4*((t - f.dial.1.2) / f.toe - 1.5))

def hue (a : Coord K) :=
  f.border i (a.1 2) / f.w - 10 * f.shoulder a.2

/-- Smooth retirement near -4. -/
def retire (z : K) :=
  -5 + (z+5) * K.smoothTransition (5+z)

open Classical in
/-- Dust (aperture depth). The ingress/outflow tapers are placed
past the endpoints. The witness choice (if any) is immaterial on a
usable beam. -/
@[no_expose] def dust (g : Background K) (x : K4) : K :=
  f.w * (if h : ∃ a, f.reads i g x a then retire (f.hue i h.choose) else -5)

open Classical in
theorem dust_def (g : Background K) (x : K4) : f.dust i g x =
    f.w * (if h : ∃ a, f.reads i g x a then retire (f.hue i h.choose) else -5) := by rfl

/-- Area where no end penalty applies. -/
def board : Set K :=
  Icc (f.dial.1.1 - 1.4*f.toe) (f.dial.1.2 + 1.4*f.toe)

/-- Tapered post, using any mark of the transverse label. -/
def postAt (m : K → K) (a : Coord K) :=
  K.smoothTransition (f.hue i a + 2) * m (a.1 2)

open Classical in
def post (g : Background K) (m : K → K) (x : K4) :=
  if h : ∃ a, f.reads i g x a then f.postAt i m h.choose else 0

end

section
variable [Zoom]

/-! ## Static chart interface -/

structure Plain (f : Forge K) (i : Beam) (g : Background K) : Prop where
  /-- Reduce longitude discrepancy. -/
  reduce {x y : K} : ∃ z, loop z ∧ |(x + z) - y| ≤ K.pi
  wind {x y : K} : loop (x-y) → |x-y| ≤ 4 → x = y
  shift {x a z} : f.reads i g x a → loop z → f.reads i g x (a + rot z)
  cycle {a z} : f.runs a → loop z →
    f.lineVelAt i g (a + rot z) = f.lineVelAt i g a
  close {x y a b} : f.reads i g x a → f.reads i g y b → |a.1 1 - b.1 1| ≤ 4 →
    size (a - b) ≤ size (x-y) / f.d^s 615.1
  unique {x a b} : f.reads i g x a → f.reads i g x b →
    ∃ z, loop z ∧ b = a + rot z
  onto {a y} : f.apron a → size (y - f.lineAt i g a) ≤ f.d^s 618 →
    ∃ b, f.reads i g y b ∧ size (a - b) ≤ size (y - f.lineAt i g a) / f.d^s 615.1
  time {a} : f.runs a →
    |(sided i.south (f.lineAt i g a)) 0 - a.1 0| ≤ 11
  side {a} : f.runs a →
    f.m^1957 ≤ sided i.south (f.lineAt i g a) 3

  /-- Meridian comparison. -/
  merid {a} : f.runs a →
    let x := f.lineAt i g a
    let v := f.lineVelAt i g a
    let u := a.1 2
    HolAt (f.folds i) x ∧
    size (f.folds i x - f.lineSpot i.copy u a.2) ≤ f.d^s 647 ∧
    size (difZ (f.folds i) x v - f.lineVel i.copy u a.2) ≤ f.d^s 647
  /-- Conormal via the reference meridian frame, with a tiny error. -/
  orient {x a v} : f.reads i g x a → size v ≤ 100 →
    let vel := f.lineVel i.copy (a.1 2) a.2
    let dir := f.lineDir i.copy (a.1 2) a.2
    |cross vel dir * (f.latch i g a ⬝ᵥ v) -
      cross vel (difZ (f.folds i) x v)| ≤ f.d^s 647
  latch {a v} : f.runs a →
    f.latch i g a ⬝ᵥ difZ (f.lineAt i g) a v = v.1 2

  /-- Depth. -/
  dust {x a} : f.reads i g x a →
    f.dust i g x = f.w * retire (f.hue i a)
  low {x} : f.dust i g x ≠ f.w * (-5) →
    ∃ a, f.reads i g x a ∧ |a.1 2| ≤ 10*f.w ∧ f.apron a
  /-- Exposure derivative well inside the end retirement margin. -/
  gradient {x a v} : f.reads i g x a → -3*f.w ≤ f.dust i g x → a.2 ∈ f.board →
    difZ (f.dust i g) x v =
      ((f.w + f.bottom i.copy - 2*(a.1 2)) / f.w) * (f.latch i g a ⬝ᵥ v)
  post {x a m} : f.reads i g x a → f.post i g m x = f.postAt i m a

/-- Through a family of constant or changing metrics, for velocity
sensitive width tests. `Drifts` is just to ensure a good Lipschitz
estimate in the family parameter, irrespective of the width. -/
def Drifts (G : K → Background K) : Prop :=
  ∀ v w x, ∀ j ≤ 1, ∀ a, size a ≤ 1 →
    size (iterZ j (G v - G w) x a) ≤ |v-w|

def boothCost (dw u : ℝ) : ℝ :=
  max (fee dw 629) (10^35 * u)

def seat (f : Forge K) (i : Beam) (G : K → Background K) :=
  fun p : K × K4 => f.dust i (G p.1) p.2

structure Booth (f : Forge K) (i : Beam) (G : K → Background K) (dw u : ℝ) : Prop where
  sharp {v a w} : f.runs a → size w ≤ 1 →
    size (difZ (fun p : K × Coord K => f.lineAt i (G p.1) p.2) (v,a) w) ≤ (f.d^s 612.1)⁻¹
  dust : UniformZ (boothCost dw u) (f.seat i G)
  lip (x y) : |f.seat i G x - f.seat i G y| ≤ size (x-y) / f.d^s 623
  post {m} : (∀ x, m x ∈ Icc (0 : K) 1) → UniformZ (fee dw 627) m →
    UniformZ (boothCost dw u) (fun p : K × K4 => f.post i (G p.1) m p.2)

end

/-! ## Rendering

Uses the pendant and dial of Core plus a few beam parameters, metric
and a sufficiently fine scale.
-/

structure Easel (A : Type) where
  w : A
  range : A
  bottom : A
  toe : A
  dial : Dial A

def easelRaw {A : Type} [Field A] (f : Forge A) (dial : Dial A) (i : Beam) : Easel A :=
  ⟨f.w, f.d ^ s 617.5, f.bottom i.copy, f.toe, dial⟩

def easel [Zoom] (f : Forge K) := f.easelRaw f.dial

structure Clipboard [Zoom] (f : Forge K) (i : Beam) (a : Hy (Easel ℝ)) : Prop where
  w : Reads f.w a.w
  range : Reads f.range a.range
  bottom : Reads (f.bottom i.copy) a.bottom
  toe : Reads f.toe a.toe
  dial : Reads f.dial a.dial

abbrev EaselMaker :=
  ℝ → Beam → Easel ℝ → Pendant ℝ → Background ℝ → Vec4 ℝ → ℝ

def Written (r : EaselMaker) : Prop :=
  ∀ [Zoom] {f : Forge K} {dw C E} {i : Beam} {g} {u : ℝ},
    f.Strung dw C E → f.Season C E g → 0 ≤ u → UniformZ u g →
    ∀ {t : K} {τ : Hy ℝ} {e : Hy (Easel ℝ)} {p : Hy (Pendant ℝ)} {g' : Hy (Background ℝ)},
      0 < t → High (boothCost dw u) t → Reads t τ →
      f.Clipboard i e → f.ReadsPendant i.copy p → Models g g' →
      Models (f.dust i g) (r τ i e p g')

@[no_expose] def writer : EaselMaker := Classical.epsilon Written

/-! ## Changing the metric or copy -/

section
variable [Zoom] (f : Forge K) (i : Beam) (g g' : Background K)

def jump (e : K) : Prop :=
  ∀ x, ∀ j ≤ 1, ∀ a, size a ≤ 1 →
    size (iterZ j (g - g') x a) ≤ e

/-- Stability through the change. -/
structure Shift : Prop where
  dust {e} : jump g g' e → ∀ x, |f.dust i g x - f.dust i g' x| ≤ e / f.d^s 623
  near {x y} : size (x - y) ≤ f.d^s 650 →
    |f.dust i g x - f.dust i g' y| ≤ f.d^s 646
  /-- Needed where the depth is given by the border function. -/
  rate {x y a b v} :
    f.reads i g x a → -3*f.w ≤ f.dust i g x → a.2 ∈ f.board →
    f.reads i g' y b → -3*f.w ≤ f.dust i g' y → b.2 ∈ f.board →
    size (x-y) ≤ f.d^s 650 → size v ≤ 100 →
    |difZ (f.dust i g) x v - difZ (f.dust i g') y v| ≤ f.d^s 646

end

structure Tickets [Zoom] (f : Forge K) (dw : ℝ) (C E : K) : Prop where
  plain {g i} : f.Season C E g → f.Plain i g
  booth {G u i} : f.Cycle C E G → Drifts G → 0 ≤ u →
    UniformZ u (Function.uncurry G) → f.Booth i G dw u
  shift {g g' i} : f.Season C E g → f.Season C E g' → f.Shift i g g'
  /-- Also onto via meridian closeness. -/
  enter {i : Beam} {g x y t} :
    f.Season C E g → f.apron (![0,0,x],t) →
    size (f.lineSpot i.copy x t - f.folds i y) ≤ f.d^s 619 →
    ∃ b, f.reads i g y b ∧ |b.2 - t| + |b.1 2 - x| ≤ f.d^s 618
  compare {i j : Beam} {g g' x a b} :
    f.Season C E g → f.Season C E g' →
    f.reads i g x a → f.reads j g' x b →
    i.south = j.south ∧ f.Skew i.copy j.copy (a.1 2) (b.1 2) a.2 b.2

end Forge

class CanvasTheory : Prop where
  tickets : ∀ [Request] [Design] [Block] [Zoom] {f : Forge K} {dw C E},
    f.Strung dw C E → f.Tickets dw C E
  supply : ∀ [Request] [Design] [Block], ∃ r, Forge.Written r

namespace Forge.Strung
export CanvasTheory (tickets)
end Forge.Strung

theorem Forge.written [CanvasTheory] : Written writer :=
  Classical.epsilon_spec CanvasTheory.supply

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
