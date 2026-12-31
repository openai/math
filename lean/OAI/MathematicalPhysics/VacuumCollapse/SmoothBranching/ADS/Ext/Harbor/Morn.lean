module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pilot.ExteriorEllPilotGood
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllRound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferDefs

/-!
# Preparing the pilot

Exteriors, ADS rattach and ggeo. In (future) core compact BL coordinates.

* `Morn.early`: early stationary belt metric, on a wider band than the
  screen exterior.
* `Morn.lit`: stationary metric after opening, through the screen exterior.
* `Iris`: shifts for circularizing the two vacuum metrics; continuation
  of the lit one with normalized AF end.

This is preparation to make the pilot for the outer exterior construction,
with an inner continuation for studying the optical band.

`height` gives the deformation of the screen. `wide`, `outer` are
belt domains, with some collars in the zoom conventions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra AxK ZoomCalc
open scoped ContDiff Matrix

set_option genSizeOf false
set_option genInjectivity false

section
variable [Zoom]

abbrev Pot := KV 4 → KMat 4 4
abbrev Shift := KV 4 → K × K

/-- Pullback with Cartesian input/output dimensions 4. -/
def chart (φ : KV 4 → KV 4) (g : Pot) : Pot :=
  fun x => let J := Cal.Jac φ x; J.transpose * g (φ x) * J

/-- Add the time and longitude shifts.
The positive shifts here map from the original stationary gauge to
the circular gauge. -/
def slide (s : Shift) (x : KV 4) : KV 4 :=
  rot (s x).2 (shiftT (s x).1 x)

/-- Reversal of time and longitude. -/
def turn : KMat 4 4 :=
  Matrix.diagonal (vec4 (-1) 1 (-1) 1)

def TurnAt (g : Pot) (x : KV 4) : Prop :=
  g (turn *ᵥ x) = turn * g x * turn

/-- Metric in shifted coordinates. -/
def shifted (s : Shift) (g : Pot) : Pot :=
  chart (slide (-s)) g

end

variable [Request] [Design] [Block]

/-- Price width in the pilot collar. -/
def width : ℝ := T.sVal + s 271

def spinRef : K := K.sqrt 3 * T.sZ / 2

def kerr : Pot := KerrK.bl spinRef

class Morn where
  heightR : Hy (V 3 → ℝ)
  height : KV 3 → K
  early : Pot
  lit : Pot
  /-- Price for the correction on the outer domain. -/
  toll : ℝ

/-- Through radius r and a microlocal collar in the zoom sense. -/
def within (r : K) : Set (KV 4) :=
  {x | srad x ≤ r ∨ High width (srad x - r)}

/-- Inward continuation domain; `wide r` stops near radius r on the outside. -/
def wide (r : K) : Set (KV 4) :=
  within r ∩
    {x | 3 + 0.035 * T.sZ ≤ srad x ∨ High width (srad x - 3 - 0.035 * T.sZ)}

/-- The outer domain, stopping near radius r on the outside. -/
def outer [Morn] (r : K) : Set (KV 4) :=
  within r ∩
    {x | 0 < srad x ∧
      (3 + Morn.height (sdir x) ≤ srad x ∨ High width (srad x - 3 - Morn.height (sdir x)))}

structure Belt (D : Set (KV 4)) (g : Pot) : Prop where
  symm : ∀ x ∈ D, (g x).IsSymm
  toric : ∀ x ∈ D, ToricAt g x
  rev : ∀ x ∈ D, ReversibleAt g x
  lifts : LiftsOn g D
  hol : ∀ x ∈ D, Hol g (disc width x)
  close : ∀ x ∈ D, Price (2 * T.hVal) (g x - kerr x)
  vacuum : ∀ x ∈ D, EE.Spot.ricci g x = 0

/-- Wide-screen geometry and a raw lift. -/
structure CrownHeight (heightR : Hy (V 3 → ℝ)) (height : KV 3 → K) : Prop where
  spin : ∀ n ∈ heightDom, ∀ z, height (ksp (rot z (ktx 0 n))) = height n
  even : ∀ n ∈ heightDom, height (-n) = height n
  price : ∀ n ∈ heightDom, Price T.sVal (height n)
  size : ∀ n, n ⬝ᵥ n = 1 →
    height n ∈ Set.Icc (0.06 * T.sZ) ((0.24 - 2 * mon (s 270)) * T.sZ)
  reg : AxK.Height (s 271) height
  models : ModelsOn height heightR heightDom
  tame : TameZ heightR heightDom
  real : Ev (∀ n, |n ⬝ᵥ n - 1| < 0.01 →
    ContDiffAt ℝ ∞ heightR n ∧
    (∀ z, heightR (sp (Ax.rot z (tx 0 n))) = heightR n) ∧ heightR (-n) = heightR n)

variable [Morn]

namespace Morn

class Ready : Prop where
  height_ok : CrownHeight heightR height
  early_ok : Belt (wide 4.5) early
  lit_ok : Belt (outer 4.5) lit
  toll_large : s 410 ≤ toll
  opening : ∀ x ∈ outer 4.5, Price toll (lit x - early x)
  far : ∀ x, srad x ∈ Set.Icc 3.19 4.4 → ∀ j ≤ s 210, ∀ v, Price 0 v →
    Price (2 * T.hVal) (iterZ j (lit - kerr) x v)

end Morn

/-! ## Circularization and end normalization -/

class Iris where
  /-- The early shift -/
  shift : Shift
  /-- The lit shift -/
  wisp : Shift
  /-- Lit AF end in circular gauge -/
  star : Pot
  mass : K
  spin : K

structure ShiftGood (D : Set (KV 4)) (g : Pot) (s : Shift) : Prop where
  sta : ∀ x ∈ D, StationaryAt s x
  axial : ∀ x ∈ D, ∀ z, s (rot z x) = s x
  odd : ∀ x ∈ D, s (parity x) = -s x
  lifts : LiftsOn s D
  hol : ∀ x ∈ D, Hol s (disc width x)
  small : ∀ x ∈ D, Price (2 * T.hVal - width) (s x)
  polar : ∀ x ∈ D, ExactPrice 0 (cylrad x) → Price (2 * T.hVal) (s x)
  circular : ∀ x ∈ D, TurnAt (shifted s g) x
  schur : ∀ x ∈ D, Price (4 * T.hVal)
    ((2 : K) • shifted s g x - g x - turn * g (turn *ᵥ x) * turn)

namespace Iris

open Screen

/-- AF region for normalization. -/
def endDom : Set (KV 4) := {x | 4.2 ≤ srad x}

class Glow [Iris] : Prop where
  early : ShiftGood (wide 4.4) Morn.early shift
  lit : ShiftGood (outer 4.4) Morn.lit wisp
  agree : ∀ x ∈ outer 4.4, ExactPrice 0 (cylrad x) → Price Morn.toll (wisp x - shift x)
  wisp_far : ∀ x, srad x ∈ Set.Icc 3.98 4.38 →
    Hol wisp (disc 0 x) ∧ Price (2 * T.hVal) (wisp x)
  match_end : ∀ x, srad x ∈ Set.Icc 4.2 4.4 → star x = shifted wisp Morn.lit x
  symm : ∀ x ∈ endDom, (star x).IsSymm
  toric : ∀ x ∈ endDom, ToricAt star x
  even : ∀ x ∈ endDom, EvenAt star x
  vacuum : ∀ x ∈ endDom, EE.Spot.ricci star x = 0
  lifts : LiftsOn star endDom
  hol : ∀ x ∈ endDom, Hol star (discAF 0 x)
  mass_price : Price (2 * T.sVal) (mass - 1)
  spin_price : Price (2 * T.sVal) (spin - spinRef)
  close : ∀ x ∈ endDom,
    Price (2 * T.sVal) ((srad x)^2 • (star x - schwarz mass x) -
      spinRef • spinTerm (sdir x))
  tail : Pilot.HasTail ⟨star, mass, spin, 0⟩

end Iris

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor
