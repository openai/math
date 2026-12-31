module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WaveBud
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Passage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Ticket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Portal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanWidth

/-!
# Flat tide probes; frozen controls

Reflecting proof, fixed-increment problem (`iprice`) and curvature tests.

* `Tide`: operator vocabulary. The quadratic readouts are obtained by
  taking expectations. We use full tensors (no trace projection).
* `Keys`: the probe arrays at the station sites.
* Frozen control columns, including the torque row for the
  fixed-increment problem.

Also an aperture for pole estimates on moving configurations
(`Boat.Ridge`); this doesn't require any controls.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

namespace Pr
open Screen

/-- Gradient operators for quadratic observations of waves in a flat cell.
Used in particular on packets. Normalize so the readout is
`Re kip2 x (op χ x)`, so `op χ x` is the gradient in twice-real pairing.
Likewise for `spin`. This uses unit cell energy normalization, i.e. the
free-graviton amplitude has not yet been multiplied by the small-amplitude
parameter (hence no optical normalization factor).

`op` is for electric curvature tests (test tensor as a function of cell
time); `spin` for a holonomy component (test vector). -/
class Tide where
  op [Zoom] : Signal → Rad → Rad
  spin [Zoom] : (Fin 3 → K) → Rad → Rad

/-- Electric probe in cell units at a given bandwidth. -/
structure BroadAt [Zoom] (r : ℝ) (χ : Signal) : Prop where
  cut {t} : χ t ≠ 0 → Price 0 t
  price : Price (-100) χ
  reg : RegularZ r χ Set.univ

variable [Request] [Design] [Block]

/-- Coarse probe. Even for a satellite (possibly finer scale) the controls use
only coarse probes. -/
abbrev Broad := BroadAt baseTier

variable [Loom]

/-- Probe data at the sites. -/
class Keys where
  probe : Site → Key → Signal

/-- Properties of the chosen probes. -/
class Keys.OK [Keys] : Prop where
  broad (i k) : Broad (Keys.probe i k)
  lifts (k) : Lifts (fun p : Site × K => Keys.probe p.1 k p.2)

/-! ## Mixing at one site -/

section
variable {A : Type} [AddCommGroup A] [Module K A]

def press (a : Knobs) (g : Key → A) : A :=
  ∑ k, a k • g k

variable (a b : Knobs) (t : K) (g : Key → A)

theorem press_add : press (a + b) g = press a g + press b g := by
  simp only [press, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem press_smul : press (t • a) g = t • press a g := by
  simp only [press, Pi.smul_apply, smul_assoc, Finset.smul_sum]

theorem press_zero : press 0 g = 0 := by
  simp [press]

theorem press_sub : press (a - b) g = press a g - press b g := by
  simp only [press, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem price_press [Prices A] [PriceGroup A] [PriceSMul K A]
    {p q a} {g : Key → A} (ha : Price p a) (hg : Price q g) :
    Price (p + q) (press a g) :=
  .sum fun k _ => (ha k).smul (hg k)

end

variable [Tide]

def testCol (χ : Signal) (x : Sheaf) : Sheaf :=
  fun w => Tide.op χ (x w)

abbrev Axis := Fin 2 → K

def lat (j : Fin 2) : Fin 3 → K :=
  Pi.single j.castSucc 1

/-- Torque for the two transverse rotation generators. -/
def torque (χ : Signal) (lam : K) (x : Sheaf) : Axis :=
  fun j => budPair lam (testCol χ x) (x.rTurn (lat j))

/-! ## Frozen columns -/

variable [Loft] [Keys]

def chord (i : Site) (k : Key) : Sheaf :=
  testCol (Keys.probe i k) (Loft.o.X i)

def bell (i : Site) (k : Key) : Axis :=
  torque (Keys.probe i k) (Loft.o.lam i) (Loft.o.X i)

class Tuned : Prop where
  fits (k) : Bank.Fits Loft.tray false baseTier (fun i => chord i k)
  chord_price : Price (-(c 49 : ℝ)) chord
  lifts (k) : Lifts (fun i => bell i k)
  bell_price : Price (-(c 49 : ℝ)) bell

end Pr

/-! ## Pole aperture -/

variable [Request] [Design] [Block] [Loom] [Loft]

/-- Condition for pole estimates, supplementing the basic admissibility
of the packet data. The primary site's narrow scale and proximity to its
reference packet ensure that site dominates the pole.
Use inflated (not divided) packets here. -/
structure Boat.Ridge (v : Boat) : Prop where
  primary : ExactPrice (Bb + Jj) (v.grid.u 0)
  ordinary {i} : i ≠ 0 → v.grid.u i ≠ 0 →
    Price Vv (v.grid.u i) ∧ Low (Vv + 2 * Jj) (v.grid.u i)
  rotation : Price (-Vv - 2 * Jj) v.speed.Ω
  size : Price (-Jj) v.x
  near : ∃ φ : Word,
    Price (Jj / 10^7) (v.x 0 - fun w => KC.phase (φ ⬝ᵥ w) • (Loft.o.X 0 w))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
