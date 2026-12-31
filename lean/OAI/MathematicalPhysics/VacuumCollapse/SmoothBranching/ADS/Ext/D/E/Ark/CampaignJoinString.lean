module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.Bow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.GRatesStaff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Band
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# String settings for the optical jet

Here is the common jet `note` for aperture steering in one compact stage.
We instantiate `Bow` with the scaled transverse variables of the pole trick
and a meridian frame. Compare ADS `dann` and F D7; in particular, it's
a jet in a *frame adapted to the aperture*, not a jet in physical
momentum Cartesian coordinates. Nonetheless we feed the operation
Hamiltonians in physical coordinates at the specified spacetime point.

The frame is the **negative** of `mer` (all columns). Thus the fixed
component 1 specifies *future* cone momenta in the signature and
energy-root convention in use.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] (s : Slip)

/-- Price of the pitch. -/
abbrev pitchCost : ℝ := Depth.pitch s.x

/-- Slit width (in scaled momentum variables). -/
abbrev stop : ℝ := s.f / (s.page.v 240.96 : ℝ)

/-- Price of grid spacing. -/
abbrev step : ℝ := s.f / (s.page.v 240.94 : ℝ)

/-- Size of the jet. -/
abbrev length : ℕ := G.Spice.optic s.page

/-- A tolerance sufficient for reading in this jet. -/
abbrev pay : ℝ := s.f * (s.page.v 221 : ℝ)

/-- Allowance for the weights used in extracting the jet. -/
abbrev cut : ℝ := s.f / (s.page.v 240.93 : ℝ)

def grid : Grid :=
  ⟨s.page.v 241.01, mon (step s)⟩

/-- Momentum range used, including that of the `Plate` shell tests. -/
abbrev Plain (p : Momentum) : Prop :=
  Price (-3 * pitchCost s) p ∧ Low (3 * pitchCost s) p

def RealOn (f : Square) : Prop :=
  ∀ p, Plain s p → (f p).im = 0

variable (b : Ann K) (u : KV 4)

/-- At a point (given in pocket coordinates). -/
def string : Bow :=
  ⟨grid s, s.nextDial.pi, -(Geo.mer b u false)⟩

/-- The optical jet for an aperture. -/
def note (f : Square) : Spot (length s) → KC :=
  (string s b u).jet _ f

/-- Straight (linearized) sampling. -/
def straight (f : Square) : Spot (length s) → KC :=
  (grid s).jet _ fun x y =>
    (s.nextDial.pi ^ 2 / 2) • f ((string s b u).draw x y 0)

/-- A normalization and tilt we test. -/
def Slant (p : Momentum) : Prop :=
  let v := (Geo.mer b u false)ᵀ *ᵥ p
  v 0 = -1 ∧ High (stop s - 2 * pitchCost s) (v 1) ∧
    High (stop s - pitchCost s) (v 2) ∧ High (stop s - pitchCost s) (v 3)

/-- Basic frame condition at a point, sufficient for the sampling estimates. -/
structure Setting : Prop where
  staff : Geo.Mer.Staff b u false
  price : Price 0 (b.gCart (b.pocketChart u))

/-- Squared Hamiltonian accuracy relative to the meridian background. -/
def Tone (f : Square) (a : ℝ) : Prop :=
  ∀ p, Plain s p → Price a (f p - (quadForm (b.gCart (b.pocketChart u)) p : KC))

/-! ## Slot arithmetic -/

theorem pitch_price : ExactPrice (pitchCost s) s.nextDial.pi := ExactPrice.mon _

theorem stop_pos : 0 < stop s := by
  eprice [s.pos]

theorem stop_lt_step : stop s < step s := by
  eprice [s.pos]

theorem step_lt_pitch : step s < pitchCost s := by
  eprice [s.pos]

theorem step_lt_pay : step s < pay s := by
  eprice [s.pos]

theorem weights_lt_cut : (length s + 1 : ℝ) * step s < cut s := by
  eprice [s.pos]

theorem step_pos : 0 < step s := (stop_pos s).trans (stop_lt_step s)

theorem pitch_pos : 0 < pitchCost s := (step_pos s).trans (step_lt_pitch s)

theorem pay_pos : 0 < pay s := (step_pos s).trans (step_lt_pay s)

/-- With the number of samples in use, the *interpolation error*
allowance in `Bow.Analysis` is more than enough even for chamber-tier
comparisons. -/
theorem edge : s.f * (s.page.v 240.8 : ℝ) <
    ((grid s).d : ℝ) * (step s - stop s) := by
  change _ < (s.page.v 241.01 : ℝ) * _
  eprice [s.pos]

/-- The length of the retained jet also suffices for the *angular*
gain needed by the reconstruction, when going out to pitch size.
In particular one doesn't need a control for every sampler degree. -/
theorem length_gain : s.f * (s.page.v 240.8 : ℝ) <
    (length s + 1 : ℝ) * (pitchCost s - stop s) := by
  eprice [s.pos]

theorem grid_valid : (grid s).Valid (step s) where
  num := s.page.pos (by decide +kernel)
  spacing := ExactPrice.mon _
  nonneg := (step_pos s).le

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark
