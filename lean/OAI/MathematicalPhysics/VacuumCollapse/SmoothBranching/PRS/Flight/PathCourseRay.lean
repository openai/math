module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Change

/-!
# Through-ray flights

To build relay paths for PRS IV. We use the two charts described in PRS.Blocks.Chart.
Their overlap exchanges radii by inversion. A ray from near the center of one chamber
should continue through both, asymptotic toward each end to the corresponding horizon.

Most definitions here use **shrinking** time in each chart, to use the gentle geometry
of the I-chamber. Per-ray terminology:

* Home: the chamber we launch from. Away: the other.
* In home we trace a ray to the past forever; toward the future it exits through the
  overlap. In away, start in the overlap and follow to the past forever.
* We use closed disks of radius `radius`; `enter` is the inversion of `radius`.

We also expose `sky` and `cross` which reverse time to the outward convention of the
laser construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight

set_option autoImplicit false

@[expose] public section
noncomputable section

open Stab.Port Cyl

def radius : ℝ := 0.139

def invR (r : ℝ) : ℝ := 0.125^2 / r

def enter : ℝ := invR radius

/-- Shrinking chamber metric. -/
abbrev shrink (b : Bool) (g : Fabric) := gi (face b g)

/-- Transition on the overlap. -/
def swap : Bichar.Change where
  f y := tx (y 0 - rI (sp y)) ((invR (rad (sp y)) / rad (sp y)) • sp y)
  w y := Real.exp (rI (sp y))
  σ := -1

variable (g : Fabric) (b : Bool)

/-- Push a sky through the transition (shrinking). -/
def acrossSky (u : Sky) : Sky :=
  (swap.f u.1, swap.push (shrink b g) u.1 u.2)

/-- Home branch. -/
def home (u : Sky) (t : ℝ) : Sky := u.atTime (shrink b g) t

/-- Time of crossing a radius in the overlap (home). Use a small margin so this
is smooth even as a function of radius. -/
def pass (u : Sky) (r : ℝ) : ℝ :=
  Classical.epsilon fun t =>
    Bichar.Through (shrink b g) {z | rad (sp z) ≤ 0.14} u.t u.phase t ∧
    rad (sp (home g b u t).1) = r

/-- Sky at the start of the away branch. -/
def seat (u : Sky) : Sky := acrossSky g b (home g b u (pass g b u enter))

/-- Away branch, as a function of shrinking time. -/
def away (u : Sky) (t : ℝ) : Sky :=
  (seat g b u).atTime (shrink (!b) g) t

def awayPass (u : Sky) (r : ℝ) : ℝ :=
  swap.time (home g b u (pass g b u (invR r))).1

/-! ## Outward -/

/-- Flip time (including wave sign). -/
def turnSky (u : Sky) : Sky := (tx (-u.t) (sp u.1), -u.2)

/-- Through ray, in outward coordinates of `d`, from a sky in outward coordinates of `b`.
Use at or after `cross ... radius`. -/
def sky (d : Bool) (u : Sky) (t : ℝ) : Sky :=
  turnSky (if d = b then home g b (turnSky u) (-t) else away g b (turnSky u) (-t))

/-- Time in outward coordinates of `d` at given overlap radius. -/
def cross (d : Bool) (u : Sky) (r : ℝ) : ℝ :=
  -(if d = b then pass g b (turnSky u) r else awayPass g b (turnSky u) r)

@[simp] theorem home_t (u : Sky) (t : ℝ) : (home g b u t).t = t := rfl

@[simp] theorem away_t (u : Sky) (t : ℝ) : (away g b u t).t = t := rfl

@[simp] theorem turnSky_t (u : Sky) : (turnSky u).t = -u.t := rfl

@[simp] theorem sky_t (d : Bool) (u : Sky) (t : ℝ) : (sky g b d u t).t = t := by
  by_cases h : d = b <;> simp [sky, h]

theorem enter_range : enter ∈ Set.Ioo 0.112 0.113 := by
  constructor <;> norm_num [enter, radius, invR]

@[simp] theorem invR_invR (r : ℝ) : invR (invR r) = r := by
  have ha : (0.125 : ℝ)^2 ≠ 0 := by norm_num
  unfold invR
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ ha]

@[simp] theorem invR_enter : invR enter = radius := invR_invR _

theorem awayPass_radius (u : Sky) : awayPass g b u radius = (seat g b u).t := rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight
