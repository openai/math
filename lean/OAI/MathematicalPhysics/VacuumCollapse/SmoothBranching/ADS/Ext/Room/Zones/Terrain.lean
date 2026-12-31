module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Probe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex

/-!
# Probe vocabulary for shoulder regularity

See the radial attachment and elliptic response arguments of ADS.
We will use several shapes of probes; this file describes the shapes
but not the actual choice of spatial regions in the geometry.

* `Weather`: profile through a calculation; increasing the mileage tests
  fewer probes.
* `Frame.pace`: displacement in radius and other variables.
* `Breeze`: the option to scale latitude differently from longitude
  and also use a slow time variable.
* `Chamber`: allow the pace probes in a region. Used especially
  for stationary openings.
* `Hush.quiet`: pay attention also to motion relative to a level.
  Used near a terminating aperture.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

/-- Ambient events. Coordinate 0 = time, 1:3 spatial. -/
abbrev Loc (R : Type) := Fin 4 → R

variable [Zoom]

/-- Mileage profile. Typically constant on a sleeve, but we
allow retreat for example at the opening. -/
structure Weather where
  probes : ℕ → Roger

structure Weather.OK (w : Weather) : Prop where
  test : ∀ i, Test (w.probes i)
  antitone : Antitone w.probes

def Weather.empty : Weather := ⟨fun _ => ∅⟩

def Weather.union (w w' : Weather) : Weather :=
  ⟨fun i => w.probes i ∪ w'.probes i⟩

theorem Weather.empty_ok : Weather.empty.OK where
  test _ := ⟨fun _ h => h.elim, fun _ h => h.elim⟩
  antitone _ _ _ := le_rfl

theorem Weather.OK.union {w w' : Weather} (h : w.OK) (h' : w'.OK) :
    (w.union w').OK where
  test i := (h.test i).union (h'.test i)
  antitone _ _ hle := Set.union_subset_union (h.antitone hle) (h'.antitone hle)

/-- Spatial radius. -/
def radius (x : Loc K) : K :=
  let y := fun i : Fin 3 => x i.succ
  (y ⬝ᵥ y).sqrt

/-- Radial vector in spacetime. -/
def ray (x : Loc K) : Loc K :=
  (radius x)⁻¹ • Fin.cons 0 (fun i : Fin 3 => x i.succ)

/-- Ratio of a change in radial distance to a reference length. -/
def stride (σ : K) (x y : Pin) : K :=
  (radius y.2 - radius x.2) / σ

/-- Scale for measuring radial displacements, and tangential price. -/
structure Frame where
  σ : K
  T : ℝ

def Frame.pace (F : Frame) (x y : Pin) : Prop :=
  High F.T (y - x) ∧ High F.T (stride F.σ x y)

/-- Options for following a shoulder in an equatorial belt. -/
structure Breeze where
  J : ℝ
  μ : K

def Breeze.wind (b : Breeze) (F : Frame) (x y : Pin) : Prop :=
  High b.J (y.1 - x.1) ∧
  High b.J (b.μ * (y.2 0 - x.2 0)) ∧
  High b.J (ray y.2 - ray x.2) ∧
  High (max F.T b.J) (ray y.2 3 - ray x.2 3) ∧
  High (max F.T b.J) (stride F.σ x y)

/-- Probes based at points in a region that obey a displacement test. -/
def travels (S : Set Pin) (near : Pin → Pin → Prop) : Roger :=
  {a | Arc a ∧ a 0 ∈ S ∧ ∀ t ∈ delta, near (a 0) (a t)}

/-- Stationary chamber. -/
structure Chamber where
  region : Set (Loc K)
  frame : Frame

def Chamber.probes (c : Chamber) : Roger :=
  travels {x | x.2 ∈ c.region} c.frame.pace

/-- Chamber adapted to a distant terminal. -/
structure Hush where
  away : Set (Loc K)
  level : Loc K → K
  edge : ℝ
  width : K

def Hush.near (h : Hush) (x : Loc K) : Prop :=
  High h.edge (h.level x)

/-- Follow displacements of price above `p`, with relative price
aboard the thin lane. -/
def Hush.quiet (h : Hush) (p : ℝ) : Roger := {a | Arc a ∧
    (a 0).2 ∈ h.away ∧
    (∀ t ∈ delta, High p (a t - a 0)) ∧
    (h.near (a 0).2 → ∀ t ∈ delta,
      High p ((h.level (a t).2 - h.level (a 0).2) /
        (h.width + |h.level (a 0).2|))) }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones
