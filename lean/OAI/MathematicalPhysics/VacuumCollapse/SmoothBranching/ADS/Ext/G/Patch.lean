module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Checkpoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeBasic

/-!
# Profile apertures and conormal rates

During a stage:

* `Yard` is the wall collar where we can solve from the wall in
  Yang-Mills gauge.
* `Ice` adds (a little more than) `Lane`, thus covering the
  exterior region of interest for Einstein.
* `Sea` stays away from the wall (but still overlaps `Yard`), so
  that we can use the physical variables.
* For optics we use the `Reel` in mixed coordinates.

These are made stable for the regularity tests we need on profiles.
Optically these are just isotropic; in spacetime we allow a loss of
regularity in the radial direction near the wall. After splitting, the normal rate may be bumped to
the inverse of distance to the wall. Here the wall gauge allows a
single splitting convention extending to the wall, and we cap this
loss even over the last wall width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Set

open AxK
variable [Zoom]

def wallFee : ℝ := 4 * σG

def wallUnit : K := mon wallFee

/-- Wall collar through 8 width units + positive-valuation halo. -/
def YardAt (f : ℝ) : Set (KV 4) :=
  {x | ∃ δ, High 0 δ ∧ |z x| ≤ (8 + δ) * mon f}

abbrev Yard : Set (KV 4) := YardAt wallFee

def Ticks.Ice (b : Ticks K) (e : K) : Set (KV 4) :=
  {x | ∃ δ, High 0 δ ∧ x ∈ b.Lane (e - δ)} ∪ Yard

/-- From the wall to h width units, also including the negative side. -/
def Foam (h : K) : Set (KV 4) :=
  {x | ∃ δ, High 0 δ ∧ z x ≤ (h + δ) * wallUnit}

def Ticks.Sea (b : Ticks K) (e : K) : Set (KV 4) :=
  b.Ice e ∩ {x | ∃ δ, High 0 δ ∧ (1/8-δ) * wallUnit ≤ z x}

def Booth.Reel (b : Booth K) (e : K) : Set (TS K) :=
  {x | ∃ δ, High 0 δ ∧ x ∈ b.Rink (e - δ)}

/-- Tangential cost r. Radial cost allows one over distance to
the wall (capped by one over the width, of price f), if that is worse.
Used with `0 ≤ r ≤ f`. -/
def Mesh.cord (r f : ℝ) (s : Set (KV 4)) : Mesh (KV 4) where
  s := s
  hood x := {y | High r (y - x) ∧ High 0 ((z y - z x) / (|z x| + mon f))}
  cost := f
  self _ := ⟨by rw [sub_self]; exact .zero, by rw [sub_self, zero_div]; exact .zero⟩

abbrev Mesh.wall (r : ℝ) := Mesh.cord r wallFee

/-- Keep direction and set z. -/
def setZ (t : K) (x : KV 4) : KV 4 :=
  x + (z x - t) • dr x

abbrev atWall := setZ 0

def tangent (x v : KV 4) : KV 4 :=
  v - (dr x ⬝ᵥ v) • dr x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
