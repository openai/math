module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphere

/-!
# Sky-frame and axis coordinates

For the node geometry in [V] §I–N. At a point with temporal metric we use a
conformal frame whose time vector is the lapse times the unit normal. This
choice leaves zeroth components unchanged, allowing all node coordinates,
including those in polar expansions at the vertex, to use the original time.
Thus our sky covector `skyQ` takes value one on the frame time vector rather than
on the unit normal.

This file: definitions; `AxisAPI`: properties. See also `Tube` (polar
and packet coordinates).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace Mat

variable (g : Mat 4)

/-- Conformal orthonormal frame preserving time, from the lapse and the
triangular coframe. -/
def skyFrame : Mat 4 :=
  g.lapse • g.coframe.inv

/-- Launch vector at unit time speed. A sky direction `d` lies on `shell 3`. -/
def skyVec (d : X 3) : X 4 := g.skyFrame.mv (X.cons 1 d)

/-- Phase gradient at launch (past-pointing covector). -/
def skyQ (d : X 3) : X 4 :=
  g.skyFrame.inv.tp.mv (X.cons 1 (-d))

/-- Spatial momentum of a ray launched in direction `d`. -/
def skyMom (d : X 3) : X 3 := X.tail (-g.skyQ d)

end Mat

namespace Sky

/-- From sky label (unit direction in canonical frame) to raw unit covector label. -/
def raw (g : Mat 4) (d : X 3) : X 3 := ang (g.skyMom d)

/-- From arbitrary nonzero spatial momentum to sky direction. -/
def label (g : Mat 4) (v : X 3) : X 3 := ang (g.skyFrame.slice.tp.mv v)

variable (G : X 4 → Mat 4)

/-- Launch phase point. -/
def phase (p : X 4) (d : X 3) : Ray.Phase 3 :=
  (X.tail p, (G p).skyMom d)

/-- Phase point at time `t` along the launched null ray. -/
def ride (p : X 4) (d : X 3) (t : ℝ) : Ray.Phase 3 :=
  Ray.flow G 0 (p 0) t (phase G p d)

/-- Event reached at time `t` along the launched ray. -/
def hit (p : X 4) (d : X 3) (t : ℝ) : X 4 :=
  Ray.event t (ride G p d t)

/-- Transported phase gradient at time `t` along the launched ray. -/
def q (p : X 4) (d : X 3) (t : ℝ) : X 4 :=
  -Ray.cov (G (hit G p d t)) 0 (ride G p d t).2

end Sky

/-- A vertex line and spatial frame. `Axis.GoodAt` expresses compatibility
with the metric near a given time. -/
structure Axis where
  path : ℝ → X 3
  frame : ℝ → Mat 3

namespace Axis

variable (a : Axis)

def pos (t : ℝ) : X 4 := X.cons t (a.path t)

/-- From axis coordinates to lab. -/
def lab (x : X 4) : X 4 :=
  X.cons (x 0) (a.path (x 0) + (a.frame (x 0)).mv (X.tail x))

/-- From lab to axis coordinates. -/
def localize (p : X 4) : X 4 :=
  X.cons (p 0) ((a.frame (p 0)).inv.mv (X.tail p - a.path (p 0)))

open Filter Topology

variable (G : X 4 → Mat 4)

/-- In a neighborhood of the vertex, metric is smooth temporal; near `t`
the line velocity equals lapse times the unit normal, and the frame agrees
with the spatial block of `skyFrame`. -/
structure GoodAt (t : ℝ) : Prop where
  metric : ∀ᶠ p in 𝓝 (a.pos t), TemporalAt ⊤ G p
  path : ∀ᶠ u in 𝓝 t, HasDerivAt a.path (-(G (a.pos u)).shift) u
  frame : ∀ᶠ u in 𝓝 t, a.frame u = (G (a.pos u)).skyFrame.slice

/-- Canonical axis through `p`. -/
def atPoint (p : X 4) : Axis :=
  let f t := Ode.flow (fun s x => -(G (X.cons s x)).shift) (p 0) t (X.tail p)
  ⟨f, fun t => (G (X.cons t (f t))).skyFrame.slice⟩

end Axis

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
