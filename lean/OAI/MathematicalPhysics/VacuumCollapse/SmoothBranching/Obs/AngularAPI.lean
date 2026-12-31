module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.AngularDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField.ManODESphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS.NS
public import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Angular contraction rates: contract

Inputs: north-south statistics on the angle dynamics; a local
*minimum* stretch at the model sink as part of the bunching.
Outputs: bounds on rates and sharp exponents of the sink-depth
profile.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Solid

/-- Angular map extruded into space homogeneously; solid angles can
then be computed by ordinary volume change of variables. -/
def extrude (F : V 3 → V 3) (x : V 3) := rad x • F (dir x)

/-- Extruded log Jacobian; at fixed angles this is also the
log absolute determinant on the tangent plane. -/
def logJac (F : V 3 → V 3) (x : V 3) : ℝ :=
  Real.log |(fderiv ℝ (extrude F) x).det|

/-- Tangent plane (used at a point on the unit sphere). -/
def plane (x : V 3) := (fderiv ℝ rad x).ker

open Classical in
/-- Tangent return at a fixed angle. -/
def tangent (F : V 3 → V 3) (x : V 3) : plane x →ₗ[ℝ] plane x :=
  let J := (fderiv ℝ (extrude F) x).toLinearMap
  if h : ∀ ⦃v⦄, v ∈ plane x → J v ∈ plane x then J.restrict h else 0

/-- Maximum modulus of a complex root (for nonconstant polynomial). -/
def outer (p : Polynomial ℝ) := sSup (Norm.norm '' {z : ℂ | Polynomial.aeval z p = 0})

end Solid

open Solid

/-- Sink angular area contraction rate per unit time.
`F` advances a point by a block of duration `T`. -/
def beta (T : ℝ) (F : V 3 → V 3) (sink : V 3) :=
  -Real.log |(tangent F sink).det| / T

/-- Slower of the two angular contraction rates.
(The faster one is `beta - slow`.) -/
def slow (T : ℝ) (F : V 3 → V 3) (sink : V 3) :=
  -Real.log (outer (tangent F sink).charpoly) / T

namespace Angular

open SphereField Set Filter
open scoped Topology

/-- Model angular field with bunched contraction at the sink. -/
structure Model (χ T : ℝ) (B : ℝ × V 3 → V 3) (src sink : V 3) (r : ℝ) : Prop where
  chi_pos : 0 < χ
  T_pos : 0 < T
  field : Good B 1 univ
  model : Graph.NS.Model {x | rad x = 1} src sink r (fun x ↦ φ B (T, x))
  bunch : ∃ δ > 0, ∀ y, rad y = 1 → dist sink y ≤ δ →
    8 * Real.exp ((-χ * T) / 2) * dist sink y ≤ dist (φ B (T, sink)) (φ B (T, y))

/-- North-south statistics of the angular flow under the
nonperiodic angular field `v`. -/
structure Input (χ T : ℝ) (B : ℝ × V 3 → V 3) (src sink : V 3) (r o : ℝ)
    (v : ℝ × V 3 → V 3) (depth : V 3 → ℕ∞) (star : V 3) : Prop where
  model : Model χ T B src sink r
  field : Good v 1 (Iio o)
  tends (t : ℝ) {x} : rad x = 1 → TendsCAt 2 atTop
    (fun (j : ℕ) p ↦ v (-(j * T) + p.1, p.2)) B (t, x)
  stats : Graph.NS.Stats {x | rad x = 1} src sink r
    (fun j x ↦ φ v (-(j * T), x)) depth star

class Theory : Prop where
  rates {χ T B src sink r} : Model χ T B src sink r →
    let F := fun x => φ B (T, x)
    0 < slow T F sink ∧
    slow T F sink ≤ beta T F sink - slow T F sink ∧
    beta T F sink < χ
  depth {w : Dials} {B src sink r o v depth} {star : Angle} :
    Input w.chi w.T B src sink r o v depth star.val →
    w.beta = beta w.T (fun x => φ B (w.T, x)) sink →
    w.slow = slow w.T (fun x => φ B (w.T, x)) sink →
    DepthLaw w star (depth ∘ Subtype.val) ∧
    Crease w (depth ∘ Subtype.val)
      (fun n => logJac (fun x => φ v (-(n * w.T), x)) star.val)

end Angular

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs
