module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WaveJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRayDefs

/-!
# Signed-wave matrix transport

For a second-order operator with scalar wave principal symbol, these are
the canonical ray transports. See e.g. Ha2 for their role in amplification.
The principal matrix `a` has negative timelike sign. In our sign convention
on null covectors we have

    k = +dS,   q = (a k)₀ < 0

on the positive branch. If an oscillatory displacement has phase S and
amplitude A, put J equal to the half-density factor (the inverse square
root of the Jacobian of the forward characteristic map between slices,
while S is single-valued). Then

* `transportHalf` propagates √(-q) A / J;
* `transport0` propagates A / J.

Indeed A' = −[(a : d²S) I + b·k] A / (2q), derivative in ray slice time,
and div(a k) = q div(v) + q', v the spatial velocity field.

The same matrices apply on the negative branch at the opposite covector.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

open Bichar
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} (l : V 4 → LC I ℝ)

/-- Metric corresponding to wave principal matrix. -/
def met : Met := fun x => (l x).a⁻¹

/-- Divergence of principal matrix. -/
def divA (x : V 4) : V 4 :=
  fun j => ∑ i, pd i (fun z => (l z).a) x i j

/-- Positive factor −q, homogeneous of degree one in spatial momentum. -/
def speed (s : ℝ) (e : Phase) : ℝ :=
  -((l (tx s e.1)).a *ᵥ cov (met l) s e) 0

variable [DecidableEq I]

/-- Algebraic half-transport generator at a point and spacetime covector,
parameterized also by divergence of the principal matrix.
Our phase space transport uses this with the positive characteristic lift. -/
def rate (a : Mat 4 4) (div : V 4) (b : Fin 4 → Matrix I I ℝ) (k : V 4) :
    Matrix I I ℝ :=
  (2 * (a *ᵥ k) 0)⁻¹ • ((div ⬝ᵥ k) • (1 : Matrix I I ℝ) - ∑ i, k i • b i)

/-- Half-transport generator at phase point. -/
def fiberRate (s : ℝ) (e : Phase) : Matrix I I ℝ :=
  let x := tx s e.1
  rate (l x).a (divA l x) (l x).b (cov (met l) s e)

variable [Fintype I]

/-- Half-transport along the characteristic, from s to t, with
initial point and spatial momentum e. -/
def transportHalf (s : ℝ) (e : Phase) (t : ℝ) : Matrix I I ℝ :=
  Micro.ampAlong (fun u => fiberRate l u (ray (met l) s e u)) s t

/-- Displacement transport. -/
def transport0 (s : ℝ) (e : Phase) (t : ℝ) : Matrix I I ℝ :=
  √(speed l s e / speed l t (ray (met l) s e t)) • transportHalf l s e t

lemma transportHalf_self (s : ℝ) (e : Phase) :
    transportHalf l s e s = 1 :=
  Micro.ampAlong_self _ _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC
