module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferRaw
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Raw renderers

Two uses: making an arbitrary profile continuous so we can filter it;
and an automatic smooth realization procedure, combining these steps.
These definitions are purely on the real side; in particular the procedure
doesn't depend on which zoom will be used to inspect the profiles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

@[expose] public section
noncomputable section

variable {R S : Type} [NormedAddCommGroup R] [NormedAddCommGroup S] [NormedSpace ℝ S]

namespace RawRender

open Classical in
/-- A finite mesh (for positive scale in finite dimensions). -/
def mesh (R : Type) [NormedAddCommGroup R] (η : ℝ) : Finset R :=
  if h : ∃ m : Finset R, ∀ x : R, ‖x‖ ≤ η⁻¹ → ∃ y ∈ m, dist x y ≤ η/2 then
    h.choose else ∅

def tent (η : ℝ) (x y : R) : ℝ :=
  max (η - dist x y) 0

/-- Weights add to one on the large ball; we clip the denominator for
continuity everywhere. -/
def weight (η : ℝ) (x y : R) : ℝ :=
  tent η x y / max (∑ z ∈ mesh R η, tent η x z) (η/2)

end RawRender

open RawRender

/-- Continuous local interpolant, even for completely arbitrary input. -/
def continuousizeRaw (η : ℝ) (g : R → S) (x : R) : S :=
  ∑ y ∈ mesh R η, weight η x y • g y

variable [NormedSpace ℝ R]

namespace RawRender

/-- Superflat scale used for continuousization (relative to a small `s`). -/
def tiny (s : ℝ) : ℝ :=
  min (Real.exp (-s⁻¹)) (s/2)

def basis (R : Type) [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R] :
    R ≃L[ℝ] (Fin (Module.finrank ℝ R) → ℝ) :=
  (Module.finBasis ℝ R).equivFun.toContinuousLinearEquiv

variable {ι : Type} [Fintype ι]

/-- Adjusted coordinate scale, to keep locality even in a poor basis. -/
def radius (e : R ≃L[ℝ] (ι → ℝ)) (s : ℝ) : ℝ :=
  (s/2) / (1 + ‖e.symm.toContinuousLinearMap‖)

def realizeIn (e : R ≃L[ℝ] (ι → ℝ)) (s : ℝ) (g : R → S) (x : R) : S :=
  filterRaw s⁻¹ (fun _ => radius e s)
    (fun y => continuousizeRaw (tiny s) g (e.symm y)) (e x)

end RawRender

open Classical in
/-- Smooth realization at a positive scale `s`. For finite-dimensional spaces.
Uses a fixed choice of coordinates on the domain. -/
def realizeRaw (s : ℝ) (g : R → S) : R → S :=
  if 0 < s then
    if _ : FiniteDimensional ℝ R then realizeIn (basis R) s g else 0
  else 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
