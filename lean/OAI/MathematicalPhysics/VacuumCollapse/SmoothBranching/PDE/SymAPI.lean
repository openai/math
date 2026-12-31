module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SlabDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.OK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SymEnergy
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# First-order symmetric systems: perturbative solvability contract

The unknown `u` takes values in a finite-dimensional real space `E`. The
coefficients can depend on the independent variables through a parameter
field `p`, also valued in a finite-dimensional space `P`. We allow smooth
quasilinear systems defined on an open state domain. The symmetry
requirement here is with respect to a *constant* SPD energy form; this is
useful e.g. after passing to a frame for a positive definite metric.

`SymAPI.solve` is an $H^m$-scale existence/stability result for small
perturbations of given solutions bounded in $H^{m+1}$ on a fixed slab,
with possibly nonzero forcing and parameter variations (compare residuals
at the actual parameter). For a family as in that result, the state points
of the perturbed solutions are eventually in the state domain, by the
compact range condition and Sobolev embedding.

`SymAPI.smooth` gives persistence of smoothness for solutions as in
`SymAPI.solve`; one needs the *actual* data, forcing and parameter
to be smooth, not necessarily the comparison solution.

This is a building block for the high regularity wave local theory used in
the manuscript; compare [V], A6 (energy-method integer-order theory
there taken as standard). We work in first-order variables and only need
stability relative to a higher-order comparison, not e.g. top-order
continuity of the solution map.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped ContDiff Topology

structure SymSystem (P E : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  dom : Set (P × E)
  A : Fin 3 → (P × E) → E →L[ℝ] E
  F : (P × E) → E
  open_dom : IsOpen dom
  smooth_A : ∀ i, ContDiffOn ℝ ∞ (A i) dom
  smooth_F : ContDiffOn ℝ ∞ F dom
  sym : ∃ B, IsEnergy B ∧ ∀ i z, z ∈ dom → IsSym B (A i z)

local notation "Y" => Fin 4 → ℝ
local notation "X" => Fin 3 → ℝ

def SymSystem.resid {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (S : SymSystem P E)
    (p : Y → P) (u : Y → E) (y : Y) : E :=
  pd 0 u y - (∑ i : Fin 3, S.A i (p y, u y) (pd i.succ u y)) - S.F (p y, u y)

class SymAPI : Prop where
  solve {P E : Type}
      [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (S : SymSystem P E) {m : ℕ} (hm : 10 ≤ m) {a b τ : ℝ} (hτ : τ ∈ Ioo a b)
      {ι : Type} {l : Filter ι} {p : ι → Y → P} {v g : ι → Y → E} {d : ι → X → E}
      {δ : ι → ℝ} {K : Set (P × E)} (hK : IsCompact K) (hK' : K ⊆ S.dom)
      (hp : Good (HFull m (Ioo a b)) l p)
      (hv : Good (HFull (m + 1) (Ioo a b)) l v)
      (hpv : ∀ᶠ i in l, ∀ y ∈ slab (Ioo a b), (p i y, v i y) ∈ K)
      (hδ : Tendsto δ l (𝓝 0))
      (hd : OK (HBall m) l (fun i => d i - slice (v i) τ) δ)
      (hg : OK (HFull m (Ioo a b)) l (fun i => g i - S.resid (p i) (v i)) δ) :
      ∃ u : ι → Y → E, OK (HFull m (Ioo a b)) l (fun i => u i - v i) δ ∧
      ∀ᶠ i in l, slice (u i) τ = d i ∧
        EqOn (S.resid (p i) (u i)) (g i) (slab (Ioo a b))
  smooth {P E : Type}
      [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (S : SymSystem P E) {m : ℕ} (hm : 10 ≤ m) {a b τ : ℝ} (hτ : τ ∈ Ioo a b)
      {p : Y → P} {u : Y → E} {bp bu : ℝ}
      (hp : HFull m (Ioo a b) p bp) (hu : HFull m (Ioo a b) u bu)
      (hpu : ∀ y ∈ slab (Ioo a b), (p y, u y) ∈ S.dom)
      (hps : ContDiffOn ℝ ∞ p (slab (Ioo a b)))
      (hd : ContDiff ℝ ∞ (slice u τ))
      (hg : ContDiffOn ℝ ∞ (S.resid p u) (slab (Ioo a b))) :
      ContDiffOn ℝ ∞ u (slab (Ioo a b))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
