module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.IVTaylorDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.AlgebraRootDesign
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.PeriodBranch

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Bifurcation in the fixed reduced gauge: contract

We describe the periodic branches for the *exact reduced equations* on the expanding
chamber near a spectral station with return and quadratic data in suitable form. No
nonlinear invariant manifold or smooth solution map is required.

* At the reference station all spectrum above a slightly negative rate returns
  as the identity (semisimple center). Its quadratic return in fixed coordinates is
  a target symmetric bilinear map `Q` from a finite root design.
* For nearby stations we use the **same** reader to coordinate the continuing
  finite spectral space. Assume this coordinate return matrix is
  `1 + σ A + o(σ)` for a small nonnegative parameter, where `A` is the design
  linear term. Little-o uses an absolute bound (including if the parameter vanishes).
  We don't require the quadratic return to be frozen off the reference.
* Then there are as many small fixed-residual solutions as roots of the design,
  for positive parameter; at zero parameter we have local uniqueness instead.
  The classification here uses weaker norms than those characterizing the branches,
  allowing a loss to put competitors in gauge. We also record linear spectral data
  at the new stations in the same reader.

The assertions are given in germ language (every ultra sequence limiting to the
reference); it is easy to take uniform neighborhoods afterward. Note the station
solutions in this problem have fixed residual: only the change must be zero, and
the change in field vanishes identically on the inflow side. Vacuum and exhaustion
up to equivalence are treated separately.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

open Stabilization.East

variable {d : ℕ} {ι : Type}

local notation "Qd" => V d →L[ℝ] V d →L[ℝ] V d

structure Center (θ : Turf) (γ : ℕ) (P : ℝ) (k : ℕ) (s : Setup) (u : U)
    (β : ℝ) (R : Reader d) (Q : Qd) : Prop where
  level : 610000 ≤ k
  frame : Frame θ γ P k s u β R
  neg : β < 0
  neutral : (ret γ P β s u).action R = 1
  quad (a b : V d) :
    let x := ret γ P β s u
    x.get R (x.kick ((-(1/2) : ℝ) • (s.expand 0).d2F u (x.mode R a) (x.mode R b))) = Q a b

/-- Same-residual solution with supported change from the base. -/
structure Root (γ : ℕ) (P : ℝ) (k : ℕ) (s : Setup) (u v : U) : Prop where
  tube : shop.Tube P k (v - u)
  ready : Ready γ univ v
  solves : (s.expand 0).F v = (s.expand 0).F u

/-- Branches at one nearby station, with uniform constants: neighborhood of
exhaustion and estimates for approach to the reference. -/
structure Family (θ : Turf) (γ : ℕ) (P : ℝ) (k : ℕ) (s : Setup) (u : U)
    (β : ℝ) (R : Reader d) (indices : ι → ℕ) (y : ι → V d)
    (δ C σ : ℝ) (v : ι → U) : Prop where
  frame (i) : Frame θ γ P k s (v i) β R
  root (i) : Root γ P k s u (v i)
  size (i) : Iso k univ (v i - u) (C * σ)
  zero (i) : σ = 0 ∨ y i = 0 → v i = u
  all {w : U} : Root γ P 600000 s u w →
    Iso 600000 univ (w - u) δ → ∃ i, w = v i
  action (i) : ‖(ret γ P β s (v i)).action R - 1‖ ≤ C * σ
  index (i) : 0 < σ → ReturnIndex (indices i) ((ret γ P β s (v i)).action R)
  det_pos (i) : 0 < ((ret γ P β s (v i)).action R).det
  det_inj : 0 < σ → Function.Injective (fun i => ((ret γ P β s (v i)).action R).det)

class API : Prop where
  solve {d : ℕ} {ι : Type} [Finite ι]
      {A : V d →L[ℝ] V d} {Q : V d →L[ℝ] V d →L[ℝ] V d}
      {indices : ι → ℕ} {y : ι → V d} {θ γ P k s u β} {R : Reader d}
      (center : Center θ γ P k s u β R Q)
      (design : RootDesign A Q indices y)
      {σ : Hy ℝ} (nn : Ev (0 ≤ σ)) (hσ : σ ≺₀ 1)
      {s' : Hy Setup} {u' : Hy U} (close : Close P k s u s' u')
      (linear : ‖(ret γ P β s' u').action R - 1 - σ • A‖ ≺₀ σ) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ),
      Ev (∃ v, Family θ γ P (k - 2000) s' u' β R indices y δ C σ v)

namespace Center

export API (solve)
end Center

variable {θ : Turf} {γ k : ℕ} {P β : ℝ} {s : Setup} {u w : U} {v : ι → U}
  {R : Reader d} {indices : ι → ℕ} {y : ι → V d} {δ C σ : ℝ}

theorem Root.of_le (h : Root γ P k s u w) {j : ℕ} (hle : j ≤ k) : Root γ P j s u w :=
  { h with tube := h.tube.of_le hle }

theorem Family.mono (h : Family θ γ P k s u β R indices y δ C σ v)
    (hσ : 0 ≤ σ) {δ' C' : ℝ} (hd : δ' ≤ δ) (hc : C ≤ C') :
    Family θ γ P k s u β R indices y δ' C' σ v :=
  let le := mul_le_mul_of_nonneg_right hc hσ
  { h with
    all := fun hr hi => h.all hr (Iso_valid.mono hi hd)
    size := fun i => Iso_valid.mono (h.size i) le
    action := fun i => (h.action i).trans le }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.PeriodBranch
