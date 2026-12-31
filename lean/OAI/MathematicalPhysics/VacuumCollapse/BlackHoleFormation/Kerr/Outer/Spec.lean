module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Hist.Hist
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Bnorm
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Thread.Thread
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CoreAPI

/-!
# Evolution from a gauged germ

The smooth raw-field problem corresponding to the exterior solver. Its
initial data include a spacetime solution *germ* at the base slice (not
just constrained spatial data); this is convenient both in constructing
the solution and in using the result for spacetime gluing. The germ need
not be defined near the boundary at infinity. The reference Kerr parameter
is fixed in each invocation and in each pair comparison.

We ask for no uniqueness and no parametric differentiability -- just a
solution operator Lipschitz in suitable norms. The estimates are for error
fields already subtracting Kerr with the evolving parameter, not for the
full fields; parameter displacement and velocity are estimated separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Filter Set SmoothBranching.CEFE
open scoped Topology ContDiff

/-- Cylinder including the inner wall but not scri. -/
def full : Set (V 4) := {z | 0 ≤ z 0 ∧ x z ∈ Ioc 0 0.50001}

def base : Set (V 4) := {z | z 0 = 0 ∧ x z ∈ Ioc 0 0.50001}

/-- Solution near the base, in the Kerr time gauge. -/
def Germ (p : V 4) (u : V 4 → Raw) : Prop :=
  ∀ z ∈ base, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ u y ∧ unsplitAt u y 0 = 0 ∧
    (u y).I = Model.I y ∧
    applyT (sp (Thread.X y)) (u y).A =
      applyT (sp (Thread.X y)) (Model.raw p y).A

/--
Initial bounds on a raw field difference. The a-priori estimates use
only quantitative data on the base itself. The weight on `A` allows
mild a priori blowup in its Schouten slot.
-/
structure Small (N : ℕ) (du : V 4 → Raw) (b : ℝ) : Prop where
  e : ∀ z ∈ base, bnorm N (fun y => legs (du y).A) z ≤ b
  lam : ∀ z ∈ base, bnorm N (fun y i => ((du y).A i).lam) z ≤ b
  gam : ∀ z ∈ base, bnorm N (fun y i => ((du y).A i).γ) z ≤ b
  a : ∀ z ∈ base, (x z) ^ (0.5 : ℝ) * bnorm N (fun y => (du y).A) z ≤ b
  r : ∀ z ∈ base, (x z) ^ (1.5 : ℝ) * bnorm N (fun y => (du y).r) z ≤ b

/-- Output extends the germ. -/
structure Solves (p : V 4) (u : V 4 → Raw) (h : Hist) : Prop where
  eq : ∀ z ∈ base, h.u =ᶠ[𝓝 z] u
  near : ∀ z ∈ full, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ h.u y ∧ unsplitAt h.u y 0 = 0 ∧
    (h.u y).I = Model.I y ∧ (h.u y).cof.det ≠ 0
  smooth : ∀ t : ℝ, 0 ≤ t → ContDiffAt ℝ ∞ h.p t
  start : ∀ t ∈ Icc (0:ℝ) 1, h.p t = p

def perr (h : Hist) (t : ℝ) := h.p t - h.p 0

/--
Uniform-in-time score. Here and in `fast`, `a` denotes the connection
error (or difference of errors), `q` the parameter displacement (or
difference of displacements).
-/
def slow (k : ℕ) (a : V 4 → Frm TAlg) (q : ℝ → V 4) (z : V 4) : ℝ :=
  max ‖q (z 0)‖ ((1 + z 0) ^ (0.01 : ℝ) *
    max (bnorm k a z) (bnorm2 k 0.875 (legs ∘ a) z))

/-- Integrable control via weighted ℓ². -/
def fast (k : ℕ) (a : V 4 → Frm TAlg) (q : ℝ → V 4) (z : V 4) : ℝ :=
  (1 + z 0) ^ (9/16 : ℝ) *
    max (jnorm k (deriv q) (z 0))
      (max (bnorm k (legs ∘ a) z) (bnorm k (fun y i => (a y i).lam) z))

/-- `slow` uniformly bounded; `fast` has a square-summable majorant
over consecutive 32-unit time blocks. -/
structure Estimate (s : Set (V 4)) (k : ℕ) (a : V 4 → Frm TAlg) (q : ℝ → V 4)
    (b : ℝ) : Prop where
  uniform : ∀ z ∈ s, slow k a q z ≤ b
  blocks : ∃ e : ℕ → ℝ, (∀ i, 0 ≤ e i) ∧
    (∀ n, ∑ i ∈ Finset.range n, (e i)^2 ≤ b^2) ∧
    ∀ (i : ℕ) (z : V 4), z ∈ s → z 0 ∈ Icc (32*(i:ℝ)) (32*(i:ℝ)+32) → fast k a q z ≤ e i

class GermSolverAPI : Prop where
  solve (k : ℕ) :
    ∃ (N : ℕ) (C δ : ℝ), k ≤ N ∧ 0 < C ∧ 0 < δ ∧
    ∀ p : V 4, ‖p‖ ≤ δ → ∃ f : (V 4 → Raw) → Hist,
      (∀ u, Germ p u → Small N (u - Model.raw p) δ →
        Solves p u (f u) ∧
        ∀ b : ℝ, 0 < b → Small N (u - Model.raw p) b →
          Estimate full k (Hist.errA (f u)) (perr (f u)) (C*b)) ∧
      ∀ u v, Germ p u → Germ p v →
        Small N (u - Model.raw p) δ → Small N (v - Model.raw p) δ →
        ∀ b : ℝ, 0 < b → Small N (u - v) b →
          Estimate full k (Hist.errA (f u) - Hist.errA (f v)) (perr (f u) - perr (f v)) (C*b)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer
