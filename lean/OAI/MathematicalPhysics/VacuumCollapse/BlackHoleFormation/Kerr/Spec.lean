module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Bnorm
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Exterior evolution for VI

Contract used for both headline theorems of VI. We use an evolution from
a hyperboloidal slice for the long-time estimates. Input is given as an
open spacetime slab about that slice. The coordinates may already have
been adapted to the cylinder on that slab; no constraint reconstruction
by the caller of this theorem is needed.

* `InSlab`, `Cylinder`: open sets in coordinate space; `z 0` is time.
  `x z` is the defining function, inverse radius.
* All norms are on the **compactified** metric. Use only in a neighborhood
  of Schwarzschild, so small enough errors automatically give Lorentzian
  signature and spacelike slices.
* Input approximable by smooth vacuum metrics in the stated norm.
  No extension needs to be supplied beyond null infinity.
* Output in the same coordinates. Its metric approximates Kerr with
  instantaneous parameters `path t`, with an integrable error even at
  infinity (in zeroth order, with conormal derivatives). Thus the estimates
  are strong enough to control the optics in this gauge.
* Output can be chosen as a function of the slab metric, Lipschitz when
  the target parameter in the initial comparison is fixed.
* Only fixed finite output regularity is used; sufficiently many initial
  derivatives are taken relative to it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped Extensions.Matrix

open Filter Set
open scoped Topology ContDiff
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

def InSlab : Set (V 4) :=
  {z | z 0 ∈ Ioo (-0.01) 0.01 ∧ x z ∈ Ioo 0 0.51}

def Cylinder : Set (V 4) :=
  {z | -0.01 < z 0 ∧ x z ∈ Ioo 0 0.500001}

def physical (g : V 4 → Mat 4 4) (z : V 4) : Mat 4 4 :=
  ((x z)^2)⁻¹ • g z

structure VacuumOn (k : ℕ∞ω) (D : Set (V 4)) (g : V 4 → Mat 4 4) : Prop where
  smooth : ∀ z ∈ D, ContDiffAt ℝ k g z
  symm : ∀ z ∈ D, (g z).IsSymm
  ricci : ∀ z ∈ D, Coord.ricci (physical g) z = 0

def speedX (g : V 4 → Mat 4 4) (z : V 4) : ℝ :=
  fderiv ℝ x z (Coord.gradUp g x z)

def InClose (k : ℕ) (g g' : V 4 → Mat 4 4) (δ : ℝ) : Prop :=
  ∀ z ∈ InSlab, bnorm2 k 0.5 (g - g') z ≤ δ

def OutClose (k : ℕ) (g g' : V 4 → Mat 4 4) (ε : ℝ) : Prop :=
  ∀ z ∈ Cylinder, bnorm2 k 0.875 (g - g') z ≤ ε

structure Input (k : ℕ) (p : V 4) (g : V 4 → Mat 4 4) (δ : ℝ) : Prop where
  smooth : ∀ z ∈ InSlab, ContDiffAt ℝ (k + 2) g z
  close : InClose k g (Model.g p) δ
  approx : ∀ η : ℝ, 0 < η → ∃ g', VacuumOn ∞ InSlab g' ∧ InClose k g' g η

def decay (t : ℝ) : ℝ := (1 + |t|) ^ (-0.01 : ℝ)

structure Motion where
  path : ℝ → V 4
  final : V 4
  env : ℝ → ℝ

structure Settles (k : ℕ) (p : V 4) (g : V 4 → Mat 4 4) (m : Motion) (ε : ℝ) : Prop where
  vacuum : VacuumOn (k + 2) Cylinder g
  close : OutClose k g (Model.g p) ε
  smooth : ContDiff ℝ 1 m.path
  near : ∀ t, ‖m.path t - p‖ ≤ ε
  final_near : ‖m.final - p‖ ≤ ε
  limit : ∀ t, 0 ≤ t → ‖m.path t - m.final‖ ≤ ε * decay t
  rate : ∀ t, ‖deriv m.path t‖ ≤ m.env t
  env_cont : Continuous m.env
  env_nonneg : ∀ t, 0 ≤ m.env t
  env_le : ∀ t, m.env t ≤ ε * decay t
  env_slow : ∀ t s, m.env t ≤ Real.exp (0.001 * |t - s|) * m.env s
  env_integral : ∀ t, 0 ≤ t → (∫ s in (0 : ℝ)..t, m.env s) ≤ ε
  conormal : ∀ z ∈ Cylinder,
    bnorm k (g - Model.g (m.path (z 0))) z ≤ m.env (z 0)
  two : ∀ z ∈ Cylinder,
    bnorm2 k 0.875 (g - Model.g (m.path (z 0))) z ≤ ε * decay (z 0)
  inward : ∀ z ∈ Cylinder,
    |speedX g z - speedX (Model.g (m.path (z 0))) z| ≤ x z * m.env (z 0)

class StabilityAPI : Prop where
  evolve (k : ℕ) :
    ∃ (n : ℕ) (C δ : ℝ), k ≤ n ∧ 0 < C ∧ 0 < δ ∧
    ∀ p : V 4, ‖p‖ ≤ δ →
      ∃ E : (V 4 → Mat 4 4) → (V 4 → Mat 4 4),
        (∀ g η, η ≤ δ → Input n p g η →
          (∀ z ∈ Cylinder, z 0 < 0.001 → E g z = g z) ∧
          ∃ m, Settles k p (E g) m (C * η)) ∧
        ∀ g g' η, Input n p g δ → Input n p g' δ →
          InClose n g g' η → OutClose k (E g) (E g') (C * η)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
