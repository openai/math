module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.API

/-!
# Two auxiliary kernel interfaces

* `PointAPI`: quantitative zeroth-order and rough first-order estimates
  near a single point (as a consequence of basic device estimates).
* `CutoffAPI`: a local Ricci estimate for cutting off a metric increment
  (to help check hypotheses of the low-amplitude regime).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel

set_option autoImplicit false

@[expose] public section
noncomputable section

open Bichar Ultra Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise

local notation "X" => V 4
local notation "P" => V 3

structure PointData (s : Scale) (g₀ g₁ : Met) (D : X → ℝ) (x : X) : Prop where
  sliced₀ : Sliced (g₀ x)
  sliced₁ : Sliced (g₁ x)
  det : s.K⁻¹ ≤ |(g₀ x).det|
  inv : s.K⁻¹ ≤ |(g₀ x)⁻¹ 0 0|
  cd₀ : ContDiffAt ℝ 60 g₀ x
  cd₁ : ContDiffAt ℝ 60 g₁ x
  jet : jnorm 60 g₀ x ≤ s.K
  osc : jnorm 50 (boost s.r (osc s g₀ g₁) x) 0 ≤ s.K
  ric : jnorm 50 (boost s.r (ricDiff g₀ g₁) x) 0 ≤ s.K
  D_cd : ContDiffAt ℝ 60 D x
  D_lower : s.K⁻¹ ≤ D x
  D_jet : jnorm 60 D x ≤ s.K

def LocalData (s : Scale) (g₀ g₁ : Met) (D : X → ℝ) (x : X) : Prop :=
  ∀ y, ‖y - x‖ ≤ 2 * s.r ^ (0.09 : ℝ) → PointData s g₀ g₁ D y

structure PointBounds (m : ℕ) (s : Scale) (g₀ g₁ : Met) (D : X → ℝ)
    (c : Corr) (x : X) : Prop where
  regular : c.Regular 2 x
  high {k : ℕ} : (∀ y, ‖y - x‖ ≤ 2 * s.r ^ (0.09 : ℝ) →
      High k g₀ g₁ D (fun _ => s.r) y) → c.Regular k x
  fwd (p : P) : ‖c.fwd x p - p‖ ≤ s.K⁻¹ * ‖p‖
  bwd (p : P) : ‖c.bwd x p - p‖ ≤ s.K⁻¹ * ‖p‖
  value {p : P} (hl : s.K⁻¹ ≤ ‖p‖) (hu : ‖p‖ ≤ s.K) :
    ‖fieldError g₀ g₁ c (atPhase x p)‖ ≤ s.K⁻¹
  deriv {p : P} (hl : s.K⁻¹ ≤ ‖p‖) (hu : ‖p‖ ≤ s.K) :
    ‖fderiv ℝ (fieldError g₀ g₁ c) (atPhase x p)‖ ≤ s.K ^ m

structure Pointwise (d : Device) (m : ℕ) : Prop where
  bounds {s : Scale} {g₀ g₁ : Met} {D : X → ℝ} {x : X} (hs : s.Good m) (hK : ↑m ≤ s.K)
      (h : LocalData s g₀ g₁ D x) :
    PointBounds m s g₀ g₁ D (d.statCorr g₀ g₁ s D) x

class PointAPI : Prop where
  exists_order : ∃ m, Pointwise device m

def pointOrder : ℕ := Classical.epsilon (Pointwise device)

theorem pointwise [PointAPI] : Pointwise device pointOrder :=
  Classical.epsilon_spec PointAPI.exists_order

/-- If `g₁` differs from a background `g₀` by an increment of size
`A * r` (also for enough boosted derivatives), then a Ricci difference
estimate of size `A` is preserved upon smoothly cutting off the increment. -/
class CutoffAPI : Prop where
  cutoff {b : Budget} {n : ℕ} {r A : Hy ℝ} {g₀ g₁ g₂ : Hy Met}
      {χ : Hy (X → ℝ)} {x : Hy X}
      (hp : Ev (0 < r)) (hr : r ≺[b] 1) (ha : A ≲[b] 1)
      (hs : Ev (∀ᶠ y in 𝓝 x, (g₀ y).IsSymm ∧ (g₁ y).IsSymm))
      (hd : (g₀ x).det ≐[b] 1)
      (hj : JetAt b (n + 2) 1 g₀ x)
      (hc : JetAt b (n + 2) 1 χ x)
      (hg : Ev (ContDiffAt ℝ (n + 2 : ℕ) g₁ x))
      (hi : jnorm (n + 2) (boost r (g₁ - g₀) x) 0 ≲[b] (A * r))
      (hric : jnorm n (boost r (ricDiff g₀ g₁) x) 0 ≲[b] A)
      (he : Ev (∀ᶠ y in 𝓝 x, g₂ y = g₀ y + χ y • (g₁ y - g₀ y))) :
    BoostJet b n r A (ricDiff g₀ g₂) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel
