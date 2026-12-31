module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Enclosed

/-!
# Outer part of the gauge

The exact cylinder coordinates on the static tail through the face. Also
a matching seam germ in isotropic spacetime coordinates, compatible with
reversal. For the construction of the chart, cf. PRS V.A.2, VI.A.1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge

set_option autoImplicit false

@[expose] public section
noncomputable section

open CapWing Real Set Filter
open scoped ContDiff Topology

/-- Local properties through the static tail. -/
structure TailAt (R : ℝ) (L : V 4 → V 4) (p : V 4) : Prop where
  smooth : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ L q
  speed : 0 < (fderiv ℝ L p (Pi.single 0 1)) 0
  temporal {h : V 4} : 0 < h 0 → bil ((Quiet.edge 1 R).g p) h h ≤ 0 → 0 < (fderiv ℝ L p h) 0
  slice {h : V 4} : h ≠ 0 → (fderiv ℝ L p h) 0 = 0 → 0 < sp h ⬝ᵥ sp (fderiv ℝ L p h)
  radial : ∃ c : ℝ, 0 < c ∧ sp (L p) = c • sp p
  base : L p 0 = 0 ↔ depth R p = 0
  fit : L p ∈ half
  face : L p 0 + rad (sp (L p)) = π ↔ (Quiet.edge 1 R).Ω p = 0
  exact_end : EndChart R p (L p)

/-- Exact chart on the wedge tail, with a matching preliminary seam chart. -/
structure Tail (R : ℝ) where
  M : ℝ
  large : 10 * R < M
  L : V 4 → V 4
  onTail {p} : p ∈ wedge R → M ≤ rad (sp p) → TailAt R L p
  shrinks {ε : ℝ} : 0 < ε → ∃ N, ∀ p ∈ wedge R, N ≤ rad (sp p) → π - ε < rad (sp (L p))
  /-- A face sign useful for preserving the radial test. -/
  early {p h : V 4} : 10 * R ≤ rad (sp p) → p 0 = Static.B 1 R (sp p) →
    0 < sp p ⬝ᵥ sp h → 0 ≤ fderiv ℝ (Quiet.edge 1 R).Ω p h →
    h 0 < 0 ∧ (M ≤ rad (sp p) → (fderiv ℝ L p h) 0 < 0)
  A : V 4 → V 4
  f : V 3 → V 3
  smooth : ContDiff ℝ ∞ A
  core : A =ᶠ[𝓝 0] id
  flip (p) : A (orient false p) = orient false (A p)
  base (x) : A (tx 0 x) = tx 0 (f x)
  time (x) : ∃ c : ℝ, 0 < c ∧ ∀ h, (fderiv ℝ A (tx 0 x) h) 0 = c * h 0
  f_smooth : ContDiff ℝ ∞ f
  f_pos (x) {v} : v ≠ 0 → 0 < v ⬝ᵥ fderiv ℝ f x v
  f_zero (x) : f x = 0 ↔ x = 0
  f_fit (x) : rad (f x) < π
  germ {x} : M ≤ rad x → L =ᶠ[𝓝 (CapWing.base R x)] A ∘ Static.Ξ 1 ∘ Static.bend 1 R

class TailAPI : Prop where
  endChart {R : ℝ} : 20000 < R → Nonempty (Tail R)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge
