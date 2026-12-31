module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.TransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRayDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Compact
public import Mathlib.Basic.Real.Sign

/-!
# Damping in Hamilton time

Amplitude weight transfer as in SB Zb2.1. In the formula, `s` is a
residual order. The outgoing condition is imposed only at the start.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping

set_option autoImplicit false

open Cyl Ultra Real Set
open scoped Matrix

def pcar (g : Fabric) (z : V 4 × V 4) : ℝ :=
  rad z.1 * bil (met g z.1)⁻¹ z.2 z.2 / rad z.2

def HamiltonBound (c C : ℝ) (k : ℕ) (g : Fabric) : Prop :=
  ∀ (T : ℝ) (z : ℝ → V 4 × V 4),
    (∀ t ∈ Icc 0 1, z t ∈ X ×ˢ X) →
    (∀ t ∈ Icc 0 1, HasDerivAt z (T • Micro.hamVF (pcar g) (z t)) t) →
    pcar g (z 0) = 0 →
    -c * rad (z 0).1 * rad (z 0).2 ≤
      Real.sign T * (z 0).1 0 * ((met g (z 0).1)⁻¹ *ᵥ (z 0).2) 0 →
    ∀ s ∈ Icc 0 (k : ℝ), rad (z 0).1 / rad (z 1).1 *
      ((rad (z 1).1 * rad (z 1).2) / (rad (z 0).1 * rad (z 0).2)) ^ (s + 1 / 2) ≤
        C * exp (-c * |T|)

class HamAPI : Prop where
  hamilton {g : Hy Fabric} {k : ℕ} :
    Modeled (Damped k) g → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      Ev (∀ j : ℤ, HamiltonBound c C k (recenter j g))

  hamilton_compact {K : Set Fabric} {k : ℕ} :
    (cdGauge 2).Compact K →
    (∀ g ∈ K, Damped k g ∧ ∃ p, 0 < p ∧ Echo p g) →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g ∈ K, ∀ j : ℤ, HamiltonBound c C k (recenter j g)

export HamAPI (hamilton hamilton_compact)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping
