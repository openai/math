module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.IVSquareHub
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine.Border.Defs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.PeriodBranch.Chart

open Stabilization

/-!
# Nonlinear Lyapunov-Schmidt chart by periodic chamber solve

A border for the return problem that is invertible at a reference hub
also gives an exact parametrized nonlinear problem. The knobs in the
forcing act as output residual coordinates, the observations as input.
Uniqueness and the estimates will have more regularity to spare than
we need to analyze these finite-dimensional equations; e.g., we can
compute variations by unsolving the returned fields.

This file treats a fixed torus chamber with homogeneous support condition.
Scene and base field can also vary, with no compatibility on their residual;
the chart studies *differences* of residual.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

open Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor

variable {d : ℕ}

structure Equation (γ : ℕ) (P : ℝ) (x : Cell) (B : Machine.Border SymIx d)
    (k : ℕ) (a : V d) (w : U) (b : V d) : Prop where
  tube : x.shop.Tube P k w
  eval : (clip γ).eval x.scene (x.u + w) - (clip γ).eval x.scene x.u = B.emit b
  read : B.read w = a

structure TinySol (γ : ℕ) (P : ℝ) (x : Hy Cell) (B : Machine.Border SymIx d)
    (k : ℕ) (a : Hy (V d)) (w : Hy U) (b : Hy (V d)) : Prop where
  eqn : Ev (Equation γ P x B k a w b)
  tiny : w ≺₀g[Iso k univ] 1

structure Fit (γ : ℕ) (P : ℝ) (h : Cell) (k : ℕ) (x : Hy Cell)
    (B : Machine.Border SymIx d) : Prop where
  near : HubNear γ P h k x
  torus : h.shop.Torus
  cold : Cold γ P h (k-40)
  reg : B.Regular h.shop P 32
  noKernel : B.NoKernel (machine γ h) h.shop P 32
  emit (b) : h.shop.Tube P k (B.emit b)

class API : Prop where
  solve {γ P h k} {x : Hy Cell} {d : ℕ} {B : Machine.Border SymIx d}
      (g : Fit γ P h k x B) {a : Hy (V d)} (ha : ‖a‖ ≺₀ 1) :
    ∃ (w : Hy U) (b : Hy (V d)), TinySol γ P x B (k-100) a w b ∧ w ≲g[Iso (k-100) univ] ‖a‖
  diff {γ P h k} {x : Hy Cell} {d : ℕ} {B : Machine.Border SymIx d}
      (g : Fit γ P h k x B)
      {a a' : Hy (V d)} {w w' : Hy U} {b b' : Hy (V d)}
      (hw : TinySol γ P x B k a w b) (hw' : TinySol γ P x B k a' w' b') :
    w - w' ≲g[Iso (k-100) univ] ‖a - a'‖ ∧ ‖b - b'‖ ≲ ‖a - a'‖ ∧
      (Ev (a = a') → Ev (w = w' ∧ b = b'))

namespace Fit

export Chart.API (solve diff)
end Fit

variable {γ k : ℕ} {P : ℝ} {h : Cell} {x : Hy Cell} {B : Machine.Border SymIx d}
  {a b : Hy (V d)} {w : Hy U}

theorem TinySol.of_le (s : TinySol γ P x B k a w b) {j} (hle : j ≤ k) :
    TinySol γ P x B j a w b :=
  ⟨s.eqn.mono fun h => { h with tube := h.tube.of_le hle },
   s.tiny.map (.of_forall fun _ h => Iso_of_le h hle)⟩

theorem TinySol.zero : TinySol γ P x B k 0 0 0 :=
  ⟨.of_forall ⟨.zero, by rw [add_zero, sub_self, map_zero], map_zero _⟩,
    Iso_valid.evValid.zero⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.PeriodBranch.Chart
