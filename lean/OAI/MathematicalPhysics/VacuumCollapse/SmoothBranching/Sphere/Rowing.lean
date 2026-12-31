module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.End
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereRide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.API

/-!
# Rowing through rendered stations

After statistical realization of a CSS family and with a loop of parameters,
we build slow cycles in vacuum (`Ride`), preserving a chosen anchor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
@[expose] public section

open Stat Render Cyl World Ultra Geometry Set Filter
open scoped Topology

/-- Properties retained for the whole stationary family *without*
cycling its parameters: a ride at each limiting setting (constant-loop
case), and continuous dependence. Importantly, we ask for this at the
same, possibly very long, period as the cycling family. -/
structure Reserve (μ : Album) (L : ℕ) (p : Hy ℕ) (v : Hy (Par → Fabric)) : Prop where
  family : Ev (∀ a ∈ μ.K, Render.Reg (cut 0.202) p (v a) ∧ Wards (v a) ∧
    IsCd L (v a) ∧ TendsCOn L (𝓝[μ.K] a) v (v a) X)
  rides (a : Par) (u : Hy Par) : a ∈ μ.K → Ev (u ∈ μ.K) → Near (𝓝 a) u →
    ∃ (b : Hy Fabric) (c : Hy Bichar.Corr), Ride L p (v u) b c (fun _ => μ.g a)

class RowingAPI : Prop where
  row (L : ℕ) :
    ∃ k ≥ L, ∀ n ≥ k, ∀ μ : Album,
      μ.Good n → μ.α = cut 0.206 →
      (∀ a ∈ μ.K, IsCSS (μ.g a) ∧
        ∀ z ∈ ofI '' {u | rad (sp u) ∈ Icc 0.098 0.2035},
          Coord.ricci (met (μ.g a)) z ≠ 0) →
      ∀ f : ℝ → ℝ → Par,
      Continuous (Function.uncurry f) → (∀ t u, f t u ∈ μ.K) →
      (∀ t, Function.Periodic (f t) 1) → (∀ t u, f t (-u) = f t u) → (∀ u, f (-4) u = μ.a₀) →
      ∀ (M : Hy ℝ) (v : Hy Vacuum),
      Near atTop M → Ev (v.Good k Kernel.order μ M) →
      ∃ (p : Hy ℕ) (g : Hy (ℝ → Fabric)),
        Ev (0 < p ∧ g (-4) = v.h μ.a₀ ∧ ∀ t, Render.Reg (cut 0.202) p (g t) ∧ Wards (g t) ∧
          (cdGauge L).mem (g t) ∧ (cdGauge L).Tendsto g (𝓝 t) (g t)) ∧
        Reserve μ L p v.h ∧
        ∀ (t : ℝ) (u : Hy ℝ), Near (𝓝 t) u →
          ∃ (b : Hy Fabric) (c : Hy Bichar.Corr), Ride L p (g u) b c (fun a => μ.g (f t a))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
