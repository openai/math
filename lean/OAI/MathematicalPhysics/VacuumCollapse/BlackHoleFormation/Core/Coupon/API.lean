module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Toll.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.SphereListen

/-!
# Universal price and polar gates

We tune an implant of radius `d` with duration of order `d^(-m)`, where
`m=100*n`. Fix target price `χ`, per unit chamber time,
much larger than `d^(2*n)`.

Here is a criterion `Rates` giving cost of **every** ray in one turn
very close to target, controlling angular distortion, strictly increasing
height in backward time between caps, and giving strong repulsion at the
south cap.

There are standard-size conditions off both poles, and limiting
profiles of angular velocity and price at infinitesimal scales near
either pole.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Coupon

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix

open Set Filter SmoothBranching.Geometry SmoothBranching.Bichar Toll Listen SmoothBranching.Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

@[expose] public section
open SmoothBranching

/-- Ambient extension of angular velocity from the sphere. -/
def wind (g : Met) (h : Sheet) (q : ℝ × V 3) :=
  (actual g h q.1 (angle q.2)).2

/-- Cap observation at scale `s`, time `t`. -/
def zoom (n : ℕ) (χ : ℝ) (g : Met) (h : Sheet) (p : Bool) (s t : ℝ) (y : V 2) :=
  let a := actual g h t (capP p (s • y))
  ((s^(2*n))⁻¹ • (a.1 - χ), (s^(100*n+1))⁻¹ • row a.2)

structure Rates (n : ℕ) (d T χ : Hy ℝ) (g : Hy Met) (h : Hy Sheet) : Prop where
  pos : 0 < n
  tiny : Near (𝓝[>] 0) d
  period : Ev (T = (d^(100*n))⁻¹)
  high : Near atTop (χ / d^(2*n))
  valid : Ev (h.Valid g)
  cd : Ev (∀ q, rad q.2 = 1 → ContDiffAt ℝ 1 (wind g h) q)
  belt (q : Hy (ℝ × V 3)) (x) :
    Ev (rad q.2 = 1) → Near (𝓝 x) q.2 → |x 2| < 1 →
      (∃ c > 0, Ev (c ≤ (actual g h q.1 q.2).2 2)) ∧
      (∃ C, Ev (|(actual g h q.1 q.2).1 - χ| ≤ C)) ∧
      (∃ C, Ev (‖fderiv ℝ (wind g h) q‖ ≤ C))
  cap (p : Bool) (s t : Hy ℝ) (α) :
    Near (𝓝[>] 0) s → Ev (d ≤ s) → α ∈ Icc (0:ℝ) 1 → Near (𝓝 α) (d / s) →
      ∃ u, TendsCOn 1 uf (fun _ => zoom n χ g h p s t) u univ ∧
      (∀ y, rad y = 1 → mark p * (y ⬝ᵥ (u y).2) < 0) ∧
      (α = 1 → p = false → ∀ y, rad y ≤ 1 →
        dist (fderiv ℝ (fun z => (u z).2) y) ((100:ℝ) • ContinuousLinearMap.id ℝ (V 2)) < 1)

class API : Prop where
  earn {n : ℕ} {d T χ : Hy ℝ} {g : Hy Met} {h : Hy Sheet} (r : Rates n d T χ g h) :
    Ev (Coupon (χ * T) (-height d) g h 0 (-T) ∧
      ∀ t x, rad x = 1 → x 2 ∈ Icc (-height d) (height d) → 0 < (actual g h t x).2 2)

namespace Rates
export API (earn)
end Rates

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Coupon
