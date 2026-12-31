module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysBasic

/-!
# Sampling a single-scale kernel

A consequence of Poisson summation. See also `CapSys.API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Micro Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

class SnapFleetTorus : Prop where
  /-- Lattice synthesis loses at most sixteen orders of decay.
  The bound uses distance to the lattice. -/
  osc_decay {m n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      [FiniteDimensional ℂ E] {b : Budget} {A p : Hy ℝ} {f : Hy (V m → E)}
      (h : Fleet b A (n+16) f) (hm : m ≤ 4) (hp : Ev (1 ≤ p)) (x : Hy (V m)) :
    ‖∑' k, osc k x • f (p⁻¹ • Micro.freq k)‖ ≲[b] A * p ^ m / (1 + p * ‖intoCube x‖)^n

  osc_summable {m n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      [FiniteDimensional ℂ E] {b : Budget} {A : Hy ℝ} {f : Hy (V m → E)}
      (h : Fleet b A n f) (hn : m < n) :
    Ev (∀ p : ℝ, 0 < p → ∀ x : V m, Summable (fun k => osc k x • f (p⁻¹ • Micro.freq k)))

namespace Fleet
export SnapFleetTorus (osc_decay osc_summable)
end Fleet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
