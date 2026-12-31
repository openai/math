module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Integral

/-!
# Local price per frequency
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]

namespace Chart
variable (A : Chart P) {n : ℕ} {I : Band}

def fiber (c : Local P n) (r : ℝ) : ℝ :=
  A.localVol c * (r ^ (dim n + 1))⁻¹

def rateFn (s d : Local P n) (r : ℝ) : ℝ := A.fiber (r • s + d) r

theorem integral_fiber (c : Local P n) (I : Band) :
    I.integral (A.fiber c) = A.localVol c * I.mass (dim n) :=
  I.integral_const_mul _ _

theorem fiber_mono {r : ℝ} (hr : 0 < r) {c d : Local P n} (h : c ≤ d) :
    A.fiber c r ≤ A.fiber d r :=
  mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun _ _ => le_max_right ..)
      (fun i _ => max_le_max (A.lw_mono i h) le_rfl)) (by positivity)

theorem continuousOn_fiber (hi : I.Pos) (c : Local P n) :
    ContinuousOn (A.fiber c) I.range :=
  continuousOn_const.mul (hi.continuousOn_inv_pow _)

theorem continuousOn_rateFn (hi : I.Pos) (s d : Local P n) :
    ContinuousOn (A.rateFn s d) I.range := by
  unfold rateFn fiber localVol
  simp only [map_add, map_smul, smul_eq_mul]
  exact ContinuousOn.mul (by fun_prop) (hi.continuousOn_inv_pow _)

theorem continuous_integral_rateFn (hi : I.Pos) (s d e : Local P n) :
    Continuous (fun ε : ℝ => I.integral (A.rateFn s (d + ε • e))) := by
  apply continuous_integral hi (fun ε : ℝ => A.rateFn s (d + ε • e))
  change ContinuousOn (fun p : ℝ × ℝ => A.rateFn s (d + p.1 • e) p.2) _
  simp only [rateFn, fiber, localVol, map_add, map_smul, smul_eq_mul]
  exact ContinuousOn.mul (by fun_prop)
    ((continuousOn_snd.pow _).inv₀ (fun _ h => pow_ne_zero _ (ne_of_gt h)))

end Chart

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
