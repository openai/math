module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTransform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import Mathlib.MeasureTheory.Function.LocallyIntegrable

-- internal

/-!
# Principal symbol on an inverse transform
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open MeasureTheory

public theorem principal_ift {d : ℕ} {f : X d → ℂ} (a : Mat d)
    (hc : Continuous f) (hs : HasCompactSupport f) (x : X d) :
    ∑ i, ∑ j, a i j • pds [i, j] (ift f) x =
      ift (fun ξ => (-a.bil ξ ξ) • f ξ) x := /-impl-/ by
  have int {r : X d → ℝ} (h : Continuous r) : Integrable (fun ξ => r ξ • f ξ) :=
    (h.smul hc).integrable_of_hasCompactSupport hs.smul_left
  simp only [Mat.bil, ← Finset.sum_product', ← Finset.sum_neg_distrib, Finset.sum_smul, ift_eq _ x]
  rw [ft_sum _ (fun _ _ => int (by fun_prop)), Finset.sum_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ _
  rw [pds_ift _ (int (continuous_br.pow _)), ift_eq, smul_comm]
  congr 1
  refine (congrFun (ft_smul (a i j) _).symm _).trans ?_
  congr 2
  funext ξ
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Complex.real_smul,
    Complex.ofReal_neg, Complex.ofReal_mul]
  linear_combination (a i j * ξ i * ξ j * f ξ) * Complex.I_mul_I

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
