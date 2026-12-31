module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterCoreLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM

/-!
# Readout on a print frame
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Prism

set_option autoImplicit false

open scoped Est
open Fifth ER

/-- Helper for using matrix bounds after casting entries, with `est` or `bdrew`. -/
def complexRows {n : ℕ} (A : Mat n 4) : Fin n → Fin 4 → ℂ := fun i j => A i j

theorem bd_C {n : ℕ} {A : ℋ (Mat n 4)} {d : ℝ} (ha : K.Bd d A) : K.Bd d (complexRows A) := by
  refine .pi fun i => .pi fun j => ?_
  intro c hc
  simpa [complexRows] using ((ha.coord i).coord j) c hc

theorem cast_C {n : ℕ} (A : Mat n 4) (i : Fin n) (j : Fin 4) : (A i j : ℂ) = complexRows A i j := rfl

/-- `printPol` as a linear map. -/
def detector (E : Canon.PolFrame) (x : X 4) : Ten ℂ →L[ℂ] Amp :=
  LinearMap.toContinuousLinearMap {
    toFun := printPol E x
    map_add' := fun u v => by
      funext h
      cases h <;>
        simp only [printPol, Canon.plus, Canon.minus, Pi.add_apply, unpack, add_mul,
          Finset.sum_add_distrib, add_div]
    map_smul' := fun c u => by
      change _ = c • _
      funext h
      cases h <;>
        simp only [printPol, Canon.plus, Canon.minus, Pi.smul_apply, unpack, smul_eq_mul,
          mul_assoc, ← Finset.mul_sum, mul_div_assoc]
  }

theorem detector_bd {x : ℋ (X 4)} {E : ℋ Canon.PolFrame} (he : K.Bd 0 (E.e x)) :
    K.Bd 0 (detector E x) := by
  refine .of_clm fun v hv => .pi fun j => ?_
  change K.Bd _ (printPol E x v j)
  cases j <;> simp only [printPol, Canon.plus, Canon.minus, unpack, cast_C] <;>
    est [bd_C he] <;> norm_num

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Prism
