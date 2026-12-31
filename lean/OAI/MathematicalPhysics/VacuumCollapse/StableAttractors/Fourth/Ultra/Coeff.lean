module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthUltraNorm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleAlgebra

/-!
# Fourier on smooth slice fields

For complex-valued arrays, `coeff` identifies smooth fields with `Fast`
sequences, `synth` is its inverse there, and the last two lemmas compare `H`
to sequence norms of the coefficients (one sequence per component).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Slab Torus

variable {ι : Type} [Fintype ι]

theorem test (u : Sp (ι → ℂ)) (i : ι) : Test (fun x => u x i) :=
  ⟨fun x k => congrFun (u.per x k) i, contDiff_pi.mp u.smooth i⟩

/-- Fourier analysis. -/
def coeff : Sp (ι → ℂ) →ₗ[ℂ] ι → D 3 where
  toFun u i := fc fun x => u x i
  map_add' u v := funext fun i => fc_add (test u i).integrable (test v i).integrable
  map_smul' c u := funext fun i => fc_smul c (fun x => u x i)

theorem coeff_apply (u : Sp (ι → ℂ)) (i) :
    coeff u i = fc (fun x => u x i) := by rw [coeff]; rfl

theorem coeff_injective : Function.Injective (coeff (ι := ι)) := by
  intro u v h
  refine SM.ext fun x => funext fun i => ?_
  exact congrFun (eq_of_fc_eq
    (test u i).per (test u i).continuous
    (test v i).per (test v i).continuous (congrFun h i)) x

theorem fast_coeff (u : Sp (ι → ℂ)) (i : ι) : Fast (coeff u i) :=
  (test u i).fast

private theorem hasSynth :
    ∃ s : (ι → D 3) →ₗ[ℂ] Sp (ι → ℂ), s.comp coeff = LinearMap.id :=
  coeff.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr coeff_injective)

/-- A linear continuation of synthesis from rapidly decreasing coefficients. -/
def synth : (ι → D 3) →ₗ[ℂ] Sp (ι → ℂ) := hasSynth.choose

@[simp] theorem synth_coeff (u : Sp (ι → ℂ)) : synth (coeff u) = u :=
  LinearMap.congr_fun hasSynth.choose_spec u

theorem coeff_synth {v : ι → D 3} (hv : ∀ i, Fast (v i)) :
    coeff (synth v) = v := by
  let u : Sp (ι → ℂ) := {
    val x i := syn (v i) x
    smooth := contDiff_pi.mpr fun i => (hv i).test.reg
    per x k := funext fun i => (hv i).test.per x k }
  have h : coeff u = v := funext fun i => (hv i).fc_syn
  rw [← h, synth_coeff]

open scoped Real

theorem coeff_bd (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Sp (ι → ℂ)) (i : ι),
      (tor 3).Bd n (coeff u i) (C * H n u) := by
  refine ⟨_, writeCost_nonneg 3 n, fun u i => ?_⟩
  rw [coeff_apply]
  have hu := (u.has n).hOn (Metric.isBounded_ball (x := (0 : X 3)) (r := 2 * π))
  have hi := (hu.mem.apply i).bd_fc (test u i).per
  exact hi.mono (mul_le_mul_of_nonneg_left ((u.memH n).norm_apply i) (writeCost_nonneg ..))

theorem H_le_coeff (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Sp (ι → ℂ)) (r : ℝ),
      (∀ i, (tor 3).Bd n (coeff u i) r) → H n u ≤ C * r := by
  refine ⟨Fintype.card ι * readCost 3 n π,
    mul_nonneg (Nat.cast_nonneg _) (readCost_nonneg ..), fun u r hr => ?_⟩
  rw [mul_assoc, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  apply (u.memH n).norm_pi.trans
  refine Finset.sum_le_sum fun i _ => ?_
  have h := (hr i).hNorm_reprD (cube_subset_ball 3)
  rw [coeff_apply, reprD_fc (test u i).per (test u i).continuous] at h
  exact h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra
