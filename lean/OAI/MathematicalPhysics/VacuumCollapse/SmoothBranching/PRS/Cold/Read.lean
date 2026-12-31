module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Weight
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Scalar observations for outward chamber modes

We can work on a single period since the seam condition for a mode
fixes it for all time. The observation uses only field values (order zero)
and a real kernel; extension to complex modes commutes with conjugation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cold

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set MeasureTheory Storm

variable {I : Type} [Fintype I]

/-- Observe a complex field by pairing with a real kernel on one cell. -/
def read (P : ℝ) (ψ : Ground (I → ℝ)) (u : Ground (I → ℂ)) : ℂ :=
  ∫ x in cell P, ∑ i, (ψ.uncurry x i : ℂ) * u.uncurry x i

/-- Real version. -/
def readL (P : ℝ) (ψ : Ground (I → ℝ)) (u : Ground (I → ℝ)) : ℝ :=
  ∫ x in cell P, ∑ i, ψ.uncurry x i * u.uncurry x i

variable {P : ℝ} {ψ : Ground (I → ℝ)} {u v : Ground (I → ℂ)}

theorem read_integrable (hψ : ContinuousOn ψ.uncurry (cell P))
    (hu : ContinuousOn u.uncurry (cell P)) :
    IntegrableOn (fun x => ∑ i, (ψ.uncurry x i : ℂ) * u.uncurry x i) (cell P) := by
  apply ContinuousOn.integrableOn_compact (compact_cell _)
  fun_prop

theorem read_add (hψ : ContinuousOn ψ.uncurry (cell P))
    (hu : ContinuousOn u.uncurry (cell P)) (hv : ContinuousOn v.uncurry (cell P)) :
    read P ψ (u + v) = read P ψ u + read P ψ v := by
  simpa only [read, Ground.uncurry_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    using integral_add (read_integrable hψ hu) (read_integrable hψ hv)

theorem read_sub (hψ : ContinuousOn ψ.uncurry (cell P))
    (hu : ContinuousOn u.uncurry (cell P)) (hv : ContinuousOn v.uncurry (cell P)) :
    read P ψ (u - v) = read P ψ u - read P ψ v := by
  simpa only [read, Ground.uncurry_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    using integral_sub (read_integrable hψ hu) (read_integrable hψ hv)

theorem read_smul (P : ℝ) (ψ : Ground (I → ℝ)) (c : ℂ) (u : Ground (I → ℂ)) :
    read P ψ (c • u) = c * read P ψ u := by
  simp only [read, Ground.uncurry_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
    ← Finset.mul_sum, integral_const_mul]

theorem read_re (hψ : ContinuousOn ψ.uncurry (cell P))
    (hu : ContinuousOn u.uncurry (cell P)) :
    (read P ψ u).re = readL P ψ (fun t x i => (u t x i).re) := by
  simpa [read, readL, Ground.uncurry_apply, Complex.re_sum] using
    (integral_re (read_integrable hψ hu)).symm

variable {A B : ℝ}

private theorem dot_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : I → ℝ} {b : I → E} (hA : 0 ≤ A) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
    ‖∑ i, a i • b i‖ ≤ Fintype.card I * (A * B) := by
  have h (i : I) (_ : i ∈ Finset.univ) : ‖a i • b i‖ ≤ A * B :=
    (norm_smul_le ..).trans (mul_le_mul ((norm_le_pi_norm ..).trans ha)
      ((norm_le_pi_norm ..).trans hb) (norm_nonneg _) hA)
  simpa using norm_sum_le_of_le _ h

private theorem pair_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Ground (I → E)}
    (hA : 0 ≤ A) (hψ : ∀ x ∈ cell P, ‖ψ.uncurry x‖ ≤ A)
    (hv : ∀ x ∈ cell P, ‖v.uncurry x‖ ≤ B) :
    ‖∫ x in cell P, ∑ i, ψ.uncurry x i • v.uncurry x i‖ ≤
      volume.real (cell P) * Fintype.card I * A * B := by
  rw [mul_assoc, mul_assoc, mul_comm (volume.real _)]
  apply norm_setIntegral_le_of_norm_le_const (compact_cell P).measure_lt_top
  intro x hx
  exact dot_bound hA (hψ x hx) (hv x hx)

theorem read_bound (hA : 0 ≤ A) (hψ : ∀ x ∈ cell P, ‖ψ.uncurry x‖ ≤ A)
    (hu : ∀ x ∈ cell P, ‖u.uncurry x‖ ≤ B) :
    ‖read P ψ u‖ ≤ volume.real (cell P) * Fintype.card I * A * B := by
  simpa [read, Complex.real_smul] using pair_bound hA hψ hu

theorem readL_bound {v : Ground (I → ℝ)}
    (hA : 0 ≤ A) (hψ : ∀ x ∈ cell P, ‖ψ.uncurry x‖ ≤ A)
    (hv : ∀ x ∈ cell P, ‖v.uncurry x‖ ≤ B) :
    |readL P ψ v| ≤ volume.real (cell P) * Fintype.card I * A * B :=
  pair_bound hA hψ hv

theorem volume_real_cell (hP : 0 ≤ P) : volume.real (cell P) = P := by
  let a : V 4 := tx 0 (fun _ => -(1/2))
  let b : V 4 := tx P (fun _ => 1/2)
  have h : cell P = Icc a b := by
    ext x
    change (x 0 ∈ Icc 0 P ∧ sp x ∈ Ha.cube) ↔
      ((∀ i, a i ≤ x i) ∧ (∀ i, x i ≤ b i))
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ (n := 3), Ha.cube, Metric.mem_closedBall,
      dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    simp only [Real.norm_eq_abs, abs_le, sp, a, b, tx_zero, tx_succ, mem_Icc, forall_and]
    exact and_and_and_comm
  have hab : a ≤ b := Fin.forall_fin_succ.mpr ⟨by simpa [a, b], by intro; norm_num [a, b]⟩
  rw [h, measureReal_def, Real.volume_Icc_pi_toReal hab, Fin.prod_univ_succ]
  norm_num [a, b]

theorem integral_dn {E : Type} [NormedAddCommGroup E] {f : V 4 → E}
    (hP : 0 ≤ P) (hf : ContinuousOn f (cell P)) :
    ∫ x in cell P, ‖f x‖ ≤ √P * dn (cell P) 1 f := by
  have hm {g : V 4 → ℝ} (hg : ContinuousOn g (cell P)) :
      MemLp g (ENNReal.ofReal 2) (volume.restrict (cell P)) := by
    rw [← integrable_norm_rpow_iff (hg.aestronglyMeasurable (compact_cell P).measurableSet)
      (by simp) (by simp), ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2)]
    simp only [Real.rpow_two]
    exact (hg.norm.pow 2).integrableOn_compact (compact_cell P)
  simpa [volume_real_cell hP, dn, Real.rpow_two, Real.sqrt_eq_rpow] using
    integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (hm (g := fun _ => 1) continuousOn_const) (hm hf.norm)

theorem read_dn (hP : 0 ≤ P) (hψ : ContinuousOn ψ.uncurry (cell P))
    (hu : ContinuousOn u.uncurry (cell P))
    (hA : 0 ≤ A) (hb : ∀ x ∈ cell P, ‖ψ.uncurry x‖ ≤ A) :
    ‖read P ψ u‖ ≤ √P * Fintype.card I * A * dn (cell P) 1 u.uncurry := by
  have h : ‖read P ψ u‖ ≤
      ∫ x in cell P, (Fintype.card I * A) * ‖u.uncurry x‖ := by
    refine (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on (read_integrable hψ hu).norm
        ((hu.norm.const_mul _).integrableOn_compact (compact_cell _))
        (compact_cell _).measurableSet ?_)
    intro x hx
    simpa [mul_assoc, Complex.real_smul] using
      dot_bound hA (hb x hx) (le_refl ‖u.uncurry x‖)
  rw [integral_const_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (integral_dn hP hu)
    (by positivity)).trans (by ring_nf; exact le_rfl))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cold
