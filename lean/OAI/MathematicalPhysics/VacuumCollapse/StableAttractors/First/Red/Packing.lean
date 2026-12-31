module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Basic packing laws

The dilation action on the packed field scales `x` only on the gas side.
Packing is injective on fields satisfying `RepGas` (`RepGas.ext`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff

theorem window_spec :
    ContDiff ℝ ∞ window ∧
    (∀ r, window r ≠ 0 → r ∈ Set.Ioo 1 2) ∧
    (∫ r : ℝ, window r ^ 2 / r) = 1 := by
  refine @Classical.epsilon_spec _ (fun w : ℝ → ℝ =>
    ContDiff ℝ ∞ w ∧ (∀ r, w r ≠ 0 → r ∈ Set.Ioo 1 2) ∧ (∫ r, w r ^ 2 / r) = 1) ?_
  let φ : ContDiffBump (1.5 : ℝ) := ⟨0.25, 0.5, by norm_num, by norm_num⟩
  have hs (r : ℝ) (hr : φ r ≠ 0) : r ∈ Set.Ioo 1 2 := by
    change r ∈ Function.support φ at hr
    rw [φ.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hr
    change -0.5 < _ ∧ _ < 0.5 at hr
    constructor <;> linarith only [hr.1, hr.2]
  let I := ∫ r : ℝ, r * (φ r * φ r)
  have hI : 0 < I := by
    have hc := continuous_id.mul (φ.continuous.mul φ.continuous)
    apply hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1.5 : ℝ))
    · exact (φ.hasCompactSupport.mul_left).mul_left
    · intro r
      change 0 ≤ r * (φ r * φ r)
      rcases eq_or_ne (φ r) 0 with h | h
      · rw [h]; simp
      · exact mul_nonneg ((hs r h).1.trans' zero_lt_one).le (mul_self_nonneg _)
    · change (1.5 : ℝ) * (φ _ * φ _) ≠ 0
      rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)]; norm_num
  refine ⟨fun r => (r * φ r) / √I, (contDiff_id.mul φ.contDiff).div_const _, ?_, ?_⟩
  · intro r hr
    apply hs
    intro h
    simp [h] at hr
  · have h (r : ℝ) : ((r * φ r) / √I)^2 / r = (r * (φ r * φ r)) / I := by
      rw [div_pow, Real.sq_sqrt hI.le]
      rcases eq_or_ne r 0 with rfl | hn
      · simp
      · field_simp
    simp_rw [h]
    rw [integral_div]
    exact div_self hI.ne'

theorem exists_window : ∃ t : ℝ, 1 < t ∧ window t ≠ 0 := by
  have hex : ∃ t, window t ≠ 0 := by
    by_contra! h
    have := window_spec.2.2
    simp [h] at this
  obtain ⟨t, ht⟩ := hex
  exact ⟨t, (window_spec.2.1 t ht).1, ht⟩

variable {d w : ℕ} {b c : X d → X 3 → ℝ}

namespace RepGas

theorem zero : RepGas (d := d) w 0 := by
  exact ⟨fun _ => rfl, fun _ => rfl, by simp⟩

theorem add (hb : RepGas w b) (hc : RepGas w c) : RepGas w (b+c) where
  zeroX p := by simp [hb.zeroX, hc.zeroX]
  zeroP x := by simp [hb.zeroP, hc.zeroP]
  hom x p t ht := by
    simp only [Pi.add_apply, hb.hom x p t ht, hc.hom x p t ht, mul_add]

theorem smul (hb : RepGas w b) (s : ℝ) : RepGas w (s • b) where
  zeroX p := by simp [hb.zeroX]
  zeroP x := by simp [hb.zeroP]
  hom x p t ht := by
    simp only [Pi.smul_apply, hb.hom x p t ht, smul_eq_mul, mul_left_comm s]

theorem scale (hb : RepGas w b) (s : ℝ) : RepGas w (fun x => b (s • x)) where
  zeroX p := by rw [smul_zero]; exact hb.zeroX p
  zeroP _ := hb.zeroP _
  hom _ p t ht := hb.hom _ p t ht

end RepGas

theorem pack_zero : pack (d := d) 0 = 0 := by
  ext y
  exact mul_zero _

theorem pack_add : pack (b+c) = pack b + pack c := by
  ext y
  exact mul_add _ _ _

theorem pack_smul (s : ℝ) : pack (s • b) = s • pack b := by
  ext y
  exact mul_left_comm _ _ _

theorem pack_scale (t : ℝ) (ht : 0 < t) :
    pack (fun x => b (t • x)) = fun y => pack b (t • y) := by
  ext y
  let x := fun i : Fin d => y (i.castAdd 3)
  let z := fun j : Fin 3 => y (j.natAdd d)
  have h : (len (t • x))⁻¹ • (t • z) = (len x)⁻¹ • z := by
    rw [len_smul, abs_of_pos ht, mul_inv_rev, smul_smul, inv_mul_cancel_right₀ ht.ne']
  change _ = (fun p => window (len p) * b (t • x) p) ((len (t • x))⁻¹ • (t • z))
  rw [h]
  rfl

theorem pack_at (b : X d → X 3 → ℝ) {x : X d} (hx : x ≠ 0) (p : X 3) :
    pack b (Fin.append x (len x • p)) = window (len p) * b x p := by
  have h₁ (z : X 3) : (fun i => Fin.append x z (Fin.castAdd 3 i)) = x := by simp
  have h₂ (z : X 3) : (fun j => Fin.append x z (Fin.natAdd d j)) = z := by simp
  rw [pack, h₁, h₂]
  rw [inv_smul_smul₀ (len_pos.mpr hx).ne']

theorem RepGas.ext (hb : RepGas w b) (hc : RepGas w c) (he : pack b = pack c) :
    b = c := by
  obtain ⟨t, ht, hw⟩ := exists_window
  funext x p
  by_cases hx : x = 0
  · rw [hx, hb.zeroX, hc.zeroX]
  by_cases hp : p = 0
  · rw [hp, hb.zeroP, hc.zeroP]
  let r := t / len p
  have hr : 0 < r := div_pos (zero_lt_one.trans ht) (len_pos.mpr hp)
  have hl : len (r • p) = t := by
    rw [len_smul, abs_of_pos hr]
    exact div_mul_cancel₀ _ (len_pos.mpr hp).ne'
  have h := pack_at b hx (r • p)
  rw [he, pack_at _ hx, hl, hb.hom x p r hr, hc.hom x p r hr] at h
  exact mul_left_cancel₀ (pow_ne_zero w (inv_ne_zero hr.ne'))
    (mul_left_cancel₀ hw h.symm)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red
