module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Chord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Radio.Winch
import OAI.NumberTheory.BirchSwinnertonDyer.Audio
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Extracting a chord from the explicit formula
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate
open Real

variable {ι : Type} {q : ι → ℕ} {t : ι → ℕ → ℂ} {m : ℂ → ℝ}

/-- Real part of the coefficient. -/
@[expose] def ear (q : ι → ℕ) (t : ι → ℕ → ℂ) (i) := (amp q t i).re

lemma atom_re (q : ι → ℕ) (t : ι → ℕ → ℂ) (i) :
    (atom q t i).re = time q i * ear q t i := by
  simp [atom_eq, ear]

lemma time_ladder (h : Band q) : Ladder (time q) := ⟨h.time_pos, h.finite_time⟩

lemma stream_re (h : Band q) (t : ι → ℕ → ℂ) (y : ℝ) :
    (stream q t y).re = front (time q) (ear q t) y := by
  change Complex.reCLM _ = _
  rw [stream, map_finsum, front]
  · exact finsum_congr fun i => by split_ifs <;> rfl
  · exact (h.finite_time y).subset fun _ hi => by_contra fun e => hi (_root_.ite_eq_right e)

private lemma ear_decay (h : Carrier q t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖ear q t i‖ ≤ C * exp (-(time q i/2)) := by
  obtain ⟨C,hC⟩ := h.weil
  refine ⟨|C|, abs_nonneg _, fun i => ?_⟩
  have w : ‖t i.1 (i.2+1)‖ ≤ |C| * sqrt (size q i) :=
    (hC i).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sqrt_nonneg _))
  rw [← h.exp_time, show sqrt (exp (time q i)) = exp (time q i/2) by
    apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [sq, ← Real.exp_add]; congr 1; ring] at w
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [amp,norm_div,norm_div,norm_neg,Complex.norm_natCast, ← h.exp_time,
    div_le_iff₀ (Real.exp_pos _), mul_assoc, ← Real.exp_add,
    show -_ + time q i = time q i / 2 by ring]
  exact (div_le_self (norm_nonneg _) (by
    rw [← Nat.cast_add_one, Complex.norm_natCast]; simp)).trans w

private lemma quiet_time (h : Carrier q t) :
    Quiet (front (time q) (time q * ear q t)) := by
  obtain ⟨N,hN⟩ := h.thin
  obtain ⟨C,hC,r⟩ := ear_decay h
  have l := time_ladder h.toBand
  have lim : Tendsto (fun y : ℝ => N * (y * (C * exp (-(y/2))))) atTop (𝓝 0) := by
    have a := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))).const_mul (N * 2 * C)
    simpa [Function.comp_def, mul_assoc, div_eq_mul_inv, mul_left_comm, mul_comm] using a
  intro ε he
  filter_upwards [eventually_ge_atTop 0, lim.eventually (ge_mem_nhds he)] with y hy k
  filter_upwards [l.jump (time q * ear q t) y] with z j
  rw [j]; split_ifs
  · simpa using he.le
  rw [abs_neg, ← Real.norm_eq_abs]
  refine (norm_sum_le ..).trans (le_trans (Finset.sum_le_card_nsmul _ _
    (y * (C * exp (-(y/2)))) ?_) (le_trans ?_ k))
  · intro i hi
    have e := (Finset.mem_filter.mp hi).2
    rw [Pi.mul_apply, norm_mul,Real.norm_of_nonneg (h.time_pos _).le, ← e]
    exact mul_le_mul_of_nonneg_left (r i) (h.time_pos _).le
  · rw [nsmul_eq_mul]
    gcongr
    exact hN ⌊exp y⌋₊ _ fun i hi => by
      rw [← (Finset.mem_filter.mp hi).2, h.exp_time, Nat.floor_natCast]

lemma quiet_wake (h : Carrier q t) (r B : ℝ) :
    Quiet (wake (time q) (ear q t) r B) := by
  have c : Continuous (fun y => r*y-B) := by fun_prop
  have k := (quiet_time h).sub (quiet_of_continuousAt (.of_forall fun _ => c.continuousAt))
  unfold wake
  simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using k

theorem strike (h : Beacon q t m) (s : ∀ z, m (conj z) = m z) {d : ℝ} (k : Taut m d) :
    Chord (time q) (ear q t) m d := by
  refine ⟨time_ladder h.toBand, ⟨h.finite,h.left,s,k.nonneg,k.narrow⟩, ?_⟩
  intro φ hd hc b
  have kc := hc.comp_left Complex.ofReal_zero
  have p := (h.pulse (Complex.ofReal ∘ φ) (Complex.ofRealCLM.contDiff.comp hd) kc
    ((tsupport_comp_subset Complex.ofReal_zero _).trans b)).map Complex.reCLM Complex.reCLM.continuous
  rw [map_finsum _ (h.finite_response kc _)] at p
  convert! p using 1
  exact finsum_congr fun i => by simp [atom_re]


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut
