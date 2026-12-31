module

public import OAI.NumberTheory.Langlands.TiltOfCp
import OAI.NumberTheory.Langlands.Tilt.EpsPow
import OAI.NumberTheory.Langlands.Xi

/-!
## Spacing estimate for the Kummer product

Measure depth in ordinary valuation units.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open ArithmeticGeometry.Langlands

open Finset Tilt

section Count

/-- Summing a weight over consecutive indices for one residue class. -/
private lemma mass (n : ℕ) [NeZero n] (u : ZMod n) (N b : ℕ) :
    (N : ℝ) - n ≤
    ∑ j ∈ range N, if (↑(b+j) : ZMod n) = u then (n : ℝ) else 0 := by
  induction N using Nat.strong_induction_on generalizing b with
  | h N ih =>
    obtain hn | hn := le_total N n
    · apply le_trans (sub_nonpos.mpr (Nat.cast_le.mpr hn))
      exact sum_nonneg (fun _ _ => by split <;> positivity)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [sum_range_add]
      simp only [← add_assoc]
      rw [Nat.cast_add, add_sub_assoc]
      refine add_le_add ?_ (ih k (Nat.lt_add_of_pos_left (NeZero.pos n)) (b+n))
      · let j := (u - b).val
        have hj : (↑(b+j) : ZMod n) = u := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel]
        refine le_trans ?_ (single_le_sum (fun _ _ => by split <;> positivity)
          (mem_range.mpr (show j < n from ZMod.val_lt _)))
        rw [ite_eq_left hj]

end Count

variable {p : ℕ} [Fact p.Prime]

private lemma epsBasic (u : ℤ_[p]) :
    Deep p (epsPow p u - 1) (p / ((p : ℝ) - 1)) := by
  refine PadicInt.denseRange_natCast.induction_on u
    (isClosed_le ((continuous_epsPow p).sub continuous_const).norm continuous_const) ?_
  intro j
  induction j with
  | zero => simp only [Nat.cast_zero, epsPow_zero, sub_self, deep_zero]
  | succ j ih =>
    rw [Nat.cast_succ, epsPow_add, epsPow_one]
    refine Deep.trans (y := epsPow p j) ?_ ih
    rw [← mul_sub_one]
    exact Deep.mul_of_zero_left (deep_zero_iff.mpr (norm_epsPow _).le)
      (Tilt.depth_eps_sub_one p).deep

private lemma epsMeet (u : ℤ_[p]) (j r : ℕ) (hm : (j : ZMod (p^r)) = u.toZModPow r) :
    Deep p (epsPow p u - (eps p).val ^ j) ((p : ℝ)^r * (p / ((p : ℝ)-1))) := by
  have h : (p : ℤ_[p])^r ∣ u - j := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
      map_natCast, hm, sub_self]
  obtain ⟨v,hv⟩ := h
  rw [sub_eq_iff_eq_add.mp hv, mul_comm _ v, ← Nat.cast_pow, epsPow_add, ← epsPow_natCast,
    ← sub_one_mul, epsPow_mul_natCast]
  apply Deep.mul_of_zero _ (deep_zero_iff.mpr (norm_epsPow _).le)
  simpa [sub_pow_char_pow] using (epsBasic v).pow (p^r)

private def pr (u : ℤ_[p]) (j r : ℕ) : ℝ :=
  if (j : ZMod (p^r)) = u.toZModPow r then (p : ℝ)^r else 0

private lemma pr_le (u : ℤ_[p]) (j m : ℕ) :
    Deep p (epsPow p u - (eps p).val ^ j) (∑ r ∈ range m, pr u j r) := by
  induction m with
  | zero =>
    simp only [range_zero, sum_empty]
    exact Deep.sub (deep_zero_iff.mpr (norm_epsPow _).le)
      ((deep_zero_iff.mpr (norm_eps _).le).pow_zero _)
  | succ m ih =>
    by_cases h : (j : ZMod (p^m)) = u.toZModPow m
    · apply (epsMeet u j m h).mono
      calc _ ≤ ∑ r ∈ range (m+1), (p : ℝ)^r := sum_le_sum fun _ _ => by
                rw [pr]; split
                · exact le_rfl
                · positivity
           _ ≤ _ := by
                have hp : 1 < (p : ℝ) := Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out)
                rw [geom_sum_eq hp.ne', pow_succ, ← mul_div_assoc]
                exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by linarith)
    · rw [sum_range_succ, show pr u j m = 0 from ite_eq_right h, add_zero]; exact ih

private lemma epsDepth (u : ℤ_[p]) (m N b : ℕ) :
    Deep p (∏ j ∈ range N, (epsPow p u - (eps p).val ^ (b+j)))
      ((m : ℝ)*N - (p : ℝ)^m) := by
  refine (deep_prod (s := range N) fun j _ => pr_le u (b+j) m).mono ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ r ∈ range m, ((N : ℝ) - (p : ℝ)^r) := by
      have hp : 2 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
      rw [sum_sub_distrib, geom_sum_eq (by linarith), sum_const, card_range, nsmul_eq_mul]
      gcongr
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (show 0 ≤ (p : ℝ)^m by positivity)
        (show 0 ≤ (p : ℝ) - 2 by linarith)]
    _ ≤ _ := sum_le_sum fun r _ => by
      simpa only [pr, Nat.cast_pow] using mass (p^r) (u.toZModPow r) N b

private lemma twisted (m N b : ℕ) (a a' : Tilt p (Cp p)) (ha' : ‖a'‖ ≤ 1)
    (h : a.sharp = a'.sharp) :
    Deep p (∏ j ∈ range N, (a - a' * (eps p).val ^ (b+j)))
      ((m : ℝ)*N - (p : ℝ)^m) := by
  have : ∃ u : ℤ_[p], a = a' * epsPow p u := by
    by_cases ha : a' = 0
    · refine ⟨0, ?_⟩
      rw [ha, zero_mul, ← norm_eq_zero, ← norm_sharp, h, ha, map_zero, norm_zero]
    obtain ⟨u,hu⟩ := (existsUnique_epsPow (x := a / a') (by
      rw [map_div₀, h, div_self]
      rwa [← norm_ne_zero_iff, norm_sharp, norm_ne_zero_iff])).exists
    exact ⟨u, by rw [hu, mul_div_cancel₀ _ ha]⟩
  obtain ⟨u,rfl⟩ := this
  simp only [← mul_sub, prod_mul_distrib, prod_const]
  exact (((deep_zero_iff (p := p)).mpr ha').pow_zero _).mul_of_zero_left (epsDepth u m N b)

/-- Spacing estimate after substitution. The factors `f j` are p-power roots of
tilt differences at consecutive Kummer indices. -/
lemma spacing (m N b : ℕ) (a a' : Tilt p (Cp p)) (ha' : ‖a'‖ ≤ 1)
    (h : a.sharp = a'.sharp) (f : ℕ → Tilt p (Cp p))
    (hf : ∀ j, f j ^ (p^m) = a - a' * (eps p).val ^ (b+j)) :
    Deep p (∏ j ∈ range N, f j) ((m : ℝ) * N / (p : ℝ)^m - 1) := by
  have ht : Deep p ((∏ j ∈ range N, f j) ^ (p^m)) ((m : ℝ)*N - (p : ℝ)^m) := by
    simp only [← prod_pow, hf]
    exact twisted m N b a a' ha' h
  by_cases hz : ∏ j ∈ range N, f j = 0
  · rw [hz]; exact deep_zero
  obtain ⟨d,hd⟩ := exists_depth p hz
  have e := ht.le (hd.pow (p^m)).shallow
  have hp : 0 < p := Nat.Prime.pos Fact.out
  rw [hd.deep_iff, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  rw [Nat.cast_pow] at e
  linarith

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
