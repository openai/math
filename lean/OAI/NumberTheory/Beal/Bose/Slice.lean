module
public import OAI.NumberTheory.Beal.Bose.Cost

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.BoseSlice
open Real Filter Topology

variable {m n : ℕ}

/-- Total degree of a word. -/
def degree (w : Fin n → Fin m) : Fin (n*m+1) :=
  ⟨∑ i, (w i).val, Nat.lt_add_one_of_le (by
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => (w i).isLt.le))⟩

/-- Fixed-total-degree slice. -/
abbrev Slice (m n : ℕ) (D : Fin (n*m+1)) :=
  {w : Fin n → Fin m // degree w = D}

theorem sum_val {D} (w : Slice m n D) :
    ∑ i, (w.val i).val = D.val :=
  congrArg Fin.val w.property

theorem descent {D} {v w : Slice m n D} (h : v ≠ w) :
    ∃ i, v.val i < w.val i := by
  by_contra! hn
  have e := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun i _ =>
    (Fin.le_def.mp (hn i))).mp ((sum_val w).trans (sum_val v).symm)
  exact h.symm (Subtype.ext (funext fun i => Fin.ext (e i (Finset.mem_univ _))))

private theorem slow (a : ℝ) (h : ∀ n : ℕ, a^n ≤ n*m + (1 : ℝ)) : a ≤ 1 := by
  by_contra! ha
  have h0 : Tendsto (fun n : ℕ => (n*m+1) / a^n) atTop (𝓝 0) := by
    have c := (tendsto_pow_const_div_const_pow_of_one_lt 1 ha).mul_const (m : ℝ)
    simpa only [add_div, div_mul_eq_mul_div, pow_one, pow_zero, zero_mul, add_zero]
      using c.add (tendsto_pow_const_div_const_pow_of_one_lt 0 ha)
  exact not_le_of_gt zero_lt_one (ge_of_tendsto' h0 fun n =>
    (one_le_div (pow_pos (zero_lt_one.trans ha) n)).mpr (h n))

private theorem expansion (n : ℕ) (s d : ℝ) :
    (∑ j : Fin m, exp (-((j.val : ℝ) * s) / d)) ^ n =
      ∑ D, Nat.card (Slice m n D) * exp (-((D.val : ℝ) * s) / d) := by
  have e := Fintype.prod_sum (fun (_ : Fin n) (j : Fin m) =>
    exp (-((j.val : ℝ) * s) / d))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [e, ← Fintype.sum_fiberwise degree]
  refine Finset.sum_congr rfl fun D _ => ?_
  let p := exp (-((D.val : ℝ) * s) / d)
  calc
    _ = ∑ _ : Slice m n D, p := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← exp_sum]
      simp only [p, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib,
        ← Nat.cast_sum, sum_val]
    _ = Nat.card (Slice m n D) * p := by simp [Nat.card_eq_fintype_card]

/-- Slice estimate implies sharp lower bound. -/
theorem lower {d s t : ℝ} (hd : 0 < d) (hs : 0 < s) (hm : 0 < m)
    (h : ∀ (n : ℕ) (D) [Nonempty (Slice m n D)],
      d * log (Nat.card (Slice m n D)) ≤ n*t + D.val*s) :
    boseCost d s - boseCost d (m*s) ≤ t := by
  have := NeZero.mk hm.ne'
  rw [boseCost_sub_nat hd.le hs hm, ← Fin.sum_univ_eq_sum_range, mul_comm d,
    ← le_div_iff₀ hd, log_le_iff_le_exp (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty),
    ← div_le_one (exp_pos _)]
  apply slow (m := m)
  intro n
  rw [div_pow, expansion, div_le_iff₀ (pow_pos (exp_pos _) _), ← exp_nat_mul]
  calc
    _ ≤ ∑ _ : Fin (n*m+1), exp (n * (t / d)) := by
      refine Finset.sum_le_sum fun D _ => ?_
      rcases isEmpty_or_nonempty (Slice m n D) with hempty | hne
      · rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_mul]
        exact (exp_pos _).le
      · have hc : (0 : ℝ) < Nat.card (Slice m n D) := by exact_mod_cast Nat.card_pos
        rw [← log_le_iff_le_exp (mul_pos hc (exp_pos _)),
          log_mul hc.ne' (exp_pos _).ne', log_exp, ← mul_div_assoc, ← le_sub_iff_add_le,
          ← sub_div, le_div_iff₀ hd, sub_neg_eq_add, mul_comm _ d]
        exact h n D
    _ = _ := by simp

end OAI.NumberTheory.Beal.BoseSlice
