module

public import OAI.NumberTheory.BSD.C02.Compare.Kit

/-!
# Slim rows

Growth and closure.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02
open Filter Topology

variable {A B : Row Time}

namespace Slim

theorem polynomial
    (h : ∀ᶠ n in divF, ∃ (k : ℕ) (C : ℝ), ∀ᶠ t in divF,
      (Fintype.card (A ⟨n, t⟩) : ℝ) ≤ C * (t : ℝ) ^ k) : Slim A := by
  filter_upwards [h] with n hn
  obtain ⟨k, C, hk⟩ := hn
  refine ⟨k + 1, ?_⟩
  filter_upwards [hk, tendsto_real.eventually_ge_atTop C] with t ht hC
  rw [pow_succ']
  exact ht.trans (mul_le_mul_of_nonneg_right hC (by positivity))

theorem n (D : Row ℕ+) : Slim (fun t => D t.n) :=
  polynomial (.of_forall fun n => ⟨0, Fintype.card (D n), .of_forall fun _ => by simp⟩)

theorem constant (D : Slot) : Slim (fun _ => D) :=
  n (fun _ => D)

theorem one : Slim 1 := constant 1

theorem mono (ha : Slim A)
    (h : ∀ᶠ t in timeF, Fintype.card (B t) ≤ Fintype.card (A t)) : Slim B := by
  filter_upwards [ha, eventually_timeUF.mp h] with n han hn
  obtain ⟨k, hk⟩ := han
  refine ⟨k, ?_⟩
  filter_upwards [hk, hn] with t ht hL
  exact (Nat.cast_le.mpr hL).trans ht

theorem of_iso (ha : Slim A) (e : Row.Iso A B) : Slim B :=
  ha.mono (.of_forall fun t => (Fintype.card_congr (e t)).ge)

theorem sum (ha : Slim A) (hb : Slim B) : Slim (A + B) := by
  apply polynomial
  filter_upwards [ha, hb] with n ha' hb'
  obtain ⟨k, hk⟩ := ha'
  obtain ⟨l, hl⟩ := hb'
  refine ⟨max k l, 2, ?_⟩
  filter_upwards [hk, hl] with t hk' hl'
  have ht : 1 ≤ (t : ℝ) := by exact_mod_cast t.pos
  rw [Pi.add_apply, Slot.card_add, Nat.cast_add, two_mul]
  exact add_le_add
    (hk'.trans (pow_le_pow_right₀ ht (le_max_left ..)))
    (hl'.trans (pow_le_pow_right₀ ht (le_max_right ..)))

theorem prod (ha : Slim A) (hb : Slim B) : Slim (A * B) := by
  filter_upwards [ha, hb] with n ha' hb'
  obtain ⟨k, hk⟩ := ha'
  obtain ⟨l, hl⟩ := hb'
  refine ⟨k + l, ?_⟩
  filter_upwards [hk, hl] with t hk' hl'
  rw [Pi.mul_apply, Slot.card_mul, Nat.cast_mul, pow_add]
  exact mul_le_mul hk' hl' (by positivity) (by positivity)

theorem log (ha : Slim A) :
    ∀ᶠ n in divF,
      Tendsto (fun t => Real.log (Fintype.card (A ⟨n,t⟩)) / (t : ℝ)) divF (𝓝 0) := by
  filter_upwards [ha] with n hn
  obtain ⟨k, hk⟩ := hn
  have h : Tendsto (fun t : ℕ+ => (k : ℝ) * (Real.log t / (t : ℝ))) divF (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, id_eq] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_real).const_mul (k : ℝ)
  refine squeeze_zero' (.of_forall fun t => ?_) ?_ h
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) (by positivity)
  filter_upwards [hk] with t ht
  rw [← mul_div_assoc, ← Real.log_pow]
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ht) (by positivity)

theorem subexp (ha : Slim A) :
    ∀ᶠ n in divF, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in divF,
      Fintype.card (A ⟨n,t⟩) ≤ Real.exp (ε * t) := by
  filter_upwards [ha.log] with n hn ε hε
  filter_upwards [hn.eventually_le_const hε] with t ht
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_exp]
  exact (div_le_iff₀ (by positivity)).mp ht

end Slim
end OAI.NumberTheory.BSD.C02
