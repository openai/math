module
public import OAI.NumberTheory.RankCircuits.ScaleSeq

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.ScaleSeq
open NSA Growth

-- Keep this formula behind an opacity boundary even in a full kernel replay.
-- Certain definitional equalities between fields shared across views can
-- trigger comparisons with *different* Ej indices along the way to a match.
private opaque ejBitsSpec :
    {f : ℕ → ℕˢ // ∀ j : ℕ, f j = Qbits 510000000 ^ (j+1)} :=
  ⟨_,fun _ => rfl⟩

def Ejbits (j : ℕ) : ℕˢ := ejBitsSpec.val j
@[expose] def EjN (j : ℕ) : ℕˢ := 2 ^ Ejbits j
@[expose] def Ej (j : ℕ) : ℝˢ := EjN j

theorem Ejbits_def (j : ℕ) : Ejbits j = Qbits 510000000 ^ (j+1) :=
  ejBitsSpec.property j

theorem Ej_zero : Ej 0 = Q 510000000 := by
  simp [Ej,EjN,Ejbits_def,Q,QN]

@[trop_trigger hnatCast] theorem EjN_cast (j : ℕ) : (EjN j : ℝˢ) = Ej j := rfl

theorem Ej_exp (j : ℕ) : hexp ((Ejbits j : ℝˢ) * hlog 2) = Ej j := by
  unfold Ej EjN; standardize
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  norm_cast

theorem hlog_Ej (j : ℕ) : hlog (Ej j) = (Ejbits j : ℝˢ) * hlog 2 := by
  rw [←Ej_exp]
  standardize
  exact Real.log_exp _

@[trop_trigger hnatCast]
theorem Ejbits_trigger (j : ℕ) :
    (Ejbits j : ℝˢ) = (Qbits 510000000 : ℝˢ)^j * (Qbits 510000000 : ℝˢ) ∧
    (Qbits 510000000 : ℝˢ) ≤ Ejbits j ∧
    (Ejbits j : ℝˢ) ≼ₐ[(Qbits 510000000 : ℝˢ)] 1 := by
  rw [Ejbits_def, hnatCast_pow]
  refine ⟨pow_succ .., le_self_pow₀ (by trop) (by omega), j+1, ?_⟩
  rw [abs_pow, abs_one, mul_one]
  exact le_of_eq (by rw [max_eq_right (by trop)])

@[trop_trigger hlog]
theorem log_Ej_trigger (j : ℕ) :
    hlog (Ej j) ≤ (Ejbits j : ℝˢ) ∧
    (Ejbits j : ℝˢ) ≤ 2 * hlog (Ej j) := by
  rw [hlog_Ej]
  have g : 0 ≤ (Ejbits j : ℝˢ) := by trop
  refine ⟨by simpa using mul_le_mul_of_nonneg_left hlog_two.2 g, ?_⟩
  rw [← div_le_iff₀' (by norm_num : (0 : ℝˢ) < 2), ← mul_one_div]
  exact mul_le_mul_of_nonneg_left hlog_two.1 g

theorem Ej_two_le (j : ℕ) : 2 ≤ Ej j := by
  have hn : (2 : ℕˢ) ≤ EjN j := by
    rw [EjN, Ejbits_def]
    have q := Qbits_pos 510000000
    standardize with q
    exact le_self_pow₀ (by decide) (by positivity)
  unfold Ej
  exact_mod_cast hn

theorem Ej_gap {i j : ℕ} (h : i < j) : 1 ≺ₐ[Ej i] Ej j := by
  have hm : (Ejbits i : ℝˢ) * (Qbits 510000000 : ℝˢ) ≤ Ejbits j := by
    rw [Ejbits_def i, Ejbits_def j, hnatCast_pow, hnatCast_pow, ←pow_succ]
    exact pow_le_pow_right₀ (by trop) (by omega)
  rw [←Ej_exp, ←Ej_exp]
  apply hexp_gap
  · rw [Ej_exp]; exact Ej_two_le i
  · trop [hlog_two]
  · trop [hlog_two]

@[trop_trigger Ej]
theorem Ej_trigger (j : ℕ) :
    Ej j ≥ Ej 0 ∧ Ej 0 = Q 510000000 ∧
    1 ≺ₐ[Ej j] Q 510000001 := by
  refine ⟨?_, Ej_zero, ?_⟩
  · rcases Nat.eq_zero_or_pos j with h | h
    · rw [h]
    · trop [Ej_gap h, Ej_two_le j]
  rw [←Ej_exp, ←Q_exp]
  apply hexp_gap
  · rw [Ej_exp]; exact Ej_two_le j
  · trop [hlog_two]
  · trop [hlog_two]

attribute [trop_nat_chain Ej] Ej_gap

theorem Ej_below (j : ℕ) : BelowHorizon (Ej j) := by trop [Q_below 510000001]
@[expose] def EjS (j : ℕ) : Scale := .of (Ej j) (Ej_below j)

@[trop_trigger Scale.v]
theorem EjS_cmp (j : ℕ) :
    ((EjS j).v ≼ₐ[Ej j] 1) ∧ (Ej j ≼ₐ[(EjS j).v] 1) :=
  Scale.v_of _ _

example : EjS 10 < EjS 20 := by trop
example : hlog (Ej 40) ≺ hlog (Ej 41) := by trop

end OAI.NumberTheory.RankCircuits.ScaleSeq
