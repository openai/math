module
public import OAI.NumberTheory.Beal.Profile.Band

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile
open Set

/-- Every positive frequency is in the set up to a power of `q`. -/
def Covers (q : ℝ) (s : Set ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ k : ℤ, q ^ k * r ∈ s

variable {q a : ℝ} {s s' : Set ℝ}

lemma Covers.mono (h : Covers q s) (hs : s ⊆ s') : Covers q s' := fun r hr =>
  (h r hr).imp fun _ h => hs h

lemma Covers.dilate (h : Covers q s) (ha : 0 < a) :
    Covers q ((fun r => a * r) ⁻¹' s) := fun r hr =>
  (h (a * r) (mul_pos ha hr)).imp fun _ h => mem_preimage.mpr (mul_left_comm a _ r ▸ h)

lemma covers_Ico (hq : 1 < q) (ha : 0 < a) : Covers q (Ico a (q * a)) := by
  intro r hr
  obtain ⟨k, h₁, h₂⟩ := exists_mem_Ico_zpow (div_pos hr ha) hq
  have hq0 := zero_lt_one.trans hq
  refine ⟨-k, ?_⟩
  rw [zpow_neg, ← div_eq_inv_mul]
  rw [le_div_iff₀ ha] at h₁
  rw [div_lt_iff₀ ha, zpow_add_one₀ hq0.ne', mul_assoc] at h₂
  exact ⟨(le_div_iff₀' (zpow_pos hq0 _)).mpr h₁, (div_lt_iff₀' (zpow_pos hq0 _)).mpr h₂⟩

lemma _root_.OAI.NumberTheory.Beal.Band.covers (I : Band) (hq : 1 < q) (h : q * I.lo ≤ I.hi) :
    Covers q I :=
  (covers_Ico hq I.pos).mono (Ico_subset_Ico_right h)

lemma Covers.finite_tail (h : Covers q s) (hq : 1 < q) (hs : IsBand s) :
    ∃ A > 0, ∀ D : ℝ, ∃ N : ℕ, ∀ r ∈ Icc A D, ∃ n < N, r / q ^ n ∈ s := by
  have hq0 := zero_lt_one.trans hq
  obtain ⟨l, u, hl, _, hs'⟩ := hs.compactRange
  obtain ⟨A, hA⟩ := exists_gt (max u 0)
  obtain ⟨hAu, hA0⟩ := max_lt_iff.mp hA
  refine ⟨A, hA0, fun D => ?_⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (D / l) hq
  rw [div_lt_iff₀ hl] at hN
  refine ⟨N, fun r hr => ?_⟩
  obtain ⟨k, hk⟩ := h r (hA0.trans_le hr.1)
  obtain ⟨h₁, h₂⟩ := hs' hk
  have hk0 : k ≤ 0 := by
    by_contra! hk0
    have hr' : r ≤ q ^ k * r :=
      le_mul_of_one_le_left (hA0.trans_le hr.1).le (one_le_zpow₀ hq.le hk0.le)
    exact (hr'.trans h₂).not_gt (hAu.trans_le hr.1)

  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
  rw [zpow_neg, zpow_natCast, ← div_eq_inv_mul] at hk h₁
  refine ⟨n, ?_, hk⟩
  rw [le_div_iff₀' (pow_pos hq0 _)] at h₁
  by_contra! hn
  exact hN.not_ge ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq.le hn) hl.le).trans
    (h₁.trans hr.2))

end OAI.NumberTheory.Beal.Profile
