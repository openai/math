module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fee

/-!
# Winding bounds and disk charge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Common

/-- At most `m` positive times in each `log p`-coset. -/
def Winding (E : Seam) (p : Nat.Primes) (m : ℕ) : Prop :=
  ∀ t : ℝ, ∃ U : Finset ℤ, U.card ≤ m ∧ ∀ k : ℤ, ∀ g, 0 < E ⟨t + k * Real.log p, g⟩ → k ∈ U

variable {E E' : Seam} {p : Nat.Primes} {m m' : ℕ} {s C b U : ℝ}

lemma Winding.mono (h : Winding E p m) (hm : m ≤ m') : Winding E p m' := by
  intro t
  obtain ⟨V,hc,hV⟩ := h t
  exact ⟨V, hc.trans hm, hV⟩

lemma Winding.restrict (h : Winding E p m) (he : E' ≤ E) : Winding E' p m := by
  intro t
  obtain ⟨V,hc,hV⟩ := h t
  exact ⟨V, hc, fun k g hk => hV k g (hk.trans_le (he _))⟩

lemma Winding.transpose (h : Winding E p m) : Winding E.transpose p m := by
  intro t
  obtain ⟨V,hc,hV⟩ := h (-t)
  refine ⟨V.image (-·), Finset.card_image_le.trans hc, ?_⟩
  intro k g hk
  rw [Seam.toProfile_transpose, Profile.transpose_apply] at hk
  refine Finset.mem_image.mpr ⟨-k, hV _ (g⁻¹) ?_, neg_neg _⟩
  rw [Int.cast_neg, neg_mul, ← neg_add]
  exact pos_of_mul_pos_right hk (inv_nonneg.mpr (Real.exp_nonneg _))

lemma winding_zero_iff : Winding E p 0 ↔ ∀ t, E t ≤ 0 := by
  constructor
  · intro h t
    obtain ⟨V,hc,hV⟩ := h t.t
    simp only [nonpos_iff_eq_zero, Finset.card_eq_zero] at hc
    subst V
    simpa using hV 0 t.g
  · intro h t
    exact ⟨∅, by simp, fun _ _ hk => (hk.not_ge (h _)).elim⟩

lemma winding_one_iff : Winding E p 1 ↔ SingleWinding E p := by
  constructor
  · intro h t u ht hu k hk
    obtain ⟨V,hc,hV⟩ := h u.t
    have h0 : 0 ∈ V := hV _ u.g (by simpa using hu)
    have h1 : k ∈ V := hV _ t.g (by rw [← hk, add_sub_cancel]; exact ht)
    exact Finset.card_le_one.mp hc _ h1 _ h0
  · intro h t
    by_cases hv : ∃ l : ℤ, ∃ g, 0 < E ⟨t + l * Real.log p, g⟩
    · obtain ⟨l,g,hg⟩ := hv
      refine ⟨{l}, by simp, ?_⟩
      intro k g' hg'
      refine Finset.mem_singleton.mpr (sub_eq_zero.mp (h _ _ hg' hg (k - l) ?_))
      dsimp
      push_cast
      ring
    · exact ⟨∅, by simp, fun k g hk => (hv ⟨k,g,hk⟩).elim⟩

private lemma pos_log (p : Nat.Primes) : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

lemma HasSpan.winding (h : HasSpan E s) (p : Nat.Primes) : Winding E p ⌈s / Real.log p⌉₊ := by
  let n := ⌈s / Real.log p⌉₊
  intro t
  let P (k : ℤ) := ∃ g, 0 < E ⟨t + k * Real.log p, g⟩
  by_cases hv : ∃ l, P l
  · have hdiff (k l : ℤ) (hk : P k) (hl : P l) : k - l < n := by
      obtain ⟨_,hk⟩ := hk
      obtain ⟨_,hl⟩ := hl
      have hlr : (k : ℝ) - l < n := by
        refine lt_of_lt_of_le ?_ (Nat.le_ceil _)
        rw [lt_div_iff₀ (pos_log p), sub_mul, ← add_sub_add_left_eq_sub _ _ t]
        exact h _ _ hk hl
      exact_mod_cast hlr
    have hb : ∃ b, ∀ l, P l → b ≤ l := by
      obtain ⟨k,hk⟩ := hv
      refine ⟨k - n, fun l hl => ?_⟩
      have := hdiff _ _ hk hl
      omega
    obtain ⟨l,hl,hmin⟩ := Int.exists_least_of_bdd hb hv
    refine ⟨Finset.Ico l (l + n), ?_, ?_⟩
    · simp [n]
    · intro k g hk
      exact Finset.mem_Ico.mpr ⟨hmin k ⟨g,hk⟩, by have := hdiff k l ⟨g,hk⟩ hl; omega⟩
  · exact ⟨∅, by simp, fun k g hk => (hv ⟨k,g,hk⟩).elim⟩

def diskCharge (p : Nat.Primes) (m : ℕ) (C b : ℝ) :=
  b * ((if m ≤ 1 then 0 else (m : ℝ)) + C) * Real.log p

lemma diskCharge_nonneg (p : Nat.Primes) (m : ℕ) (hc : 0 ≤ C) (hb : 0 ≤ b) :
    0 ≤ diskCharge p m C b := by
  have := pos_log p
  unfold diskCharge
  split <;> positivity

lemma diskCharge_le (p : Nat.Primes) (m : ℕ) (hc : C ≤ U) (hb : 0 ≤ b) :
    diskCharge p m C b ≤ diskCharge p m U b := by
  have := pos_log p
  unfold diskCharge
  gcongr

lemma diskCharge_le_basic (p : Nat.Primes) (m : ℕ) (C : ℝ) (hb : 0 ≤ b) :
    diskCharge p m C b ≤ b * (m + C) * Real.log p := by
  have := pos_log p
  unfold diskCharge
  gcongr
  split
  · positivity
  · exact le_rfl

lemma priced_le_span (p : Nat.Primes) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hm : m ≤ ⌈s / Real.log p⌉₊) (hc : 1 + C ≤ U) :
    b * (m + C) * Real.log p ≤ b * (s + U * Real.log p) := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hb
  have := pos_log p
  calc
    _ ≤ ((s / Real.log p + 1) + C) * Real.log p := by
      gcongr
      exact (Nat.cast_le.mpr hm).trans (Nat.ceil_lt_add_one (by positivity)).le
    _ = s + (1 + C) * Real.log p := by field_simp; ring
    _ ≤ _ := by gcongr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
