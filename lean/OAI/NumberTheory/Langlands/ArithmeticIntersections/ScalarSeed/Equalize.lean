module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed.Arrays

/-!
# Equalizing scores

Mix shifted flags plus constant flags. Repetition allows exact deficits
even if not all real lengths are available.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed

open Finset

variable {I Γ : Type} [Fintype I] {c : Γ → ℕ} {w : Γ → Matrix I I ℚ} {m r : ℕ}

/-- Feasibility for an array of level masses and a raw motion target. -/
def feasible (C : Ac) [Abel C] [Measured C] [QLinear C] (m : ℕ)
    (c : Γ → ℕ) (w : Γ → Matrix I I ℚ) (a : ℕ → ℝ) (b : ℝ) : Prop :=
  ∃ (P : C) (F : NFlag m (Sb (copies I P))),
    (∀ g, F.MatLoss (w g) (c g)) ∧
    (∀ j ≤ m, rk (F.ge j) - rk (F.ge (j+1)) = a j) ∧ b ≤ F.switchD1

variable {C : Ac} [Abel C] [Measured C] [QLinear C] {P : C}

namespace feasible

theorem sums {K : Type} [Fintype K] {a : K → ℕ → ℝ} {b : K → ℝ}
    (h : ∀ k, feasible C m c w (a k) (b k)) :
    feasible C m c w (fun j => ∑ k, a k j) (∑ k, b k) := by
  choose X F leak law motion using h
  refine ⟨_, mix F, fun g => mix_loss F (fun k => leak k g), ?_, ?_⟩
  · intro j hj
    rw [mix_ge, mix_ge, rk_mix, rk_mix, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => law k j hj
  · rw [d1_mix]
    exact sum_le_sum fun k _ => motion k

theorem add {a a' : ℕ → ℝ} {b b' : ℝ}
    (h : feasible C m c w a b) (h' : feasible C m c w a' b') :
    feasible C m c w (fun j => a j + a' j) (b + b') := by
  have hh (i : Bool) : feasible C m c w (if i then a else a') (if i then b else b') := by
    cases i
    · exact h'
    · exact h
  simpa using sums hh

theorem change {a a' : ℕ → ℝ} {b b' : ℝ} (h : feasible C m c w a b)
    (ha : ∀ j ≤ m, a j = a' j) (hb : b = b') : feasible C m c w a' b' := by
  obtain ⟨P,F,hl,hm,hd⟩ := h
  exact ⟨P,F,hl,fun j hj => (hm j hj).trans (ha j hj), hb ▸ hd⟩

theorem point (P : C) (k : ℕ) (hk : k ≤ m) :
    feasible C m c w (fun j => if j=k then Fintype.card I * len C P else 0) 0 := by
  let F : NFlag m (Sb (copies I P)) := {
    ge := fun i => if i ≤ k then ⊤ else ⊥
    anti := by intro i j h; dsimp; split_ifs <;> first | omega | simp
    at_zero := by simp
    at_end := by rw [ite_eq_right (by omega)] }
  refine ⟨P,F, ?_, ?_, NFlag.d1_nonneg ..⟩
  · intro g i
    by_cases hi : i ≤ k
    · rw [Mor.sends_iff_push]
      simp [F, hi]
    · rw [Mor.sends_iff_pull]
      simp [F, show ¬ i + c g ≤ k by omega]
  · intro j hj
    dsimp [F]
    split_ifs <;> first | omega | simp [Sb.rk_bot, len_copies]

theorem fillers (X : ℕ → C) :
    feasible C m c w (fun j => Fintype.card I * len C (X j)) 0 := by
  apply (sums (fun k : Fin (m+1) => point (X k) k (by omega))).change
  · intro j hj
    rw [Fin.sum_univ_eq_sum_range (fun k => if j=k then Fintype.card I * len C (X k) else 0)]
    simp [Nat.lt_succ_of_le hj]
  · simp

theorem copies_of {a : ℕ → ℝ} {b : ℝ} (h : feasible C m c w a b) :
    feasible C m c w (fun j => Fintype.card I * a j) (Fintype.card I * b) := by
  simpa using sums fun _ : I => h

variable (F : NFlag r (Sb (copies I P)))
    (loss : ∀ g, F.MatLoss (w g) (c g))

include loss

theorem slide (k : ℕ) (hk : k + r ≤ m) :
    feasible C m c w (fun j => rk (F.ge (j-k)) - rk (F.ge (j+1-k))) F.switchD1 := by
  let G : NFlag m (Sb (copies I P)) := {
    ge := fun i => F.ge (i-k)
    anti := fun _ _ h => F.anti (Nat.sub_le_sub_right h k)
    at_zero := by simp
    at_end := F.ge_eq_bot (by omega) }
  refine ⟨P,G, ?_,fun _ _ => rfl, ?_⟩
  · intro g i
    dsimp [G]
    by_cases hi : i ≤ k
    · rw [Mor.sends_iff_push, Nat.sub_eq_zero_of_le hi, F.at_zero]
      exact le_top
    · rw [show i+c g-k = i-k+c g by omega]
      exact loss g _
  · rw [d1_sum, d1_sum]
    refine le_trans (b := ∑ i ∈ range (k+r), exch (G.ge (i+1))) ?_
      (sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _ => exch_nonneg _))
    rw [sum_range_add]
    apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ => exch_nonneg _)
    simp [G, add_assoc]

theorem sliding {s : ℕ} (hs : s + r = m) :
    feasible C m c w (fun j => rk (F.ge (j-s)) - rk (F.ge (j+1))) ((s+1) * F.switchD1) := by
  apply (sums (fun k : Fin (s+1) => slide F loss k (by omega))).change
  · intro j _
    let f k := rk (F.ge (j+1-k))
    rw [Fin.sum_univ_eq_sum_range (fun k => rk (F.ge (j-k)) - rk (F.ge (j+1-k)))]
    simpa [f] using sum_range_sub f (s+1)
  · simp

theorem uniform {s : ℕ} (hs : s + r = m) :
    feasible C m c w (fun _ => Fintype.card I * len C (copies I P))
      (Fintype.card I * ((s+1) * F.switchD1)) := by
  apply (((sliding F loss hs).copies_of.add
    (fillers fun j => (F.ge (j+1)).obj)).add (fillers fun j => (F.ge (j-s)).quot)).change
  · intro j _
    rw [← mul_add, ← mul_add]
    congr 1
    rw [show len C (F.ge (j+1)).obj = rk (F.ge (j+1)) from rfl, sub_add_cancel]
    exact (len C).sb_add_quot _
  · simp

end feasible

omit [QLinear C] in
private theorem d1_le_rms {Q : C} (F : NFlag m (Sb (copies I Q)))
    (hl : 0 < len C (copies (I × I) Q)) :
    F.switchD1 ≤ len C (copies (I × I) Q) * F.switchRms := by
  apply le_of_sq_le_sq _ (mul_nonneg hl.le F.switchRms_nonneg)
  refine F.switchD1_sq_le.trans ?_
  rw [mul_pow, F.switchRms_sq]
  field_simp
  exact le_rfl

/-- Equalize the preliminary seed flag. -/
theorem equalize [Nonempty I] (hr : r = (m+1)/2) (F : NFlag r (Sb (copies I P)))
    (pos : 0 < len C P) (loss : ∀ g, F.MatLoss (w g) (c g))
    (motion : ∀ k < r, ample (F.ge (k+1))) :
    ∃ (Q : C) (G : NFlag m (Sb (copies I Q))), Good c w G := by
  let s := m-r
  have hs : s + r = m := by unfold s; omega
  obtain ⟨Q,G,hl,hd,hm⟩ := feasible.uniform F loss hs
  let d : ℝ := Fintype.card I
  have dp : 0 < d := by unfold d; positivity
  let a := d * len C (copies I P)
  have ap : 0 < a := mul_pos dp (by rw [len_copies]; exact mul_pos dp pos)
  have law : len C (copies I Q) = (m+1)*a := by
    have h : ∑ i ∈ range (m+1), (rk (G.ge i) - rk (G.ge (i+1))) = ∑ _i ∈ range (m+1), a :=
      sum_congr rfl fun i hi => hd i (by simpa using hi)
    rw [sum_range_sub' (fun i => rk (G.ge i))] at h
    simpa [Sb.rk_bot] using h
  refine ⟨Q,G, ?_, ?_, ?_,hl⟩
  · rw [len_copies] at law
    exact pos_of_mul_pos_right (law.symm ▸ mul_pos (by positivity) ap) dp.le
  · intro j hj
    rw [law, hd j hj, mul_div_cancel_left₀ _ (by positivity)]
  · have lf : len C (copies (I × I) P) = a := by
      simp [a,d,len_copies,mul_assoc]
    have lg : len C (copies (I × I) Q) = d * ((m+1)*a) := by
      rw [←law]
      simp [d,len_copies,mul_assoc]
    have lp : 0 < len C (copies (I × I) Q) := by rw [lg]; positivity
    apply le_of_mul_le_mul_left _ lp
    refine le_trans ?_ (hm.trans (d1_le_rms G lp))
    have sf : r * (a/5) ≤ F.switchD1 := by
      rw [d1_sum, ← lf]
      simpa using sum_le_sum (s := range r) fun i hi => show
        len C (copies (I × I) P) / 5 ≤ _ from motion i (mem_range.mp hi)
    have num : ((m : ℝ) + 1) * (m/100) ≤ (s+1) * r / 5 := by
      have hs' : (m : ℝ) + 1 ≤ (s+1) * 2 := by exact_mod_cast show m+1 ≤ (s+1)*2 by omega
      have hr' : (m : ℝ) ≤ r * 2 := by exact_mod_cast show m ≤ r*2 by omega
      nlinarith [mul_le_mul hs' hr' (by positivity) (by positivity)]
    rw [lg, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ dp.le
    linarith only [mul_le_mul_of_nonneg_right num ap.le,
      mul_le_mul_of_nonneg_left sf (show 0 ≤ (s:ℝ)+1 by positivity)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed
