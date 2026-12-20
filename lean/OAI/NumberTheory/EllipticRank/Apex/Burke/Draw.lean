module
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Draw
open Finset

/-- Route p mass (within s) into q mass, not decreasing values.
Handle largest values first; tail comparison means always room. -/
theorem kernel {Y : Type} [Fintype Y] (v : Y → ℕ) (p : ℕ → ℝ) (nn : ∀ n, 0 ≤ p n)
    (q : Y → ℝ) (qn : ∀ y, 0 ≤ q y) (s : Finset ℕ)
    (h : ∀ k ∈ s, (∑ n ∈ s with k ≤ n, p n) ≤ ∑ y with k ≤ v y, q y) :
    ∃ f : ℕ → Y → ℝ,
      (∀ n y, 0 ≤ f n y) ∧ (∀ n y, f n y ≠ 0 → n ≤ v y) ∧
      (∀ n ∈ s, ∑ y, f n y = p n) ∧ (∀ y, ∑ n ∈ s, f n y ≤ q y) := by
  induction s using Finset.induction_on_min with
  | empty => exact ⟨fun _ _ => 0, by simp [qn]⟩
  | @insert k s lt ih =>
    obtain ⟨f,pos,used,frow,col⟩ := ih (fun n hn => by
      simpa [filter_insert, (lt n hn).not_ge] using h n (mem_insert_of_mem hn))
    let rem (y : Y) := if k ≤ v y then q y - ∑ n ∈ s, f n y else 0
    let total := ∑ y, rem y
    have rem_bound y : rem y ∈ Set.Icc (0 : ℝ) (q y - ∑ n ∈ s, f n y) := by
      simp only [rem,Set.mem_Icc]; split <;> simp [col]
    have ne n (hn : n ∈ s) : n ≠ k := (lt n hn).ne'
    have nk : k ∉ s := fun hh => (ne k hh) rfl
    have total_ge : p k ≤ total := by
      simp only [total,rem,←sum_filter,sum_sub_distrib]
      rw [le_sub_iff_add_le,sum_comm]
      have hk := h k (mem_insert_self ..)
      rw [filter_true_of_mem,sum_insert nk] at hk
      · apply le_trans _ hk
        gcongr with n hn
        rw [←frow _ hn]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => pos _ _
      · simp; exact fun _ hn => (lt _ hn).le
    let a := p k / total
    have an : 0 ≤ a := by cash [nn k] unfold [a]
    refine ⟨fun n y => if n=k then a*rem y else f n y, ?_,?_,?_,?_⟩ <;> dsimp only
    · intro n y; split
      · exact mul_nonneg an (rem_bound y).1
      · exact pos _ _
    · intro n y; split
      · intro h
        subst n; contrapose! h
        simp [rem,h.not_ge]
      · exact used _ _
    · intro n hn; rcases mem_insert.mp hn with rfl | hn
      · simp only [↓reduceIte,←mul_sum]
        change a*total = p n
        cash [nn n] unfold [a]
      · simpa [ne n hn] using frow n hn
    · intro y
      rw [sum_insert nk, ite_eq_left rfl, sum_congr rfl (fun n hn => ite_eq_right (ne n hn))]
      rw [←le_sub_iff_add_le]
      exact le_trans (mul_le_of_le_one_left (rem_bound y).1
        (by cash [nn k] unfold [a])) (rem_bound y).2

/-- Thus for product weights compare sums of increasing costs. -/
theorem dominate {I : Type} [Fintype I] {Y : I → Type} [∀ i, Fintype (Y i)]
    (v : ∀ i, Y i → ℕ)
    (p : I → ℕ → ℝ) (pn : ∀ i n, 0 ≤ p i n)
    (q : ∀ i, Y i → ℝ) (qn : ∀ i y, 0 ≤ q i y)
    (f : (I → ℕ) → ℝ) (mono : Monotone f) (nn : ∀ z, 0 ≤ f z)
    (s : I → Finset ℕ)
    (h : ∀ i, ∀ k ∈ s i, (∑ n ∈ s i with k ≤ n, p i n) ≤ ∑ y with k ≤ v i y, q i y)
    {t : Finset (I → ℕ)} (ht : ∀ z ∈ t, ∀ i, z i ∈ s i) :
    (∑ z ∈ t, (∏ i, p i (z i)) * f z) ≤
      ∑ y : ∀ i, Y i, (∏ i, q i (y i)) * f (fun i => v i (y i)) := by
  choose a pos use' rows cols using fun i => kernel (v i) (p i) (pn i)
    (q i) (qn i) (s i) (h i)
  calc
    _ = ∑ z ∈ t, ∑ y : ∀ i, Y i, (∏ i, a i (z i) (y i)) * f z := by
      refine sum_congr rfl fun z hz => ?_
      rw [←sum_mul, ← Fintype.prod_sum (fun i => a i (z i)),
          prod_congr rfl (fun i _ => rows i _ (ht _ hz i))]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum; intro y _
      calc
        _ ≤ (∑ z ∈ t, ∏ i, a i (z i) (y i)) * f (fun i => v i (y i)) := by
          rw [sum_mul]; apply sum_le_sum; intro z _
          by_cases he : ∏ i, a i (z i) (y i) = 0
          · simp [he]
          exact mul_le_mul_of_nonneg_left (mono fun i => use' _ _ _
            (prod_ne_zero_iff.mp he _ (mem_univ i))) (prod_nonneg fun _ _ => pos ..)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (nn _)
          refine le_trans ?_ (prod_le_prod₀
            (fun i _ => sum_nonneg fun _ _ => pos ..) (fun i _ => cols i (y i)))
          rw [prod_univ_sum]
          exact sum_le_sum_of_subset_of_nonneg
            (fun z hz => Fintype.mem_piFinset.mpr (ht z hz))
            (fun _ _ _ => prod_nonneg fun _ _ => pos ..)

end Draw
end OAI.NumberTheory.EllipticRank.Apex
