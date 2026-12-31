module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.District
public import OAI.NumberTheory.Langlands.Base.Regular
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight

/-! Recover full weighted error bound from one error sample per prime. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool

open Finset

private lemma maximum {I J : Type} {s : Finset I} {f : I → J} {w g : I → ℝ} {c : ℝ}
    [DecidableEq J]
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ j, ∑ i ∈ s with f i = j, w i ≤ 1)
    (hg : ∀ i ∈ s, 0 ≤ g i)
    (h : ∀ r ⊆ s, Set.InjOn f r → ∑ i ∈ r, g i ≤ c) :
    ∑ i ∈ s, w i * g i ≤ c := by
  classical
  rcases s.eq_empty_or_nonempty with e|⟨x,_⟩
  · simpa [e] using h ∅ (by simp) (by simp)
  let t := s.image f
  have : Nonempty I := ⟨x⟩
  choose! a ha high using
    fun j (hj : j ∈ t) => exists_max_image (s.filter (fun i => f i = j)) g (by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩)
  have ok j hj := mem_filter.mp (ha j hj)

  have hi : Set.InjOn a t := by
    intro i hi j hj e
    rw [← (ok i hi).2, ← (ok j hj).2, e]
  apply le_trans _ (h (t.image a) ?_ ?_)
  · rw [sum_image hi, ← sum_fiberwise_of_maps_to (g := f) (t := t) (fun i h => mem_image_of_mem _ h)]
    refine sum_le_sum fun j hj => ?_
    apply le_trans _ (mul_le_of_le_one_left (hg _ (ok j hj).1) (hm j))
    rw [sum_mul]
    exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (high j hj i hi) (hw i))
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (ok j hj).1
  · intro i hi k hk e
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
    rw [(ok j hj).2, (ok l hl).2] at e
    rw [e]

variable (B : Base) [B.Regular] {E : GField}

lemma weight_abovePrime (p : Nat.Primes) :
    ∑ v : AbovePrime E p, (posts B (E := E) ⟨p,v⟩).weight = 1 := by
  simp only [posts, Base.Regular.weight]
  exact FinPlace.sum_weight_abovePrime E p

lemma overdue {s : Finset (Cell E)} {g : Cell E → ℝ} {c : ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i)
    (h : ∀ r ⊆ s, Set.InjOn (fun i : Cell E => i.1) r → ∑ i ∈ r, g i ≤ c) :
    ∑ i ∈ s, (posts B i).weight * g i ≤ c := by
  classical
  refine maximum (fun i => (posts B i).weight_pos.le) (fun p => ?_) hg h
  have eqn : ∑ i ∈ univ.image (Sigma.mk p : _ → Cell E), (posts B i).weight = 1 := by
    rw [sum_image]
    · exact weight_abovePrime ..
    · intro v _ v' _ e; simpa using e
  rw [← eqn]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => (posts B i).weight_pos.le)
  rintro ⟨q,v⟩ h
  obtain ⟨-, e⟩ := mem_filter.mp h
  change q = p at e
  subst q
  exact mem_image_of_mem _ (mem_univ _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
