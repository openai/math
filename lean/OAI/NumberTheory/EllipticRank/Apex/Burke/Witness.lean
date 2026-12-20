module
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Coupon
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Income

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Burke _root_.OAI.NumberTheory.EllipticRank.Apex.Flag MvPolynomial

namespace Fleet
variable (F : Fleet)
variable {K : Type} [CommRing K]

/-- Column with given lead monomial, scoring packed bonuses.
Multiply determinants for optimal packing and fill out with variables. -/
theorem witness (f : Fuel (MvPolynomial F.Slot K)) (s : ℝ) (e : F.I → ℝ)
    (var : ∀ i, f.ok s (X i))
    (out : ∀ j, f.ok (2*s+e j.1) (F.quad K j))
    (a : F.Slot →₀ ℕ) :
    ∃ p, Lead F.weight p a ∧
      f.ok (linear (fun _ => s) a + F.income e a) p := by
  have pack k : Packs (fun i j => a (F.x k i j))
      (fun i j => a (F.y k j i)) ((F.patch k).win a) :=
    Burke.win ..
  choose U fin r hx hy goal using pack
  let b := ∑ k, ∑ u, path k (r k u)
  have budget : b ≤ a := by
    rintro ⟨k,t⟩
    simp only [b,Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)
      (fun _ _ ne => Finset.sum_eq_zero fun u _ => path_out _ (r _ u) k ne t)]
    rcases t with ⟨i,j⟩|⟨j,i⟩
    · change ∑ u, path k (r k u) (F.x k i j) ≤ _
      simp_rw [path_at_x]
      exact hx k i j
    · change ∑ u, path k (r k u) (F.y k j i) ≤ _
      simp_rw [path_at_y]
      exact hy k i j
  obtain ⟨c,eq⟩ := exists_add_of_le budget
  rw [add_comm] at eq
  refine ⟨monomial c 1 * ∏ k, ∏ u, (mat k (r k u) K).det, ?_, ?_⟩
  · rw [eq]
    exact (Lead.mon _ _).mul (Lead.prod _ fun k _ => Lead.prod _ fun u _ => lead k (r k u) _)
  · nth_rw 1 [eq]
    rw [map_add,add_assoc]
    apply f.mul (f.mon (s := fun _ => s) var _)
    rw [income,show b = ∑ k, ∑ u, path k (r k u) from rfl,
      map_sum,←Finset.sum_add_distrib]
    refine f.prod _ fun k _ => ?_
    rw [map_sum,goal,Nat.cast_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    exact f.prod _ fun u _ => coupon k (r k u) f s e var out

end Fleet
end OAI.NumberTheory.EllipticRank.Apex
