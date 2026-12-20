module
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Mean
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
open Die

def ratio (a : ℝ) : ℝ := max a 0 / (max a 0 + 1)

theorem ratio_nonneg (a : ℝ) : 0 ≤ ratio a := by cash unfold [ratio]

theorem ratio_lt (a : ℝ) : |ratio a| < 1 := by cash unfold [ratio]

/-- Geometric on ℕ, parametrized by mean (clamped below at zero). -/
def geom (a : ℝ) : Die ℕ where
  w n := (1-ratio a) * ratio a ^ n
  nn n := mul_nonneg (by cash [ratio_lt a]) (pow_nonneg (ratio_nonneg a) _)
  total := by
    have h := (hasSum_geometric_of_abs_lt_one (ratio_lt a)).mul_left (1-ratio a)
    rwa [mul_inv_cancel₀ (by cash [ratio_lt a])] at h

variable {a : ℝ}

theorem geom_first (ha : 0 ≤ a) : (geom a).Mean (fun n => n) a := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖ratio a‖ < 1 by simpa using ratio_lt a)).mul_left (1-ratio a)
  simp only [Mean,geom]
  convert! h using 1
  · ext; ring
  · cash unfold [ratio]

theorem geom_second (ha : 0 ≤ a) : (geom a).Mean (fun n => ((n:ℝ)-a)^2) (a*(a+1)) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one 2
    (show ‖ratio a‖ < 1 by simpa using ratio_lt a)
  have k : (geom a).Mean (fun n => ((n:ℝ)+2)*(n+1)) (2*(a+1)^2) := by
    simp only [Mean,geom]
    convert! h.mul_left (2*(1-ratio a)) using 1
    · ext n
      have eq : (n+2).choose 2 * 2 = (n+2)*(n+1) := by
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq (n+1) 1).symm
      rw [← show (((n+2).choose 2:ℕ):ℝ)*2 = ((n:ℝ)+2)*(n+1) by exact_mod_cast eq]
      ring
    · rw [show 1-ratio a = 1/(a+1) by cash unfold [ratio]]
      norm_num
      field_simp
  convert! (k.sub ((geom_first ha).scale (3+2*a))).add (mean_const _ (a^2-2)) using 1
  · ext; ring
  · ring

variable {I J : Type} [Fintype I] [Fintype J] {A : I → ℝ}

/-- Independent geometrics (not necessarily identically distributed!). -/
def iid (A : I → ℝ) := Die.pi (geom ∘ A)

theorem iid_first (h : ∀ i, 0 ≤ A i) (s : J → I) :
    (iid A).Mean (fun z => ∑ j, (z (s j):ℝ)) (∑ j, A (s j)) :=
  Mean.sum fun _ => at_mean (p := geom ∘ A) _ (geom_first (h _))

/-- Variance of sum on distinct coordinates. -/
theorem iid_second (h : ∀ i, 0 ≤ A i) {s : J → I} (inj : Function.Injective s) :
    (iid A).Mean (fun z => ((∑ j, (z (s j):ℝ)) - ∑ j, A (s j))^2)
      (∑ j, A (s j) * (A (s j)+1)) := by
  have zero (i : I) : (geom (A i)).Mean (fun n => (n:ℝ) - A i) 0 := by
    simpa using (geom_first (h i)).sub (mean_const _ (A i))
  have step (j k : J) : (iid A).Mean
      (fun z => ((z (s j):ℝ)-A (s j))*((z (s k):ℝ)-A (s k)))
      (if j=k then A (s j)*(A (s j)+1) else 0) := by
    split
    · subst k
      simpa only [pow_two,iid] using at_mean (p := geom ∘ A) _ (geom_second (h (s j)))
    · simpa [iid] using at2_mean (p := geom ∘ A) (inj.ne ‹_›) (zero (s j)) (zero (s k))
  simp only [←Finset.sum_sub_distrib, pow_two, Finset.sum_mul_sum]
  simpa using Mean.sum fun j => Mean.sum (step j)

/-- Total geometric tail. -/
theorem geom_tail (a : ℝ) (k : ℕ) :
    (geom a).Mean (fun n => if k ≤ n then 1 else 0) (ratio a ^ k) := by
  unfold Mean
  rw [←hasSum_nat_add_iff' k]
  have e : ∑ n ∈ Finset.range k,
      (geom a).w n * (if k ≤ n then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun n hn => by simp [(Finset.mem_range.mp hn).not_ge]
  rw [e]
  simpa [geom, pow_add, ←mul_assoc] using (geom a).total.mul_right (ratio a ^ k)

end Burke
end OAI.NumberTheory.EllipticRank.Apex
