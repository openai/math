module
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Geom

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
open Die Finset

variable {I J : Type} [Fintype I] [Fintype J] {A : I → ℝ} {f : (I → ℕ) → ℝ}
variable {x : J → I} {y : I}

/-- Scalar service: if y has enough resource to serve all x-demand,
assume payoff at least total demand. Lower bound expectation:
sum over shipped states (injectively raise y by demand), use
Bernoulli inequality for weight factor and second moment. -/
theorem single (h : ∀ i, 0 ≤ A i) (inj : Function.Injective x) (ne : ∀ j, x j ≠ y)
    (pay : ∀ z : I → ℕ, (∑ j, z (x j)) ≤ z y → (∑ j, (z (x j):ℝ)) ≤ f z)
    (nn : ∀ z, 0 ≤ f z)
    {a : ℝ} (hf : (iid A).Mean f a) :
    let M := ∑ j, A (x j)
    M * (1 - (2*M+1)/(A y+1)) ≤ a := by
  intro M
  let n (z : I → ℕ) := ∑ j, z (x j)
  let ship (z : I → ℕ) (i : I) := z i + if i=y then n z else 0
  have ship_n z : n (ship z) = n z := by simp [n,ship,ne]
  have hi : Function.Injective ship := by
    intro z w e
    have g := congrArg n e
    simp only [ship_n] at g
    funext i
    exact Nat.add_right_cancel (show z i + (if i=y then n z else 0) = _
      from by rw [g]; simpa [ship,g] using congrFun e i)
  have hy := h y
  have wage (z) : (iid A).w z * ((n z:ℝ) - (A y+1)⁻¹ * (n z:ℝ)^2)
      ≤ (iid A).w (ship z) * f (ship z) := by
    have py : (n z:ℝ) ≤ f (ship z) := by
      rw [←ship_n z]
      unfold n; rw [Nat.cast_sum]
      apply pay
      change n (ship z) ≤ _
      rw [ship_n]
      simp [ship]
    rw [show (iid A).w (ship z) = (iid A).w z * ratio (A y)^n z by
      simp only [iid,Die.pi,geom,Function.comp_apply,ship,pow_add,←mul_assoc]
      rw [prod_mul_distrib]
      simp [apply_ite]]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (?_ : _ ≤ _) ((iid A).nn z)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left py (pow_nonneg (ratio_nonneg _) _))
    rw [show ratio (A y) = 1 + -(A y+1)⁻¹ by cash unfold [ratio]]
    nlinarith only [mul_le_mul_of_nonneg_right
      (one_add_mul_le_pow (show -2 ≤ -(A y+1)⁻¹ by cash) (n z)) (Nat.cast_nonneg (n z))]
  let V := ∑ j, A (x j)*(A (x j)+1)
  have m1 : (iid A).Mean (fun z => (n z:ℝ)) M := by simpa [M,n] using iid_first h x
  have m2 : (iid A).Mean (fun z => (n z:ℝ)^2) (V+M^2) := by
    convert! ((iid_second h inj).add (m1.scale (2*M))).sub (mean_const _ (M^2)) using 1
    · ext; simp only [n,M,Nat.cast_sum]; ring
    · unfold V; ring
  have vv : V ≤ M*(M+1) := by
    calc
      _ ≤ ∑ j, A (x j)*(M+1) := by
        apply sum_le_sum; intro j hj
        exact mul_le_mul_of_nonneg_left
          (by gcongr; exact single_le_sum (fun _ _ => h _) hj) (h _)
      _ = _ := by rw [← sum_mul]
  refine le_trans (b := M - (A y+1)⁻¹ * (V+M^2)) (by cash) ?_
  apply hasSum_le_of_sum_le (m1.sub (m2.scale _))
  intro s
  refine (sum_le_sum (fun z _ => wage z)).trans ?_
  simpa only [sum_map] using! sum_le_hasSum (s.map ⟨_,hi⟩)
    (fun z _ => mul_nonneg ((iid A).nn z) (nn z)) hf

end Burke
end OAI.NumberTheory.EllipticRank.Apex
