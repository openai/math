module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI

/-!
# Radial estimates

Elementary tools for radius and direction estimates at zoom.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Compass

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc AxK

variable [Zoom] {x y : KV 4}

theorem dot (x : KV 4) : ksp x ⬝ᵥ ksp x = srad x ^ 2 :=
  (K.sq_sqrt (Finset.sum_nonneg (f := fun i => ksp x i * ksp x i) (fun _ _ => mul_self_nonneg _))).symm

theorem coord (x : KV 4) (i : Fin 3) : |ksp x i| ≤ srad x := by
  refine le_of_sq_le_sq ?_ (K.sqrt_nonneg _)
  rw [sq_abs, ← dot, sq]
  exact Finset.single_le_sum (f := fun i => ksp x i * ksp x i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

variable [GenericAPI.SizeTheory]

theorem comp {n : ℕ} (x : KV n) (i : Fin n) : |x i| ≤ Cart.size x :=
  let k : Cart.Index (KV n) := ⟨i,()⟩
  Cart.abs_coord_le_size x k

theorem size_le {n : ℕ} {x : KV n} {r : K}
    (r0 : 0 ≤ r) (h : ∀ i, |x i| ≤ r) : Cart.size x ≤ r :=
  Cart.size_le_iff.mpr ⟨r0, fun i => h i.1⟩

theorem srad_lip (x y : KV 4) :
    |srad x - srad y| ≤ 3 * Cart.size (x-y) := by
  have x0 : 0 ≤ srad x := K.sqrt_nonneg _
  have y0 : 0 ≤ srad y := K.sqrt_nonneg _
  have c0 := Cart.size_nonneg (x-y)
  rcases (add_nonneg x0 y0).eq_or_lt with e | p
  · obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg x0 y0).mp e.symm
    rw [a, b, sub_zero, abs_zero]
    exact mul_nonneg (by norm_num) c0
  apply le_of_mul_le_mul_left _ p
  nth_rw 1 [← abs_of_pos p]
  rw [← abs_mul, ← sq_sub_sq, ← dot, ← dot, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _i : Fin 3, (srad x + srad y) * Cart.size (x-y) :=
        Finset.sum_le_sum fun i _ => by
          rw [← sq, ← sq, sq_sub_sq, abs_mul]
          exact mul_le_mul
            ((abs_add_le ..).trans (add_le_add (coord x i) (coord y i)))
            (comp (x-y) i.succ) (abs_nonneg _) p.le
    _ = _ := by simp; rw [mul_left_comm]

section
omit [GenericAPI.SizeTheory]

theorem decomp (hx : srad x ≠ 0) : srad x • sdir x = ksp x :=
  smul_inv_smul₀ hx _

theorem unit (hx : srad x ≠ 0) : sdir x ⬝ᵥ sdir x = 1 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [mul_one]
  refine Eq.trans ?_ (dot x)
  rw [← decomp hx]
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    sq, mul_assoc]

theorem srad_ray (n : KV 3) (hn : n ⬝ᵥ n = 1)
    (t : K) {r : K} (hr : 0 ≤ r) :
    srad (ktx t (r • n)) = r := by
  rw [srad, ksp_ktx, smul_dotProduct, dotProduct_smul, hn,
    smul_eq_mul, smul_eq_mul, mul_one, ← sq, K.sqrt_sq hr]

theorem on_ray (hx : srad x ≠ 0) (r : K) :
    ktx (x 0) (r • sdir x) = x + (r-srad x) • dr x := by
  change _ = x + _ • ktx 0 (sdir x)
  refine ktx_ext ?_ ?_
  · simp only [Pi.add_apply, Pi.smul_apply, ktx_zero, smul_zero, add_zero]
  · rw [ksp_ktx, ksp_add, ksp_smul, ksp_ktx, sub_smul, decomp hx, add_sub_cancel]

theorem step (hx : srad x ≠ 0) {t : K} (p : 0 ≤ srad x + t) :
    srad (x+t • dr x) = srad x + t := by
  have e := srad_ray _ (unit hx) (x 0) p
  rwa [on_ray hx, add_sub_cancel_left] at e

end

theorem dr_size (x : KV 4) : Cart.size (dr x) ≤ 1 := by
  refine size_le zero_le_one (fun i => ?_)
  change |ktx 0 _ i| ≤ _
  cases i using Fin.cases with
  | zero => rw [ktx_zero, abs_zero]; exact zero_le_one
  | succ i =>
    rw [ktx_succ, Pi.smul_apply, smul_eq_mul]
    have h : 0 ≤ srad x := K.sqrt_nonneg _
    rcases h.eq_or_lt with e|p
    · rw [← e, inv_zero, zero_mul, abs_zero]
      exact zero_le_one
    · rw [← div_eq_inv_mul, abs_div, abs_of_pos p, div_le_one p]
      exact coord x i

theorem dr_lip (hx : 1 ≤ srad x) (hy : srad y ≠ 0) :
    Cart.size (dr x-dr y) ≤ 4 * Cart.size (x-y) := by
  let u (x : KV 4) := srad x • dr x
  have form {z} (h : srad z ≠ 0) : u z = ktx 0 (ksp z) := by
    change srad z • ktx 0 (sdir z) = _
    rw [← ktx_smul, decomp h, mul_zero]
  have b : Cart.size (u x-u y) ≤ Cart.size (x-y) := by
    rw [form (zero_lt_one.trans_le hx).ne', form hy]
    refine size_le (Cart.size_nonneg _) (fun i => ?_)
    cases i using Fin.cases with
    | zero =>
      rw [Pi.sub_apply, ktx_zero, ktx_zero, sub_zero, abs_zero]
      exact Cart.size_nonneg _
    | succ i =>
      rw [Pi.sub_apply, ktx_succ, ktx_succ]
      exact comp (x-y) i.succ
  calc
    _ ≤ |srad x| * Cart.size (dr x-dr y) :=
      le_mul_of_one_le_left (Cart.size_nonneg _) (hx.trans (le_abs_self _))
    _ = Cart.size ((u x-u y) + (srad y-srad x) • dr y) := by
      rw [← Cart.size_smul, smul_sub, sub_smul]
      change Cart.size (u x - _) = Cart.size (_ + (u y - _))
      rw [sub_add_sub_cancel]
    _ ≤ Cart.size (x-y) + 3 * Cart.size (x-y) := by
      apply (Cart.size_add_le ..).trans
      refine add_le_add b ?_
      rw [Cart.size_smul, abs_sub_comm]
      exact (mul_le_of_le_one_right (abs_nonneg _) (dr_size y)).trans (srad_lip x y)
    _ = _ := by rw [show (4:K) = 1+3 by norm_num, add_mul, one_mul]

/-- Simultaneous radial step: use the vector based at y, even to step from x. -/
theorem near_step (hx : 1 ≤ srad x)
    (near : Cart.size (x-y) ≤ 1/120)
    {t : K} (p : 0 ≤ srad x + t) :
    |srad (x+t • dr y) - (srad x + t)| ≤ |t|/10 := by
  have dy := (le_abs_self _).trans ((srad_lip x y).trans
    (mul_le_mul_of_nonneg_left near (by norm_num)))
  have hy : srad y ≠ 0 := by
    intro h
    rw [h, sub_zero] at dy
    exact (by norm_num : ¬ (1:K) ≤ 3*(1/120)) (hx.trans dy)
  rw [← step (zero_lt_one.trans_le hx).ne' p, abs_sub_comm]
  apply (srad_lip _ _).trans
  rw [add_sub_add_left_eq_sub, ← smul_sub, Cart.size_smul]
  calc
    _ ≤ 3 * (|t| * (4 * (1/120))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((dr_lip hx hy).trans
        (mul_le_mul_of_nonneg_left near (by norm_num))) (abs_nonneg _)) (by norm_num)
    _ = _ := by rw [mul_left_comm, div_eq_mul_one_div |t|]; norm_num

theorem cylrad_lip (x y : KV 4) :
    |cylrad x - cylrad y| ≤ 3 * Cart.size (x-y) := by
  let f (z : KV 4) : KV 4 := Function.update z 3 0
  have eq z : cylrad z = srad (f z) := by
    rw [cylrad, srad, dotProduct, Fin.sum_univ_three, sq, sq]
    change _ = K.sqrt (_ + _ + (0:K)*0)
    rw [mul_zero, add_zero]
    rfl
  rw [eq, eq]
  apply (srad_lip _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine size_le (Cart.size_nonneg _) (fun i => ?_)
  rw [Pi.sub_apply]
  by_cases h : i = 3
  · subst i
    change |(0:K) - 0| ≤ _
    rw [sub_zero, abs_zero]
    exact Cart.size_nonneg _
  · rw [show f x i = x i from Function.update_of_ne h ..,
        show f y i = y i from Function.update_of_ne h ..]
    exact comp (x-y) i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Compass
