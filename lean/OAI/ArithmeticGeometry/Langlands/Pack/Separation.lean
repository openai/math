module

public import OAI.ArithmeticGeometry.Langlands.Pack.NF.Lattice

/-!
# Separation at the ground place

For a nonzero algebraic integer x in our fixed number field,
of coordinate width at most H, we get
`bump K H ≤ C * H^d * ‖f x‖`, d the dimension.
This follows by two determinant estimates: ordinary and ground-field.
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack

open Matrix Fintype Finset

section det
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K]

/-- Crude determinant bound. -/
theorem col_bound (M : Matrix ι ι K) (w : ι → ℝ)
    (h : ∀ i j, ‖M i j‖ ≤ w j) :
    ‖M.det‖ ≤ (card ι).factorial * ∏ j, w j := by
  rw [det_apply']
  have : (card ι).factorial * ∏ j, w j =
      ∑ _σ : Equiv.Perm ι, ∏ j, w j := by simp [Fintype.card_perm]
  rw [this]
  refine norm_sum_le_of_le _ fun σ _ ↦ ?_
  rw [norm_mul, norm_prod]
  have hs (u : ℤˣ) : ‖((u:ℤ) : K)‖ = 1 := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [hs, one_mul]
  exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ h _ _)

variable [Nonempty ι]

theorem eigen_bound (M : Matrix ι ι K) (c : ι → K) (hc : ∀ i, c i ≠ 0)
    (x : K) (hx : ∀ k, ∑ i, c i * M k i = c k * x)
    {B : ℝ} (hB : ∀ i j, ‖M i j‖ ≤ B) :
    ‖M.det‖ * B ≤ B^(card ι) * ((card ι).factorial * ‖x‖) := by
  obtain ⟨j,hj⟩ := Finite.exists_max (fun i ↦ ‖c i‖)
  let w := Function.update (fun _ ↦ B) j (‖c j‖ * ‖x‖)
  have h : ‖c j‖ * ‖M.det‖ ≤ (card ι).factorial * ∏ i, w i := by
    rw [← norm_mul, ← smul_eq_mul, ← det_updateCol_sum]
    apply col_bound _ w
    intro k i
    rcases eq_or_ne i j with rfl|ne
    · rw [updateCol_self]
      simp_rw [smul_eq_mul, hx, norm_mul]
      simp only [w, Function.update_self]
      exact mul_le_mul_of_nonneg_right (hj _) (norm_nonneg _)
    · rw [updateCol_ne ne]
      simp only [w, Function.update_of_ne ne]
      exact hB k i
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB j j)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (hc j))
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right h B0).trans
  apply le_of_eq
  unfold w
  rw [prod_update_of_mem (mem_univ j)]
  rw [← card_univ, ← prod_const]
  rw [sdiff_singleton_eq_erase, ← prod_erase_mul _ _ (mem_univ j)]
  ring

theorem int_eigen_bound [Ground K] (M : Matrix ι ι ℤ) (nd : M.det ≠ 0)
    (c : ι → K) (hc : ∀ i, c i ≠ 0)
    (x : K) (hx : ∀ k, ∑ i, c i * (M k i : K) = c k * x)
    {H : ℝ} (hp : 0 < H) (h : ∀ i j, |(M i j : ℝ)| ≤ H) :
    bump K H ≤ (((card ι).factorial : ℝ)^2 * H^(card ι)) * ‖x‖ := by
  let F := ((card ι).factorial : ℝ)
  have hF : 1 ≤ F := by unfold F;  exact_mod_cast Nat.factorial_pos _
  have hu : |(M.det : ℝ)| ≤ F * H^(card ι) := by
    have g := col_bound ((Int.castRingHom ℝ).mapMatrix M) (fun _ ↦ H) h
    rw [← RingHom.map_det, prod_const, card_univ] at g
    exact g
  have bp := bump_pos K hp
  have lo := bump_le_int K hu nd
  rw [bump_mul, bump_pow] at lo
  have hi := eigen_bound ((Int.castRingHom K).mapMatrix M) c hc x hx
    (fun i j ↦ int_le_bump K (h i j))
  rw [← RingHom.map_det, Int.coe_castRingHom] at hi

  apply le_of_mul_le_mul_left _ (pow_pos bp (card ι))
  calc
    (bump K H)^(card ι) * bump K H
        ≤ (‖(M.det : K)‖ * (F * H^(card ι))) * bump K H := by
          gcongr
          exact (le_mul_of_one_le_left (by positivity) (bump_bounds K hF).1).trans lo
    _ = (‖(M.det : K)‖ * bump K H) * (F * H^(card ι)) := by ring
    _ ≤ ((bump K H)^(card ι) * (F * ‖x‖)) * (F * H^(card ι)) := by
      exact mul_le_mul_of_nonneg_right hi (by positivity)
    _ = _ := by unfold F; ring

end det

namespace NF

variable {K E : Type} [NormedField K] [Field E] [NumberField E]

public theorem lower_bound [Ground K] (f : E →+* K) :
    ∃ C : ℝ, ∀ (x : E) (H : ℝ), IsIntegral ℤ x → wide x ≤ H → 0 < H → x ≠ 0 →
      bump K H ≤ (C * H^rank E) * ‖f x‖ := by
  classical
  obtain ⟨C₀,hC⟩ := wide_mul_bound E
  let C := max 1 C₀
  have h1 : 1 ≤ C := le_max_left ..
  have h0 : 0 < C := by linarith
  refine ⟨((rank E).factorial : ℝ)^2 * C^rank E, fun x H hx hw hp ne ↦ ?_⟩
  let b := basis E
  choose z hz using fun j ↦ icoord (hx.mul (integral j))
  -- column j contains coordinates of x * b j (matrix M transposed)
  let M : Matrix (Axis E) (Axis E) ℤ := .of z
  have hz' (j i) : coord (x * b j) i = M j i := hz j i
  have he : (Int.castRingHom ℚ).mapMatrix M = (Algebra.leftMulMatrix b x)ᵀ := by
    ext j i
    rw [transpose_apply, Algebra.leftMulMatrix_eq_repr_mul]
    exact (hz' j i).symm.trans (coord_repr ..)
  have nd : M.det ≠ 0 := by
    have hu := isUnit_iff_isUnit_det _ |>.mp ((isUnit_iff_ne_zero.mpr ne).map
      (Algebra.leftMulMatrix b))
    have nd' : (Int.castRingHom ℚ) M.det ≠ 0 := by
      rw [RingHom.map_det, he, det_transpose]
      exact hu.ne_zero
    exact fun h ↦ nd' (by rw [h,map_zero])

  have hm (j i) : |(M j i : ℝ)| ≤ C * H := by
    have hi : |(coord (x*b j) i : ℝ)| ≤ C * H := by
      apply (abs_le_wide ..).trans ((hC ..).trans ?_)
      conv_rhs => rw [← mul_one (C * H)]
      apply mul_le_mul _ (wide_basis _) (wide_nonneg _) (by positivity)
      exact mul_le_mul (le_max_right ..) hw (wide_nonneg _) h0.le
    simpa [hz'] using hi
  have hc (j) : f (b j) ≠ 0 := (map_ne_zero f).mpr (b.ne_zero j)
  have heig (j) : ∑ i, f (b i) * M j i = f (b j) * f x := by
    rw [mul_comm (f _) (f _), ← map_mul]
    conv_rhs => rw [← coord_sum (x * b j), map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hz', Rat.smul_def, map_mul, Rat.cast_intCast, map_intCast, mul_comm]
  have hl := int_eigen_bound M nd (fun i ↦ f (b i)) hc _ heig (by positivity) hm
  rw [mul_pow, ← mul_assoc, bump_mul] at hl
  exact (le_mul_of_one_le_left (bump_pos K hp).le (bump_bounds K h1).1).trans hl

/-- Companion upper bound. -/
public theorem upper_bound [Ground K] (f : E →+* K) :
    ∃ C : ℝ, ∀ (x : E) (H : ℝ), IsIntegral ℤ x → wide x ≤ H →
      ‖f x‖ ≤ C * bump K H := by
  refine ⟨∑ i, ‖f (basis E i)‖, fun x H hx hw ↦ ?_⟩
  rw [← coord_sum x, map_sum, sum_mul]
  apply norm_sum_le_of_le
  intro i _
  obtain ⟨z,hz⟩ := icoord hx i
  rw [hz, Rat.smul_def, Rat.cast_intCast, map_mul, map_intCast, norm_mul, mul_comm]
  have hi := wide_le.mp hw i
  rw [hz, Rat.cast_intCast] at hi
  exact mul_le_mul_of_nonneg_left (int_le_bump K hi) (norm_nonneg _)

end NF
end OAI.ArithmeticGeometry.Langlands.Pack
