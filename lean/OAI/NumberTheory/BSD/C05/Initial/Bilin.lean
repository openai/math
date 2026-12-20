module

public import OAI.NumberTheory.BSD.C05.Gauss.Cov
public import OAI.NumberTheory.BSD.C05.Initial.PermForm
public import OAI.NumberTheory.BSD.C05.Frame.Quad

/-!
# Moments of bilinear maps on the two white halves
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD

open MeasureTheory ProbabilityTheory

variable {ι κ E V : Type*} [Fintype ι] [Fintype κ]
variable [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private theorem coordLpTwo (i : ι) : MemLp (fun x => x i) 2 (white ι) :=
  (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
    (measurePreserving_eval (fun _ => gaussianReal 0 1) i)

/-- Product coordinates have zero mean. -/
theorem av_white_prod_coord (i : ι) (j : κ) :
    av ((white ι).prod (white κ)) (fun z => z.1 i * z.2 j) = 0 := by
  rw [av_eq, integral_prod_mul (fun x : ι → ℝ => x i) (fun y : κ → ℝ => y j),
    integral_white_coord, zero_mul]
  exact ((coordLpTwo i).integrable (by norm_num)).mul_prod
    ((coordLpTwo j).integrable (by norm_num))

section Dec

variable [DecidableEq ι] [DecidableEq κ]

/-- Product coordinates are orthonormal. -/
theorem av_white_prod_coord_mul (p q : ι × κ) :
    av ((white ι).prod (white κ)) (fun z =>
      (z.1 p.1 * z.2 p.2) * (z.1 q.1 * z.2 q.2)) =
    if p = q then 1 else 0 := by
  conv_lhs =>
    enter [2, z]
    rw [mul_mul_mul_comm]
  rw [av_eq, integral_prod_mul (fun x : ι → ℝ => x p.1 * x q.1)
    (fun y : κ → ℝ => y p.2 * y q.2)]
  · by_cases h : p.2 = q.2 <;> simp [integral_white_mul, Prod.ext_iff, h]
  · exact ((coordLpTwo _).integrable_mul (coordLpTwo _)).mul_prod
      ((coordLpTwo _).integrable_mul (coordLpTwo _))

theorem sum_single_bilin (B : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) →ₗ[ℝ] E)
    (x : ι → ℝ) (y : κ → ℝ) :
    ∑ i, ∑ j, (x i * y j) • B (Pi.single i 1) (Pi.single j 1) = B x y := by
  calc
    _ = B (∑ i, x i • Pi.single i 1) (∑ j, y j • Pi.single j 1) := by
      rw [map_sum B, LinearMap.sum_apply]
      simp [smul_smul, mul_comm]
    _ = B x y := by simp [← Pi.single_smul, Finset.univ_sum_single]

/-- The average of a quadratic map on the bilinear image reduces to a finite sum. -/
theorem av_white_prod_bilin_quad
    (B : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) →ₗ[ℝ] E)
    (Q : QuadraticMap ℝ E V) :
    av ((white ι).prod (white κ)) (fun z => Q (B z.1 z.2)) =
    ∑ i, ∑ j, Q (B (Pi.single i 1) (Pi.single j 1)) := by
  simpa only [Fintype.sum_prod_type, sum_single_bilin] using
    (av_quad_of_moments (μ := (white ι).prod (white κ))
      (fun z (p : ι × κ) => z.1 p.1 * z.2 p.2) av_white_prod_coord_mul
      Q (fun p : ι × κ => B (Pi.single p.1 1) (Pi.single p.2 1)))

theorem av_white_prod_bilin_mul
    (B C : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) →ₗ[ℝ] ℝ) :
    av ((white ι).prod (white κ)) (fun z => B z.1 z.2 * C z.1 z.2) =
    ∑ i, ∑ j, B (Pi.single i 1) (Pi.single j 1) * C (Pi.single i 1) (Pi.single j 1) := by
  let BC : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun x => (B x).prod (C x)
      map_add' := by intros; ext <;> simp
      map_smul' := by intros; ext <;> simp }
  exact av_white_prod_bilin_quad BC
    (QuadraticMap.linMulLin (LinearMap.fst ..) (LinearMap.snd ..))

theorem av_white_prod_bilin_sq
    (B : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) →ₗ[ℝ] ℝ) :
    av ((white ι).prod (white κ)) (fun z => B z.1 z.2 ^ 2) =
    ∑ i, ∑ j, B (Pi.single i 1) (Pi.single j 1) ^ 2 := by
  simpa only [sq] using av_white_prod_bilin_mul B B

theorem av_white_prod_bilin_norm_sq
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) →ₗ[ℝ] H) :
    av ((white ι).prod (white κ)) (fun z => ‖B z.1 z.2‖ ^ 2) =
    ∑ i, ∑ j, ‖B (Pi.single i 1) (Pi.single j 1)‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  exact av_white_prod_bilin_quad B (LinearMap.BilinMap.toQuadraticMap (innerₗ H))

open GFrame

private theorem av_white_prod_coord_quad {q : (κ → ℝ) → V} (h : Quad q) (i j : ι) :
    av ((white ι).prod (white κ)) (fun z => (z.1 i * z.1 j) • q z.2) =
    if i = j then ∑ k, q (Pi.single k 1) else 0 := by
  obtain ⟨B, hB⟩ := h.diagonalize
  have key (k l) :
      av ((white ι).prod (white κ)) (fun z => z.1 i * z.1 j * (z.2 k * z.2 l)) =
      if (i, k) = (j, l) then 1 else 0 := by
    conv_lhs =>
      enter [2, z]
      rw [mul_mul_mul_comm]
    exact av_white_prod_coord_mul (i, k) (j, l)
  conv_lhs =>
    enter [2, z]
    rw [← hB, ← sum_single_bilin]
  simp only [Finset.smul_sum, smul_smul, av_sum, av_smul_const, key]
  by_cases heq : i = j <;> simp [heq, hB]

/-- The average of a separately quadratic map reduces to a finite sum. -/
theorem av_white_prod_biquad {q : (ι → ℝ) → (κ → ℝ) → V}
    (hL : ∀ y, Quad (fun x => q x y))
    (hR : ∀ x, Quad (q x)) :
    av ((white ι).prod (white κ)) (fun z => q z.1 z.2) =
    ∑ i, ∑ j, q (Pi.single i 1) (Pi.single j 1) := by
  choose Q hQ using hL
  have eq (x y) : Q y x = q x y := (congrFun (hQ y) x).symm
  let B := fun y => QuadraticMap.associatedHom ℝ (Q y)
  have diag (x y) : B y x x = q x y :=
    ((Q y).associated_eq_self_apply ℝ x).trans (eq x y)
  have coeff (x z) : Quad (fun y => B y x z) := by
    simp only [B, QuadraticMap.associated_apply, eq]
    exact (((hR _).sub (hR _)).sub (hR _)).smul _
  conv_lhs =>
    enter [2, z]
    rw [← diag, ← sum_single_bilin]
  simp_rw [av_sum]
  simp_rw [fun i j => av_white_prod_coord_quad (coeff (Pi.single i 1) (Pi.single j 1)) i j]
  simp [diag]

end Dec

theorem av_white_prod_bilin
    (B : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) →ₗ[ℝ] V) :
    av ((white ι).prod (white κ)) (fun z => B z.1 z.2) = 0 := by
  classical
  conv_lhs =>
    enter [2, z]
    rw [← sum_single_bilin]
  simp [av_white_prod_coord]

namespace Sep

variable (π : Equiv.Perm ι)

theorem permBilin_single [DecidableEq ι] (i j : ι) :
    permBilin π (Pi.single i 1) (Pi.single j 1) =
    if π i = j then 1 / Real.sqrt (Fintype.card ι) else 0 := by
  rw [permBilin_apply, Finset.sum_eq_single i]
  · by_cases h : π i = j <;> simp [h]
  · intro k _ hk
    simp [Pi.single_apply, hk]
  · simp

theorem av_permBilin : av (GFrame.base ι) (fun z => permBilin π z.1 z.2) = 0 :=
  av_white_prod_bilin (permBilin π)

theorem av_permBilin_sq [Nonempty ι] :
    av (GFrame.base ι) (fun z => permBilin π z.1 z.2 ^ 2) = 1 := by
  classical
  rw [GFrame.base, av_white_prod_bilin_sq]
  have hc : (0 : ℝ) < Fintype.card ι := by positivity
  simp [permBilin_single, apply_ite (· ^ 2), inv_pow, Real.sq_sqrt hc.le, hc.ne']

end Sep

end OAI.NumberTheory.BSD
