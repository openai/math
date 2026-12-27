module
public import Mathlib.Analysis.Matrix.Spectrum

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Ladder

/-!
# Rational Casimir damping

We need an Arch Frobenius bound uniformly for every coefficient, not
the naive exponential-in-copy-count norm. At the hub multiply by the
inverse of a truncated positive function of the Casimir, paying
only logarithmic determinant.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal

open Ladder Real _root_.Matrix Matrix
open scoped _root_.Matrix

namespace Damper

variable {A : Type} [Fintype A] [DecidableEq A]

def lift (M : Square A) := M.map (algebraMap ℚ ℝ)

omit [DecidableEq A] in
theorem lift_mul (M N : Square A) : lift (M*N) = lift M * lift N := by
  simp [lift]

theorem lift_pow (M : Square A) (j : ℕ) : lift (M^j) = lift M ^ j := by
  induction j with
  | zero => simp [lift]
  | succ j ih => rw [pow_succ,pow_succ,lift_mul,ih]

omit [Fintype A] [DecidableEq A] in
theorem lift_smul (x : ℚ) (M : Square A) : lift (x • M) = (x : ℝ) • lift M := by
  ext; simp [lift]

theorem lift_det (M : Square A) : det (lift M) = (M.det : ℝ) :=
  ((algebraMap ℚ ℝ).map_det M).symm

omit [Fintype A] [DecidableEq A] in
theorem lift_add (M N : Square A) : lift (M+N) = lift M + lift N := by ext; simp [lift]

omit [Fintype A] [DecidableEq A] in
theorem lift_T (M : Square A) : lift Mᵀ = (lift M)ᵀ := rfl

omit [DecidableEq A] in
theorem herm (E : Square A) : (lift (casimir E)).IsHermitian := by
  have : (casimir E)ᵀ = casimir E := by simp [casimir,weight_symm]
  simp [IsHermitian,← lift_T,this]

omit [DecidableEq A] in
theorem dot_pair (M : Matrix A A ℝ) (v) :
    (v ᵥ* M) ⬝ᵥ (v ᵥ* M) = (v ᵥ* (M*Mᵀ)) ⬝ᵥ v := by
  conv_rhs => rw [← vecMul_vecMul,← dotProduct_mulVec,mulVec_transpose]

variable {E : Square A} {v : A → ℝ} {x : ℝ}

def Eigen (E : Square A) (v : A → ℝ) (x : ℝ) :=
  v ᵥ* lift (casimir E) = x • v

omit [DecidableEq A] in
theorem Eigen.step (h : Eigen E v x) :
    (v ᵥ* lift E) ⬝ᵥ (v ᵥ* lift E) ≤ x * (v ⬝ᵥ v) := by
  have c (M : Matrix A A ℝ) : 0 ≤ (v ᵥ* M) ⬝ᵥ (v ᵥ* M) := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  rw [← smul_eq_mul,← smul_dotProduct,← h]
  simp only [casimir,lift_add,lift_mul,vecMul_add,add_dotProduct]
  have e : (lift (weight E))ᵀ = lift (weight E) := by rw [← lift_T, weight_symm]
  simpa only [dot_pair,lift_T,e,transpose_transpose,add_zero] using
    (add_le_add (add_le_add (add_le_add (le_refl ((v ᵥ* lift E) ⬝ᵥ (v ᵥ* lift E))) (c (lift Eᵀ)))
      (add_nonneg (c (lift E)) (c (lift Eᵀ)))) (c (lift (weight E))))

omit [DecidableEq A] in
theorem Eigen.move (h : Eigen E v x) (u : Raising E) : Eigen E (v ᵥ* lift E) x := by
  rw [Eigen, vecMul_vecMul, ← lift_mul, ← u.comm, lift_mul,
    ← vecMul_vecMul,h,smul_vecMul]

theorem Eigen.grow (h : Eigen E v x) (u : Raising E) (hx : 0 ≤ x) (j : ℕ) :
    (v ᵥ* lift (E^j)) ⬝ᵥ (v ᵥ* lift (E^j)) ≤ x^j * (v ⬝ᵥ v) := by
  induction j generalizing v with
  | zero => simp [lift]
  | succ j ih =>
    rw [pow_succ',lift_mul, ← vecMul_vecMul, pow_succ, mul_assoc]
    exact (ih (h.move u)).trans (mul_le_mul_of_nonneg_left h.step (by positivity))

def shield (E : Square A) (q : ℚ) (n : ℕ) : Square A :=
  ∑ j ∈ Finset.range (n+1), (q^j / (j.factorial : ℚ)^2) • (casimir E)^j

def shieldVal (x : ℝ) (q : ℚ) (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), ((q : ℝ)*x)^j / (j.factorial : ℝ)^2

theorem Eigen.shield_eq (h : Eigen E v x) (q : ℚ) (n : ℕ) :
    v ᵥ* lift (shield E q n) = shieldVal x q n • v := by
  have t (j : ℕ) : v ᵥ* lift (casimir E ^ j) = x^j • v := by
    induction j with
    | zero => simp [lift]
    | succ _ ih => rw [pow_succ,lift_mul,← vecMul_vecMul,ih,smul_vecMul,h,smul_smul,pow_succ]
  have ls (f : ℕ → Square A) (s : Finset ℕ) :
      lift (∑ i ∈ s, f i) = ∑ i ∈ s, lift (f i) := by ext; simp [lift,Matrix.sum_apply]
  rw [shield,ls, vecMul_sum, shieldVal, Finset.sum_smul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [lift_smul,vecMul_smul,t,smul_smul]
  congr 1; push_cast; ring

variable {q : ℚ}

theorem term_le (hx : 0 ≤ x) (hq : 0 < (q:ℝ)) {j n : ℕ} (hj : j ≤ n) :
    ((q : ℝ)*x)^j / (j.factorial : ℝ)^2 ≤ shieldVal x q n :=
  Finset.single_le_sum
    (f := fun i => ((q : ℝ)*x)^i / (i.factorial : ℝ)^2)
    (by intros; positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem one_le (hx : 0 ≤ x) (hq : 0 < (q:ℝ)) (n) : 1 ≤ shieldVal x q n := by
  simpa using term_le hx hq (Nat.zero_le n)

theorem log_le (hx : 0 ≤ x) (hq : 0 < (q:ℝ)) (n) :
    log (shieldVal x q n) ≤ 2 * √(q*x) := by
  let t := √(q*x)
  change _ ≤ 2*t
  rw [← exp_le_exp, exp_log (zero_lt_one.trans_le (one_le hx hq n)),
    two_mul, exp_add]
  let f (i : ℕ) := t^i / (i.factorial : ℝ)
  have t0 : 0 ≤ t := sqrt_nonneg _
  have f0 (i) : 0 ≤ f i := by unfold f; positivity
  have h : ∑ i ∈ Finset.range (n+1), f i ≤ exp t := sum_le_exp_of_nonneg t0 _
  apply le_trans _ (mul_le_mul_of_nonneg_right h (exp_pos _).le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [← show t*t = q*x from mul_self_sqrt (by positivity), mul_pow, sq, ← div_mul_div_comm]
  exact mul_le_mul_of_nonneg_left ((Finset.single_le_sum (fun j _ => f0 j) hi).trans h) (f0 _)

structure Spin (E : Square A) where
  U : Matrix A A ℝ
  y : A → ℝ
  iso : U * Uᵀ = 1
  eigen (i) : Eigen E (U i) (y i)
  cost : ∑ i, y i = ((casimir E).trace : ℝ)

theorem spin (E : Square A) : Nonempty (Spin E) := by
  have h := herm E
  let V : Matrix A A ℝ := h.eigenvectorUnitary
  refine ⟨⟨Vᵀ, h.eigenvalues, ?_, ?_, ?_⟩⟩
  · simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,transpose_transpose] using h.eigenvectorUnitary.property.1
  · intro i
    have e : (lift (casimir E))ᵀ = lift (casimir E) := by simpa using h.eq
    rw [Eigen,← mulVec_transpose, e]
    exact h.mulVec_eigenvectorBasis i
  · have t := h.trace_eq_sum_eigenvalues
    simpa [lift,trace,diag] using t.symm

namespace Spin

variable (s : Spin E)

theorem norm (i) : s.U i ⬝ᵥ s.U i = 1 := by
  change (s.U * s.Uᵀ) i i = _
  simp [s.iso]

theorem nonneg (i) : 0 ≤ s.y i := by
  have e := (s.eigen i).step
  rw [s.norm,mul_one] at e
  exact le_trans (Finset.sum_nonneg (fun j _ => mul_self_nonneg _)) e

theorem det (n) : ((shield E q n).det : ℝ) = ∏ i, shieldVal (s.y i) q n := by
  have e : s.U * lift (shield E q n) =
      diagonal (fun i => shieldVal (s.y i) q n) * s.U := by
    ext i j
    rw [diagonal_mul]
    exact congrFun ((s.eigen i).shield_eq q n) j
  have u := congrArg Matrix.det s.iso
  rw [det_mul,det_one] at u
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one u)
  rw [← lift_det, ← Matrix.det_mul, e, Matrix.det_mul, det_diagonal, mul_comm]

theorem parseval (M : Square A) :
    fro M ^ 2 = ∑ i, (s.U i ᵥ* lift M) ⬝ᵥ (s.U i ᵥ* lift M) := by
  have h : fro M ^ 2 = trace (lift M * (lift M)ᵀ) := by
    simp [fro,l2_sq,Fintype.sum_prod_type,trace,diag,lift,Matrix.mul_apply,sq_abs,← sq]
  change _ = trace ((s.U * lift M) * (s.U * lift M)ᵀ)
  rw [h,transpose_mul, ← mul_assoc,trace_mul_comm _ s.Uᵀ,
    ← mul_assoc,← mul_assoc,mul_eq_one_comm.mp s.iso,one_mul]

theorem cheap (h : Raising E) (hq : 0 < (q:ℝ)) {n D} (inv : shield E q n * D = 1)
    {j} (hj : j ≤ n) (i) :
    let w := s.U i ᵥ* lift (D * rung E j)
    w ⬝ᵥ w ≤ 1 / (q:ℝ)^j := by
  let v := s.U i
  let x := s.y i
  have hv : Eigen E v x := s.eigen i
  let a := shieldVal x q n
  let w := v ᵥ* lift (D*rung E j)
  change w ⬝ᵥ w ≤ _
  have e : a • w = v ᵥ* lift (rung E j) := by
    unfold w a
    rw [← smul_vecMul, ← hv.shield_eq,vecMul_vecMul,← lift_mul,← mul_assoc,inv,one_mul]
  have hx : 0 ≤ x := s.nonneg i
  have b : (v ᵥ* lift (E^j)) ⬝ᵥ (v ᵥ* lift (E^j)) ≤ x^j := by
    simpa only [show v ⬝ᵥ v = 1 from s.norm i,mul_one] using hv.grow h hx j
  rw [le_div_iff₀ (by positivity)]
  have aa : 1 ≤ a := one_le hx hq n
  apply le_of_mul_le_mul_left _ (show 0 < a^2 from pow_pos (by linarith) _)
  calc
    _ = ((a • w) ⬝ᵥ (a • w)) * (q:ℝ)^j := by
      rw [smul_dotProduct, dotProduct_smul]; simp only [smul_eq_mul]; ring
    _ ≤ ((q:ℝ)*x)^j / (j.factorial : ℝ)^2 := by
      rw [e,rung,lift_smul,vecMul_smul,smul_dotProduct,dotProduct_smul]
      push_cast
      simp only [smul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity))
          (by positivity)).trans_eq (by ring)
    _ ≤ a^2 * 1 := (term_le hx hq hj).trans (show a ≤ _ by nlinarith)

theorem cost_bound {n} (h : Smooth E n) (hq : 0 < (q:ℝ)) :
    ∑ i, log (shieldVal (s.y i) q n) ≤ 2 * Fintype.card A * √((q:ℝ)*n) := by
  apply (Finset.sum_le_sum (fun i _ => log_le (s.nonneg i) hq n)).trans
  rw [← Finset.mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have z : (∑ i, s.y i) ≤ n * (Fintype.card A : ℝ) := by
    rw [s.cost]
    exact_mod_cast h.trace_casimir_le
  rw [← sq_le_sq₀ (by positivity) (by positivity)]
  have b := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ))
    (fun i => √((q:ℝ)*s.y i))
  simp only [one_mul, one_pow,Finset.sum_const, nsmul_eq_mul,mul_one] at b
  apply b.trans
  simp_rw [sq_sqrt (mul_nonneg hq.le (s.nonneg _))]
  rw [← Finset.mul_sum,Finset.card_univ,mul_pow,sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z hq.le) (by positivity)).trans_eq
    (by ring)

end Spin

/-- Cheap rational damping and its determinant cost. -/
theorem exists_discount {n} (h : Smooth E n) (t : ℝ) :
    ∃ D U : Square A, U*D = 1 ∧
      log ‖det (U.map cplx)‖ ≤ Fintype.card A * (4 * √n * exp (-t)) ∧
      ∀ j ≤ n, fro (D*rung E j)^2 ≤ Fintype.card A * exp (2*t*j) := by
  obtain ⟨s⟩ := spin E
  obtain ⟨r,lo,hi⟩ := exists_rat_btwn
    (show exp (-t) < 2 * exp (-t) by linarith [exp_pos (-t)])
  let q := r^2
  have r0 := (exp_pos _).trans lo
  have eq : (q:ℝ) = (r:ℝ)^2 := Rat.cast_pow ..
  have hq : 0 < (q:ℝ) := eq.symm ▸ pow_pos r0 _
  have hp i : 0 < shieldVal (s.y i) q n :=
    zero_lt_one.trans_le (one_le (s.nonneg _) hq _)
  let U := shield E q n
  have hu : 0 < (U.det : ℝ) :=
    (s.det n).symm ▸ Finset.prod_pos (fun i _ => hp i)
  have v : IsUnit U.det := isUnit_iff_ne_zero.mpr (by exact_mod_cast hu.ne')
  have inv := mul_nonsing_inv U v
  refine ⟨_,_,inv,?_,?_⟩
  · have : ‖det (U.map cplx)‖ = (U.det : ℝ) := by
      rw [show det (U.map cplx) = cplx U.det from (cplx.map_det U).symm]
      simp
      exact_mod_cast hu.le
    rw [this, s.det, log_prod (fun i _ => (hp i).ne')]
    apply (s.cost_bound h hq).trans
    rw [sqrt_mul hq.le,eq,sqrt_sq r0.le]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hi.le (by positivity)) (by positivity)).trans_eq (by ring)
  · intro j hj
    rw [s.parseval]
    apply (Finset.sum_le_sum (fun i _ => s.cheap h.raising hq inv hj i)).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [one_div, inv_le_comm₀ (by positivity) (exp_pos _), ← exp_neg,
       show -(2*t*j) = j * (-t + -t) by ring, exp_nat_mul, exp_add,← sq,eq]
    gcongr

end Damper
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
