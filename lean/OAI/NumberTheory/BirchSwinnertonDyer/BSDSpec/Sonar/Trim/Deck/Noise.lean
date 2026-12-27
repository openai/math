module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Defs
public import Mathlib.Algebra.Order.BigOperators.Expect
import OAI.NumberTheory.BirchSwinnertonDyer.Matrix.API
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Norm estimates and observation noise
-/

@[expose] public noncomputable section

/-!
## Hilbert–Schmidt and Schatten-4
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Sonar.Trim.Deck

open _root_.Matrix Matrix Finset

variable {n : ℕ}

lemma hs_sq (A : Sq n) : hs A ^ 2 = (∑ i, ∑ j, ‖A i j‖ ^ 2) / n :=
  Real.sq_sqrt (by positivity)

lemma hs_nonneg (A : Sq n) : 0 ≤ hs A := Real.sqrt_nonneg _

lemma hs_zero : hs (0 : Sq n) = 0 := by simp [hs]

lemma continuous_hs : Continuous (hs : Sq n → ℝ) := by
  unfold hs
  fun_prop

lemma hs_neg (A : Sq n) : hs (-A) = hs A := by simp [hs]

lemma hs_smul (c : ℂ) (A : Sq n) : hs (c • A) = ‖c‖ * hs A := by
  apply (sq_eq_sq₀ (hs_nonneg _) (mul_nonneg (norm_nonneg _) (hs_nonneg _))).mp
  rw [mul_pow, hs_sq, hs_sq, ← mul_div_assoc]
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_sum]

/-- Normalized real trace. -/
def tr (A : Sq n) : ℝ := A.trace.re / n

lemma hs_trace (A : Sq n) : hs A ^ 2 = tr (A * Aᴴ) := by
  simp [hs_sq, tr, trace, mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]

lemma tr_comm (A B : Sq n) : tr (A * B) = tr (B * A) := by
  unfold tr
  rw [trace_mul_comm]

lemma tr_add (A B : Sq n) : tr (A+B) = tr A + tr B := by simp [tr, add_div]

lemma tr_symm (A B : Sq n) : tr (A * Bᴴ) = tr (B * Aᴴ) := by
  have ht (X : Sq n) : tr X = tr Xᴴ := by simp [tr]
  simpa using ht (A * Bᴴ)

lemma tr_real (x : ℝ) (A : Sq n) : tr ((x : ℂ) • A) = x * tr A := by
  simp [tr, mul_div_assoc]

lemma hs_expand (A B : Sq n) :
    hs (A+B)^2 = hs A^2 + 2 * tr (A * Bᴴ) + hs B^2 := by
  rw [hs_trace, hs_trace, hs_trace, conjTranspose_add, add_mul, mul_add, mul_add, tr_add,
    tr_add, tr_add, tr_symm B A]
  ring

lemma tr_cauchy (A B : Sq n) : |tr (A * Bᴴ)| ≤ hs A * hs B := by
  have d : discrim (hs A^2) (2 * tr (A * Bᴴ)) (hs B^2) ≤ 0 := by
    apply discrim_le_zero
    intro x
    have e := hs_expand ((x : ℂ) • A) B
    rw [hs_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, smul_mul_assoc, tr_real] at e
    nlinarith only [e, sq_nonneg (hs ((x : ℂ) • A + B))]
  refine abs_le.mpr (abs_le_of_sq_le_sq' ?_ (mul_nonneg (hs_nonneg _) (hs_nonneg _)))
  unfold discrim at d
  linarith

lemma hs_add (A B : Sq n) : hs (A+B) ≤ hs A + hs B := by
  have h := (le_abs_self _).trans (tr_cauchy A B)
  refine le_of_sq_le_sq ?_ (add_nonneg (hs_nonneg _) (hs_nonneg _))
  rw [hs_expand]
  linarith

lemma hs_sub (A B : Sq n) : hs (A-B) ≤ hs A + hs B := by
  simpa [sub_eq_add_neg, hs_neg] using hs_add A (-B)

lemma hs_star (A : Sq n) : hs Aᴴ = hs A := by
  apply (sq_eq_sq₀ (hs_nonneg _) (hs_nonneg _)).mp
  rw [hs_trace, hs_trace, conjTranspose_conjTranspose, tr_comm]

lemma star_val_mul (U : Uni n) : (U : Sq n)ᴴ * (U : Sq n) = 1 := U.property.1

lemma val_mul_star (U : Uni n) : (U : Sq n) * (U : Sq n)ᴴ = 1 := U.property.2

lemma hs_unit (A : Sq n) (U : Uni n) : hs (A * (U : Sq n)) = hs A := by
  apply (sq_eq_sq₀ (hs_nonneg _) (hs_nonneg _)).mp
  rw [hs_trace, hs_trace, conjTranspose_mul, mul_assoc, ← mul_assoc _ _ Aᴴ, val_mul_star,
    one_mul]

lemma hs_unit' (U : Uni n) (A : Sq n) : hs ((U : Sq n)*A) = hs A := by
  rw [← hs_star, conjTranspose_mul]
  exact (hs_unit _ U⁻¹).trans (hs_star _)

lemma hs_one : hs (1 : Sq n) ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  simp [hs_trace, tr]
  exact div_self_le_one _

lemma fourth_nonneg (A : Sq n) : 0 ≤ fourth A := Real.sqrt_nonneg _

lemma fourth_sq (A : Sq n) : fourth A^2 = hs (A * Aᴴ) :=
  Real.sq_sqrt (hs_nonneg _)

lemma fourth_pow (A : Sq n) :
    fourth A ^ 4 = (∑ i, ∑ j, ‖(A * Aᴴ) i j‖ ^ 2) / n := by
  rw [show (4:ℕ)=2*2 from rfl, pow_mul, fourth_sq, hs_sq]

lemma continuous_fourth : Continuous (fourth : Sq n → ℝ) :=
  (continuous_hs.comp (continuous_id.mul continuous_id.matrix_conjTranspose)).sqrt

lemma fourth_zero : fourth (0 : Sq n) = 0 := by simp [fourth, hs_zero]

lemma fourth_neg (A : Sq n) : fourth (-A) = fourth A := by simp [fourth]

lemma fourth_smul (c : ℂ) (A : Sq n) : fourth (c • A) = ‖c‖ * fourth A := by
  apply (sq_eq_sq₀ (fourth_nonneg _) (mul_nonneg (norm_nonneg _) (fourth_nonneg _))).mp
  rw [mul_pow, fourth_sq, fourth_sq]
  simp [hs_smul, sq, mul_assoc]

lemma fourth_star (A : Sq n) : fourth Aᴴ = fourth A := by
  unfold fourth
  rw [conjTranspose_conjTranspose]
  congr 1
  apply (sq_eq_sq₀ (hs_nonneg _) (hs_nonneg _)).mp
  rw [hs_trace, hs_trace, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, mul_assoc, tr_comm]
  simp only [mul_assoc]

lemma fourth_eq (A : Sq n) : fourth A^2 = hs (Aᴴ*A) := by
  rw [← fourth_star, fourth_sq, conjTranspose_conjTranspose]

lemma hs_le_fourth (A : Sq n) : hs A ≤ fourth A := by
  refine le_of_sq_le_sq ?_ (fourth_nonneg _)
  rw [hs_trace, fourth_sq]
  calc
    _ ≤ hs (A * Aᴴ) * hs (1 : Sq n) := by
      simpa using (le_abs_self _).trans (tr_cauchy (A * Aᴴ) 1)
    _ ≤ _ := mul_le_of_le_one_right (hs_nonneg _) hs_one

lemma hs_mul (A B : Sq n) : hs (A * Bᴴ) ≤ fourth A * fourth B := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (fourth_nonneg _) (fourth_nonneg _))
  rw [mul_pow, fourth_eq, fourth_eq, hs_trace]
  have h := (le_abs_self _).trans (tr_cauchy (Aᴴ*A) (Bᴴ*B))
  rw [conjTranspose_mul, conjTranspose_conjTranspose, ← mul_assoc, tr_comm]
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc] using h

lemma fourth_add (A B : Sq n) : fourth (A+B) ≤ fourth A + fourth B := by
  refine le_of_sq_le_sq ?_ (add_nonneg (fourth_nonneg _) (fourth_nonneg _))
  rw [fourth_sq, conjTranspose_add, add_mul, mul_add, mul_add, add_sq, fourth_sq, fourth_sq]
  refine (hs_add _ _).trans ((add_le_add (hs_add _ _) (hs_add _ _)).trans ?_)
  linarith [hs_mul A B, hs_mul B A]

lemma fourth_sub (A B : Sq n) : fourth (A-B) ≤ fourth A + fourth B := by
  simpa [sub_eq_add_neg, fourth_neg] using fourth_add A (-B)

lemma sum_le {f : Sq n → ℝ} (fz : f 0 = 0) (h : ∀ A B, f (A+B) ≤ f A + f B)
    {ι : Type*} (s : Finset ι) (F : ι → Sq n) :
    f (∑ i ∈ s, F i) ≤ ∑ i ∈ s, f (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fz]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h _ _).trans (add_le_add le_rfl ih)

lemma hs_sum {ι : Type*} (s : Finset ι) (F : ι → Sq n) :
    hs (∑ i ∈ s, F i) ≤ ∑ i ∈ s, hs (F i) :=
  sum_le hs_zero hs_add s F

lemma fourth_sum {ι : Type*} (s : Finset ι) (F : ι → Sq n) :
    fourth (∑ i ∈ s, F i) ≤ ∑ i ∈ s, fourth (F i) :=
  sum_le fourth_zero fourth_add s F

/-! ### Coordinate algebra -/

def diagR (s : Fin n → ℝ) : Sq n :=
  diagonal (fun i => (s i : ℂ))

lemma diagR_star (s : Fin n → ℝ) : (diagR s)ᴴ = diagR s := by
  unfold diagR
  rw [diagonal_conjTranspose]
  congr 1
  ext i
  simp

lemma diagR_mul (s t : Fin n → ℝ) : diagR s * diagR t = diagR (s * t) := by
  simp [diagR]

open scoped BigOperators

lemma expec (s : Fin n → ℝ) : (𝔼 i, s i) = (∑ i, s i) / n := by
  simp [expect_eq_sum_div_card]

lemma tr_diag (s : Fin n → ℝ) : tr (diagR s) = 𝔼 i, s i := by
  simp [tr, diagR, expec]

section Coord

variable (U V W : Uni n) (s t : Fin n → ℝ)

lemma frame : withDiag U V s = (U : Sq n) * diagR s * (V : Sq n)ᴴ := rfl

lemma frame_sub : withDiag U V s - withDiag U V t = withDiag U V (s-t) := by
  simp [withDiag, ← sub_mul, ← mul_sub, diagonal_sub]

lemma frame_star : (withDiag U V s)ᴴ = withDiag V U s := by
  rw [frame, frame, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagR_star,
    mul_assoc]

lemma frame_mul : withDiag U V s * withDiag V W t = withDiag U W (s * t) := by
  simp only [frame, mul_assoc]
  rw [← mul_assoc (V : Sq n)ᴴ, star_val_mul, one_mul, ← mul_assoc (diagR s), diagR_mul]

lemma frame_push : withDiag U V s * (V : Sq n) = (U : Sq n) * diagR s := by
  rw [frame, mul_assoc, star_val_mul, mul_one]

lemma unframe : (U : Sq n)ᴴ * (withDiag U V s * (V : Sq n)) = diagR s := by
  rw [frame_push, ← mul_assoc, star_val_mul, one_mul]

lemma hs_frame : hs (withDiag U V s)^2 = 𝔼 i, s i ^ 2 := by
  rw [hs_trace, frame_star, frame_mul, frame, tr_comm, ← mul_assoc, star_val_mul, one_mul, tr_diag]
  simp [sq]

lemma fourth_frame : fourth (withDiag U V s)^4 = 𝔼 i, s i ^ 4 := by
  rw [show (4:ℕ)=2*2 from rfl, pow_mul, fourth_sq, frame_star, frame_mul, hs_frame]
  simp only [Pi.mul_apply, pow_mul, sq]

lemma rank_frame : (withDiag U V s).rank = #{i | s i ≠ 0} := by
  classical
  have e : (withDiag U V s).rank = (diagR s).rank := by
    apply le_antisymm
    · rw [frame]
      exact (rank_mul_le_left ..).trans (rank_mul_le_right ..)
    · rw [← unframe U V s]
      exact (rank_mul_le_right ..).trans (rank_mul_le_left ..)
  simp [e, diagR, rank_diagonal, Fintype.card_subtype]

end Coord

/-- Cauchy–Schwarz against an indicator. -/
lemma cs_on_sq (p : Fin n → Prop) [DecidablePred p] (f : Fin n → ℝ) :
    (𝔼 i, if p i then f i else 0)^2 ≤
      (#{i | p i} : ℝ) / n * 𝔼 i, f i ^ 2 := by
  have e : (𝔼 i, (if p i then 1 else 0 : ℝ) ^ 2) = (#{i | p i} : ℝ) / n := by
    simp [expec]
  rw [← e]
  simpa [ite_mul] using expect_mul_sq_le_sq_mul_sq univ (fun i => if p i then 1 else 0) f

lemma cs_on (p : Fin n → Prop) [DecidablePred p] (f : Fin n → ℝ)
    {a b : ℝ} (ha : (#{i | p i} : ℝ) / n ≤ a) (hb : 0 ≤ b)
    (hf : (𝔼 i, f i ^ 2) ≤ b ^ 2) :
    (𝔼 i, if p i then f i else 0) ≤ Real.sqrt a * b := by
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt ha0]
  exact (cs_on_sq ..).trans (mul_le_mul ha hf (expect_nonneg fun _ _ => sq_nonneg _) ha0)

end BSDSpec.Sonar.Trim.Deck


namespace BSDSpec.Sonar.Trim.Deck

open _root_.Matrix Matrix Finset
open scoped BigOperators

variable {n : ℕ}

lemma svd (A : Sq n) : Nonempty (SVD A) := by
  obtain ⟨⟨U, s, V, hU, hs, hV, e⟩⟩ := exists_rowSVD A le_rfl
  let t : Fin n → ℝᵒᵈ := s
  let σ := Tuple.sort t
  have h (M : Sq n) (hm : Mᴴ * M = 1) : M.submatrix id σ ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_submatrix,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, hm, submatrix_one _ σ.injective]
  refine ⟨⟨⟨_, h U hU⟩, ⟨_, h Vᴴ (by simpa using hV)⟩, s ∘ σ, fun i => hs _, Tuple.monotone_sort t, ?_⟩⟩
  change U.submatrix id σ * diagonal ((fun i => (s i : ℂ)) ∘ σ) * (Vᴴ.submatrix id σ)ᴴ = A
  rw [← submatrix_diagonal _ _ σ.injective, conjTranspose_submatrix, conjTranspose_conjTranspose,
    submatrix_mul_equiv, submatrix_mul_equiv, e]
  rfl

def probe (U : Uni n) : Sq n →ₗ[ℂ] ℂ where
  toFun A := ((U : Sq n)ᴴ * A).trace / n
  map_add' _ _ := by simp [mul_add, add_div]
  map_smul' _ _ := by simp [mul_div_assoc]

lemma probe_apply (U : Uni n) (A : Sq n) :
    probe U A = ((U : Sq n)ᴴ * A).trace / n := rfl

lemma probe_re (U : Uni n) (A : Sq n) :
    (probe U A).re = tr ((U : Sq n)ᴴ * A) := by simp [probe_apply, tr]

lemma nuclear_le {A : Sq n} {r : ℝ} (h : ∀ U : Uni n, (probe U A).re ≤ r) :
    nuclear A ≤ r := by
  apply ciSup_le
  intro U
  exact le_trans (probe_re U A).ge (h U)

section

variable (U V : Uni n) (s : Fin n → ℝ)

lemma probe_frame (X : Uni n) :
    probe X (withDiag U V s) =
      (↑(V⁻¹ * X⁻¹ * U) * diagR s).trace / n := by
  rw [probe_apply, frame, ← mul_assoc, trace_mul_comm]
  congr 2
  simp only [← mul_assoc]
  rfl

lemma probe_attains :
    (probe (U * V⁻¹) (withDiag U V s)).re = 𝔼 i, s i := by
  rw [probe_frame, show V⁻¹ * (U * V⁻¹)⁻¹ * U = 1 by group]
  simp [diagR, expec]

lemma probe_frame_le (hs : ∀ i, 0 ≤ s i) (X : Uni n) :
    ‖probe X (withDiag U V s)‖ ≤ 𝔼 i, s i := by
  rw [probe_frame, norm_div, Complex.norm_natCast, expec]
  generalize V⁻¹ * X⁻¹ * U = W
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  simp [diagR, abs_of_nonneg (hs i)]
  exact mul_le_of_le_one_left (hs i) (entry_norm_bound_of_unitary W.property i i)

lemma nuclear_frame (hs : ∀ i, 0 ≤ s i) :
    nuclear (withDiag U V s) = 𝔼 i, s i := by
  have h X := (Complex.re_le_norm _).trans (probe_frame_le U V s hs X)
  apply le_antisymm (nuclear_le h)
  rw [← probe_attains U V, probe_re]
  let f (X : Uni n) := tr ((X : Sq n)ᴴ * withDiag U V s)
  have hb : BddAbove (Set.range f) := by
    simp only [probe_re] at h
    exact ⟨_, Set.forall_mem_range.mpr h⟩
  exact le_ciSup hb _

end

lemma probe_le (U : Uni n) (A : Sq n) : ‖probe U A‖ ≤ nuclear A := by
  obtain ⟨⟨_, _, _, hn, _, rfl⟩⟩ := svd A
  rw [nuclear_frame _ _ _ hn]
  exact probe_frame_le _ _ _ hn U

lemma probe_le_re (U : Uni n) (A : Sq n) : (probe U A).re ≤ nuclear A :=
  (Complex.re_le_norm _).trans (probe_le U A)

lemma nuclear_nonneg (A : Sq n) : 0 ≤ nuclear A :=
  (norm_nonneg _).trans (probe_le 1 A)

lemma nuclear_zero : nuclear (0 : Sq n) = 0 := by
  simp [nuclear]

lemma nuclear_add (A B : Sq n) : nuclear (A+B) ≤ nuclear A + nuclear B := by
  refine nuclear_le fun U => ?_
  rw [map_add, Complex.add_re]
  exact add_le_add (probe_le_re ..) (probe_le_re ..)

lemma nuclear_smul (c : ℂ) (A : Sq n) : nuclear (c • A) = ‖c‖ * nuclear A := by
  have h (B : Sq n) : ∃ U, ‖probe U B‖ = nuclear B := by
    obtain ⟨⟨U,V,_,hn,_,rfl⟩⟩ := svd B
    refine ⟨U*V⁻¹, le_antisymm (probe_le ..) ?_⟩
    rw [nuclear_frame _ _ _ hn, ← probe_attains U V]
    exact Complex.re_le_norm _
  apply le_antisymm
  · obtain ⟨U, e⟩ := h (c • A)
    rw [← e, map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (probe_le ..) (norm_nonneg _)
  · obtain ⟨U, e⟩ := h A
    rw [← e, ← norm_smul, ← map_smul]
    exact probe_le ..

lemma nuclear_neg (A : Sq n) : nuclear (-A) = nuclear A := by
  simpa using nuclear_smul (-1) A

lemma nuclear_sub (A B : Sq n) : nuclear (A-B) ≤ nuclear A + nuclear B := by
  simpa [sub_eq_add_neg, nuclear_neg] using nuclear_add A (-B)

lemma nuclear_sum {ι : Type*} (s : Finset ι) (F : ι → Sq n) :
    nuclear (∑ i ∈ s, F i) ≤ ∑ i ∈ s, nuclear (F i) :=
  sum_le nuclear_zero nuclear_add s F

lemma nuclear_le_hs (A : Sq n) : nuclear A ≤ hs A := by
  refine nuclear_le fun U => ?_
  rw [probe_re, tr_comm]
  refine ((le_abs_self _).trans (tr_cauchy ..)).trans ?_
  exact mul_le_of_le_one_right (hs_nonneg _) (by simpa using (hs_unit 1 U).le.trans hs_one)

lemma nuclear_abs (A B : Sq n) : |nuclear A - nuclear B| ≤ hs (A-B) := by
  refine le_trans ?_ (nuclear_le_hs _)
  have h := nuclear_add (A-B) B
  have h' := nuclear_sub A (A-B)
  rw [sub_add_cancel] at h
  rw [sub_sub_cancel] at h'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma continuous_nuclear : Continuous (nuclear : Sq n → ℝ) := by
  refine continuous_iff_continuousAt.mpr fun A => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  apply squeeze_zero (fun _ => norm_nonneg _) (fun B => nuclear_abs B A)
  simpa [hs_zero, Function.comp_def] using
    (continuous_hs.comp (continuous_id.sub (continuous_const (y := A)))).tendsto A

lemma nuclear_of_rank {A : Sq n} {r K : ℝ} (h : (A.rank : ℝ) ≤ r)
    (hK : 0 ≤ K) (he : ∀ i j, ‖A i j‖ ≤ K) : nuclear A ≤ Real.sqrt r * K := by
  have hr := (Nat.cast_nonneg _).trans h
  have e : hs A^2 ≤ n * K ^ 2 := by
    rw [hs_sq]
    calc
      _ ≤ (∑ _i : Fin n, ∑ _j : Fin n, K ^ 2) / n := by gcongr; apply he
      _ ≤ _ := by
        by_cases hz : n = 0
        · simp [hz]
        have : (n : ℝ) ≠ 0 := by exact_mod_cast hz
        simp
        rw [mul_div_cancel_left₀ _ this]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hr]
  obtain ⟨⟨U,V,s,hn,_,rfl⟩⟩ := svd A
  rw [rank_frame] at h
  rw [nuclear_frame _ _ _ hn]
  rw [hs_frame] at e
  have g := cs_on_sq (fun i => s i ≠ 0) s
  have e' (i) : (if s i ≠ 0 then s i else 0) = s i := by split <;> grind
  simp only [e'] at g
  refine g.trans <| (mul_le_mul_of_nonneg_left e (by positivity)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  by_cases hz : (n : ℝ) = 0
  · simpa [hz]
  rw [div_mul_cancel₀ _ hz]
  exact h

lemma nuclear_of_rank_one {A : Sq n} {K : ℝ} (h : A.rank ≤ 1)
    (hK : 0 ≤ K) (he : ∀ i j, ‖A i j‖ ≤ K) : nuclear A ≤ K := by
  simpa using nuclear_of_rank (r:=1) (by exact_mod_cast h) hK he

/-! ### Observation error -/

lemma probe_sum (U : Uni n) (A : Sq n) :
    probe U A = ∑ ij : Fin n × Fin n, ((U : Sq n)ᴴ ij.1 ij.2 / n) * A ij.2 ij.1 := by
  simp only [probe_apply, trace, diag_apply, mul_apply, sum_div, Fintype.sum_prod_type,
    div_mul_eq_mul_div]

variable {W : Set ℂ} {ρ : ℂ → ℂ} {r v b K L : ℝ} {obs : Report} {F : ℂ → Sq n}

lemma noise
    (h : Fits W ρ r v b obs) (hfin : (W ∩ Function.support ρ).Finite)
    (hK : 0 ≤ K) (hL : K ≤ L)
    (hr : ∀ z, (F z).rank ≤ 1)
    (hentry : ∀ i j, Query W (fun z => F z i j))
    (ht : ∀ U : Uni n, Test W K L (fun z => probe U (F z))) :
    Blurs (observe obs F - ∑' z, ρ z • F z) r (v*K+b*L) := by
  obtain ⟨S, d, _, hr', he⟩ := h.error
  refine ⟨∑ z ∈ S, d z • F z, le_trans ?_ hr', nuclear_le fun U => ?_⟩
  · norm_cast
    refine (rank_sum_le ..).trans ?_
    simpa using sum_le_card_nsmul S (fun z => (d z • F z).rank) 1
      (fun z _ => (rank_smul_le ..).trans (hr z))
  have en : probe U (observe obs F) = obs (fun z => probe U (F z)) := by
    simp only [probe_sum]
    exact (h.linear (Fin n × Fin n) (fun ij z => F z ij.2 ij.1) _
      (fun ij => hentry _ _)).symm
  have sout (z) (hz : z ∉ hfin.toFinset) : ρ z • F z = 0 := by
    by_cases hw : z ∈ W
    · have hz' : ρ z = 0 := by simpa [hw] using hz
      rw [hz', zero_smul]
    · have hz' : F z = 0 := by
        ext i j
        obtain ⟨_, _, hf⟩ := hentry i j
        exact hf.zero _ hw
      rw [hz', smul_zero]
  have ep : probe U (∑' z, ρ z • F z) = ∑' z, ρ z * probe U (F z) := by
    simp only [← smul_eq_mul, ← map_smul]
    rw [tsum_eq_sum sout, map_sum]
    refine (tsum_eq_sum fun z hz => ?_).symm
    rw [sout _ hz, map_zero]
  simp only [map_sub, en, ep, map_sum, map_smul, smul_eq_mul]
  exact (Complex.re_le_norm _).trans (he K L hK hL _ (ht U))

lemma fits_blurs (h : Fits W ρ r v b obs) (hfin : (W ∩ Function.support ρ).Finite)
    {K L : ℝ} (hK : 0 ≤ K) (hL : K ≤ L)
    {F : ℂ → Sq n} (hr : ∀ z, (F z).rank ≤ 1)
    (he : ∀ i j, Test W K L (fun z => F z i j)) :
    Blurs (observe obs F - ∑' z, ρ z • F z) r (2*(v*K+b*L)) := by
  rw [show 2*(v*K+b*L) = v*(2*K) + b*(2*L) by ring]
  refine noise h hfin (by positivity) (by gcongr) hr (fun i j => ⟨_,_,he i j⟩)
    fun U => ⟨fun z hz => ?_, fun z => ?_, fun z w hz hw => ?_⟩
  · have e : F z = 0 := by ext i j; exact (he i j).zero _ hz
    rw [e, map_zero]
  · exact (probe_le ..).trans ((nuclear_of_rank_one (hr z) hK (fun i j => (he i j).bound z)).trans
      (by linarith))
  · have ht : 0 ≤ L * ‖z - w‖ := mul_nonneg (hK.trans hL) (norm_nonneg _)
    have h2 : ((F z - F w).rank : ℝ) ≤ 2 := by
      exact_mod_cast (rank_sub_le ..).trans (Nat.add_le_add (hr z) (hr w))
    rw [← map_sub, mul_assoc]
    exact (probe_le ..).trans ((nuclear_of_rank h2 ht (fun i j => (he i j).lip z w hz hw)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) ht))

end BSDSpec.Sonar.Trim.Deck

end OAI.NumberTheory.BirchSwinnertonDyer
