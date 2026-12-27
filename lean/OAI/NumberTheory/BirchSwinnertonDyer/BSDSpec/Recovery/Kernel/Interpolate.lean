module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel.Grid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Sinc² interpolation by diagonal dominance. -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel


open Matrix

private def l1 {ι : Type} [Fintype ι] (v : ι → ℂ) := ∑ i, ‖v i‖

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def Near (A : Matrix ι ι ℂ) : Prop :=
  ∀ j, ∑ i, ‖(1 - A) i j‖ ≤ 1 / 2

variable {A : Matrix ι ι ℂ}

omit [DecidableEq ι] in
private theorem entry_l1 (v : ι → ℂ) (i : ι) : ‖v i‖ ≤ l1 v :=
  Finset.single_le_sum (f := fun j => ‖v j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

private theorem Near.lower (h : Near A) (v : ι → ℂ) : l1 v ≤ 2 * l1 (A *ᵥ v) := by
  have est : l1 ((1 - A) *ᵥ v) ≤ (1/2) * l1 v := by
    unfold l1 mulVec dotProduct
    refine (Finset.sum_le_sum (fun i _ => norm_sum_le _ _)).trans ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp_rw [norm_mul]
    rw [← Finset.sum_mul]
    gcongr
    exact h j
  have tri : l1 v ≤ l1 ((1 - A) *ᵥ v) + l1 (A *ᵥ v) := by
    unfold l1
    rw [← Finset.sum_add_distrib, sub_mulVec, one_mulVec]
    exact Finset.sum_le_sum fun i _ => by simpa using norm_add_le (v i - (A *ᵥ v) i) ((A *ᵥ v) i)
  linarith

private theorem Near.unit (h : Near A) : IsUnit A.det := by
  rw [← A.isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro v w e
  funext i
  have hv := (entry_l1 (v-w) i).trans (h.lower _)
  rw [mulVec_sub, e, sub_self] at hv
  simpa [l1, sub_eq_zero] using hv

private theorem Near.col (h : Near A) (j : ι) : l1 (A⁻¹.col j) ≤ 2 := by
  refine (h.lower _).trans ?_
  rw [← mulVec_single_one, mulVec_mulVec, A.mul_nonsing_inv h.unit, one_mulVec]
  simp [l1, Pi.single_apply, apply_ite (‖·‖)]

private theorem Near.det (h : Near A) :
    (2 ^ ((Fintype.card ι + 1) * Fintype.card ι))⁻¹ ≤ ‖A.det‖ := by
  let d := Fintype.card ι
  rw [inv_le_comm₀ (by positivity) (norm_pos_iff.mpr h.unit.ne_zero), ← norm_inv,
    ← Ring.inverse_eq_inv, ← det_nonsing_inv, det_apply]
  calc
    _ ≤ ∑ _ : Equiv.Perm ι, (2:ℝ)^d := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
      have sn (u : ℤˣ) (z : ℂ) : ‖u • z‖ = ‖z‖ := by
        rcases Int.units_eq_one_or u with rfl|rfl <;> simp
      rw [sn, norm_prod]
      simpa [d] using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => norm_nonneg _)
        (fun j _ => (entry_l1 _ (σ j)).trans (h.col j))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
      rw [add_mul, one_mul, pow_add, pow_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (Nat.factorial_le_pow d).trans
        (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := d)).le d)

end

def bump (b n T k : ℕ) (x : ℝ) : ℂ :=
  (Real.sinc (b / 16 * (x - node b n T k)) : ℂ)^2

def gram (b n T : ℕ) : Matrix (Fin (nodes b T)) (Fin (nodes b T)) ℂ :=
  of fun i j => bump b n T j (node b n T i)

/-- A telescoping majorant to sum the two tails of a column together. -/
private def stairs (j i : ℕ) : ℝ :=
  if i ≤ j then 1 / (j - (i : ℝ) + 1) else 2 - 1 / (i - (j : ℝ))

private theorem step_bound {t d : ℝ} (hd : 1 ≤ d) (h : 32 * d ≤ |t|) :
    ‖(Real.sinc t : ℂ)^2‖ ≤ (1/d - 1/(d+1)) / 4 := by
  have hd0 : 0 < d := by linarith
  have ht := lt_of_lt_of_le (by positivity) h
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, Real.sinc_of_ne_zero (abs_pos.mp ht),
    abs_div]
  calc
    _ ≤ (1 / (32*d))^2 := by gcongr; exact Real.abs_sin_le_one _
    _ ≤ _ := by field_simp; linarith

private theorem gram_entry (b n T : ℕ) (i j : Fin (nodes b T)) :
    ‖(1 - gram b n T) i j‖ ≤ (stairs j (i.val+1) - stairs j i) / 4 := by
  rw [Matrix.sub_apply, Matrix.one_apply, gram, of_apply, bump]
  split_ifs with e
  · subst j
    norm_num [stairs]
  rw [zero_sub, norm_neg]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne e) with lt|lt
  · rw [stairs, _root_.ite_eq_left (by omega), stairs, _root_.ite_eq_left lt.le, Nat.cast_add, Nat.cast_one,
      show (j.val : ℝ) - (i.val + 1) + 1 = j.val - (i.val : ℝ) by ring]
    refine step_bound (by rw [le_sub_iff_add_le]; norm_cast; omega) ?_
    exact neg_le_abs _ |>.trans' (by linarith [node_gap lt.le j.isLt n])
  · rw [stairs, _root_.ite_eq_right (by omega), stairs, _root_.ite_eq_right (by omega), Nat.cast_add, Nat.cast_one,
      sub_sub_sub_cancel_left, add_sub_right_comm]
    refine step_bound (by rw [le_sub_iff_add_le]; norm_cast; omega) ?_
    exact le_abs_self _ |>.trans' (by linarith [node_gap lt.le i.isLt n])

private theorem gram_near (b n T : ℕ) : Near (gram b n T) := by
  intro j
  refine (Finset.sum_le_sum (fun i _ => gram_entry b n T i j)).trans ?_
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => stairs j (i+1) - stairs j i),
    Finset.sum_range_sub, stairs, _root_.ite_eq_right (by omega), stairs, _root_.ite_eq_left (Nat.zero_le _), Nat.cast_zero]
  have : 0 ≤ (nodes b T : ℝ) - j.val := sub_nonneg.mpr (by exact_mod_cast j.isLt.le)
  linarith [one_div_nonneg.mpr this, show (0:ℝ) ≤ 1 / (j.val - 0 + 1) by rw [sub_zero]; positivity]

theorem gram_det (b n T : ℕ) :
    (2 ^ ((nodes b T + 1) * nodes b T))⁻¹ ≤ ‖(gram b n T).det‖ := by
  simpa only [Fintype.card_fin] using (gram_near b n T).det

def weight (b n T k : ℕ) : ℂ :=
  if hi : k < nodes b T then
    if hj : center b n T < nodes b T then (gram b n T)⁻¹ ⟨k, hi⟩ ⟨center b n T, hj⟩
    else 0
  else 0

def J (b n T : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (nodes b T), weight b n T k * bump b n T k x

theorem mass (b n T : ℕ) :
    ∑ k ∈ Finset.range (nodes b T), ‖weight b n T k‖ ≤ 2 := by
  rw [← Fin.sum_univ_eq_sum_range]
  by_cases hj : center b n T < nodes b T
  · simp only [weight, _root_.dite_eq_left (Fin.isLt _), _root_.dite_eq_left hj]
    exact (gram_near b n T).col ⟨_, hj⟩
  · simp [weight, hj]

private theorem J_node (b n T i : ℕ) (hi : i < nodes b T) :
    J b n T (node b n T i) = if i = center b n T then 1 else 0 := by
  rw [J, ← Fin.sum_univ_eq_sum_range]
  by_cases hj : center b n T < nodes b T
  · simp only [weight, _root_.dite_eq_left (Fin.isLt _), _root_.dite_eq_left hj]
    calc
      _ = (gram b n T * (gram b n T)⁻¹) ⟨_, hi⟩ ⟨_, hj⟩ := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = _ := by rw [mul_nonsing_inv _ (gram_near b n T).unit]; simp [Matrix.one_apply]
  · have : i ≠ center b n T := by omega
    simp [weight, hj, this]

variable {b n T m i j : ℕ}

theorem J_pos (hn : 0 < n) (hm : 0 < m) (hmT : m ≤ T)
    (hi : i < slots b T) (hj : j < slots b T) :
    J b n T (Real.log m - (Real.log n + shift b i - shift b j)) =
      if m = n ∧ i = j then 1 else 0 := by
  obtain ⟨k, hk, e, p⟩ := node_pos hn hm hmT hi hj
  rw [← e, J_node _ _ _ _ hk]
  simp_rw [p]

theorem J_neg (hm : 1 < m) (hmT : m ≤ T)
    (hi : i < slots b T) (hj : j < slots b T) :
    J b n T (-Real.log m - (Real.log n + shift b i - shift b j)) = 0 := by
  obtain ⟨k, hk, e, p⟩ := node_neg hm hmT hi hj n
  rw [← e, J_node _ _ _ _ hk, _root_.ite_eq_right p]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel
