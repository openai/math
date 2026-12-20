module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Charge
open Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Split the index set into high (`p i = true`) and low.
Normalize a shear (with tails only on high columns, on low rows).
`1 + C = U * diagonal r * R`, with `U` unitary and `R` well-conditioned
block-upper-triangular (high block first). The lengths `r` are large on
high columns and small on low columns, with product 1. -/
public structure ShearNF (p : I → Bool) (C : Matrix I I ℂ) (cap : ℝ) where
  U : Matrix I I ℂ
  R : Matrix I I ℂ
  T : Matrix I I ℂ
  r : I → ℝ
  pos (i) : 0 < r i
  high (i) (h : p i) : r i ∈ Set.Icc 1 cap
  low (i) (h : p i = false) : (r i)⁻¹ ∈ Set.Icc 1 cap
  one : ∏ i, r i = 1
  gram : Uᴴ * U = 1
  inv : R * T = 1
  tri (i j) (hi : p i = false) (hj : p j) : R i j = 0 ∧ T i j = 0
  cheap (i j) : ‖R i j‖ ≤ 2 * Fintype.card I ∧ ‖T i j‖ ≤ 2 * Fintype.card I
  eqn : 1 + C = U * diagonal (fun i => (r i : ℂ)) * R

namespace ShearNF

variable {A B : Matrix I I ℂ} {p : I → Bool}

section
omit [DecidableEq I]

private def Blocked (p : I → Bool) (A : Matrix I I ℂ) : Prop :=
  ∀ i j, p i ≠ p j → A i j = 0

omit [Fintype I] in
private lemma Blocked.conj (h : Blocked p A) : Blocked p Aᴴ := by
  intro i j hij
  rw [conjTranspose_apply, h j i (Ne.symm hij), star_zero]

private lemma Blocked.mul (a : Blocked p A) (b : Blocked p B) :
    Blocked p (A * B) := by
  intro i j hij
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases e : p i = p k
  · rw [b k j (e ▸ hij), mul_zero]
  · rw [a i k e, zero_mul]

private abbrev blk (p : I → Bool) (b : Bool) (A : Matrix I I ℂ) :=
  let f : {i // p i = b} → I := Subtype.val
  A.submatrix f f

private lemma blk_mul (a : Blocked p A) (b : Bool) :
    blk p b (A * B) = blk p b A * blk p b B := by
  ext i j : 2
  simp only [blk, mul_apply, submatrix_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun k => p k = b)]
  apply add_eq_left.mpr
  exact Finset.sum_eq_zero fun k _ => by rw [a i k (fun h => k.property (h.symm.trans i.property)), zero_mul]
end

private lemma block_diagonalize (a : A.IsHermitian) (bA : Blocked p A) :
    ∃ V, Blocked p V ∧ Vᴴ * V = 1 ∧ ∀ i j, i ≠ j → (Vᴴ * A * V) i j = 0 := by
  have h (b) : (blk p b A).IsHermitian := a.submatrix _
  let v b := (h b).eigenvectorUnitary.val
  let V := Matrix.of fun i j =>
    if h : p i = p j then v (p j) ⟨i, h⟩ ⟨j, rfl⟩ else 0
  have w : Blocked p V := fun i j hij => dite_eq_right hij
  have vb (b) : blk p b V = v b := by
    ext ⟨i, hi⟩ ⟨j, hj⟩ : 2
    cases hj
    simp only [blk, V, submatrix_apply, of_apply, dite_eq_left hi]
  have vb' (b) : blk p b Vᴴ = (v b)ᴴ := by rw [← vb]; rfl
  refine ⟨V, w, ?_, ?_⟩
  · ext i j : 2
    by_cases hij : p i = p j
    · have hl : blk p (p j) (Vᴴ * V) = 1 := by
        rw [blk_mul w.conj, vb', vb]
        exact Unitary.coe_star_mul_self (h _).eigenvectorUnitary
      simpa [blk, one_apply] using congr($(hl) ⟨i, hij⟩ ⟨j, rfl⟩)
    rw [(w.conj.mul w) i j hij, one_apply_ne (ne_of_apply_ne _ hij)]
  · intro i j hij
    by_cases e : p i = p j
    · let b := p j
      have hi := (h b).conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at hi
      change (v b)ᴴ * blk p b A * v b = _ at hi
      change blk p b (Vᴴ * A * V) ⟨i, e⟩ ⟨j, rfl⟩ = 0
      rw [blk_mul (w.conj.mul bA), blk_mul w.conj, vb', vb, hi,
          diagonal_apply_ne _ (by simpa)]
    exact ((w.conj.mul bA).mul w) i j e

omit [DecidableEq I] in
private lemma gram_diag (A : Matrix I I ℂ) (j) :
    (Aᴴ * A) j j = ((∑ i, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [mul_apply, conjTranspose_apply, Complex.star_def, Complex.conj_mul',
    Complex.ofReal_sum, Complex.ofReal_pow]

public lemma entry_le_one (h : Aᴴ * A = 1) (i j : I) : ‖A i j‖ ≤ 1 := by
  have h' := (gram_diag A j).symm
  rw [h, one_apply_eq, ← Complex.ofReal_one, Complex.ofReal_inj] at h'
  have : ‖A i j‖ ^ 2 ≤ 1 := by
    rw [← h']
    exact Finset.single_le_sum (f := fun k => ‖A k j‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  exact le_of_sq_le_sq (by rwa [one_pow]) zero_le_one

public lemma mul_bound {I J K : Type} [Fintype J]
    {A : Matrix I J ℂ} {B : Matrix J K ℂ} {a b : ℝ}
    (ha : ∀ i j, ‖A i j‖ ≤ a) (hb : ∀ j k, ‖B j k‖ ≤ b) (i k) :
    ‖(A * B) i k‖ ≤ Fintype.card J * (a * b) := by
  rw [mul_apply]
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun j _ => by
    rw [norm_mul]
    exact mul_le_mul (ha i j) (hb j k) (norm_nonneg _) ((norm_nonneg _).trans (ha i j))

private lemma polar (K : Matrix I I ℂ) (skew : Kᴴ = -K)
    (off : ∀ i j, p i = p j → K i j = 0) :
    ∃ U V : Matrix I I ℂ, ∃ s : I → ℝ, Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
      Blocked p V ∧ (∀ i, 1 ≤ s i) ∧
      U * diagonal (fun i => (s i : ℂ)) = (1 + K) * V := by
  have b : Blocked p (Kᴴ * K) := by
    intro i j hij
    rw [mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases e : p k = p i
    · rw [conjTranspose_apply, off k i e, star_zero, zero_mul]
    have bb : ∀ x y z : Bool, x ≠ y → z ≠ x → z = y := by decide
    rw [off k j (bb _ _ _ hij e), mul_zero]
  obtain ⟨V, w, v, t⟩ := block_diagonalize (isHermitian_conjTranspose_mul_self _) b
  let W := (1 + K) * V
  have weq : Wᴴ * W = 1 + Vᴴ * (Kᴴ * K) * V := by
    have : (1 + K)ᴴ * (1 + K) = 1 + Kᴴ * K := by
      rw [conjTranspose_add, conjTranspose_one, mul_add, mul_one, add_mul, one_mul, skew]
      abel
    unfold W
    rw [conjTranspose_mul, mul_assoc, ← Matrix.mul_assoc _ (1 + K), this,
      ← Matrix.mul_assoc, mul_add, mul_one, add_mul, v]
  let s (i) := Real.sqrt (1 + ∑ k, ‖(K * V) k i‖ ^ 2)
  have hs i : 1 ≤ s i := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
  have sn i : (s i : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le (hs i)).ne'
  let D := diagonal (fun i => (s i : ℂ)⁻¹)
  refine ⟨W * D, V, s, ?_, v, w, hs, ?_⟩
  · have hd : Dᴴ = D := by
      ext i j : 2
      by_cases h : i = j <;> simp [D, h, Ne.symm]
    rw [conjTranspose_mul, hd, ← Matrix.mul_assoc, Matrix.mul_assoc D Wᴴ W, weq]
    ext i j : 2
    rw [mul_diagonal, diagonal_mul, Matrix.add_apply]
    by_cases hij : i = j
    · subst j
      have hi : 1 + (Vᴴ * (Kᴴ * K) * V) i i = (s i : ℂ)^2 := by
        rw [← Matrix.mul_assoc Vᴴ, ← conjTranspose_mul, Matrix.mul_assoc, gram_diag]
        unfold s
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_add,
          Complex.ofReal_one]
      rw [one_apply_eq, hi, sq, ← mul_assoc, inv_mul_cancel₀ (sn i), one_mul,
        mul_inv_cancel₀ (sn i)]
    rw [t i j hij, one_apply_ne hij, add_zero, mul_zero, zero_mul]
  · ext i j : 2
    rw [mul_diagonal, mul_diagonal, mul_assoc, inv_mul_cancel₀ (sn j), mul_one]

private def Cut (p : I → Bool) (C : Matrix I I ℂ) : Prop :=
  ∀ i j, C i j ≠ 0 → p i = false ∧ p j = true

private lemma Cut.facts {C : Matrix I I ℂ} (m : Cut p C) :
    C * C = 0 ∧ (1 + C).det = 1 := by
  let D : Matrix I I ℂ := diagonal fun i => if p i then 1 else 0
  have a : C * D = C := by
    ext i j : 2
    rw [mul_diagonal]
    by_cases h : C i j = 0
    · rw [h, zero_mul]
    rw [ite_eq_left (m i j h).2, mul_one]
  have b : D * C = 0 := by
    ext i j : 2
    rw [diagonal_mul, Matrix.zero_apply]
    by_cases h : C i j = 0
    · rw [h, mul_zero]
    simp [(m i j h).1]
  constructor
  · nth_rw 1 [← a]
    rw [Matrix.mul_assoc, b, mul_zero]
  rw [← a, det_one_add_mul_comm, b, add_zero, det_one]

variable {U V C : Matrix I I ℂ} {s : I → ℝ}

private lemma tails (u : Uᴴ * U = 1) (v : Vᴴ * V = 1) (w : Blocked p V)
    (m : Cut p C) (hs : ∀ i, 1 ≤ s i)
    (eqn : U * diagonal (fun i => (s i : ℂ)) = (1 + (C - Cᴴ)) * V) :
    let r := fun i => if p i then s i else (s i)⁻¹
    ∃ B, Cut (fun i => !(p i)) B ∧ (∀ i j, ‖B i j‖ ≤ 1) ∧
      Uᴴ * ((1 + C) * V) = diagonal (fun i => (r i : ℂ)) * (1 + B) := by
  intro r
  let D := diagonal (fun i => (s i : ℂ))
  let L := Uᴴ * ((1 + C) * V)
  have low (i j) (hj : p j = false) : (C * V) i j = 0 := by
    rw [mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases e : C i k = 0
    · rw [e, zero_mul]
    rw [w k j (by simp [(m i k e).2, hj]), mul_zero]
  have lo : D * L = 1 + (C * V)ᴴ * ((1 + C) * V) := by
    have hD : Dᴴ = D := by
      ext i j : 2
      by_cases e : i = j <;> simp [D, e, Ne.symm]
    have : (1 + (C - Cᴴ))ᴴ * (1 + C) = 1 + Cᴴ * (1 + C) := by
      rw [conjTranspose_add, conjTranspose_one, conjTranspose_sub, conjTranspose_conjTranspose,
        add_mul, one_mul, sub_mul, mul_add C, mul_one, m.facts.1]
      abel
    unfold L
    change U * D = _ at eqn
    rw [← Matrix.mul_assoc, ← hD, ← conjTranspose_mul, eqn, conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc _ (1 + C), this,
      add_mul, one_mul, mul_add, v, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have high (i j) (hj : p j = true) : L i j = D i j := by
    have : L - Uᴴ * (Cᴴ * V) = D := by
      unfold L
      rw [← mul_sub, ← sub_mul, add_sub_assoc, ← eqn, ← Matrix.mul_assoc, u, one_mul]
    suffices t : (Uᴴ * (Cᴴ * V)) i j = 0 by rw [← this, Matrix.sub_apply, t, sub_zero]
    rw [mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    refine mul_eq_zero_of_right _ ?_
    rw [mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    rw [conjTranspose_apply]
    by_cases e : C l k = 0
    · rw [e, star_zero, zero_mul]
    rw [w l j (by simp [(m l k e).1, hj]), mul_zero]
  refine ⟨of (fun i j => if p i ∧ p j = false then L i j / s i else 0), ?_, ?_, ?_⟩
  · intro i j nz
    simp only [Bool.not_eq_false', Bool.not_eq_true']
    exact of_not_not fun h => nz (ite_eq_right h)
  · have e : (Uᴴ * V)ᴴ * (Uᴴ * V) = 1 := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U,
        mul_eq_one_comm.mp u, one_mul, v]
    intro i j
    rw [of_apply]
    split
    next h =>
      have t : (Uᴴ * (C * V)) i j = 0 := by
        rw [mul_apply]; simp [fun k => low k j h.2]
      unfold L
      rw [add_mul, one_mul, mul_add, Matrix.add_apply, t, add_zero, norm_div,
        Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (hs i))]
      exact div_le_one_of_le₀ ((entry_le_one e i j).trans (hs i)) (zero_le_one.trans (hs i))
    simp
  · ext i j : 2
    rw [diagonal_mul, Matrix.add_apply, of_apply]
    change L i j = _
    have sn : (s i : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le (hs i)).ne'
    cases hi : p i with
    | false =>
      have t : ((C * V)ᴴ * ((1 + C) * V)) i j = 0 := by
        rw [mul_apply]; simp [fun k => low k i hi]
      have t' := congr($(lo) i j)
      rw [diagonal_mul, Matrix.add_apply, t, add_zero] at t'
      simp [r, hi, ← t', sn]
    | true =>
      cases hj : p j with
      | false =>
        rw [one_apply_ne (ne_of_apply_ne p (by simp [hi, hj]))]
        simp [r, hi, mul_div_cancel₀ _ sn]
      | true =>
        rw [high i j hj]
        simp [r, hi, D, diagonal_apply, one_apply]

private lemma norm_det_one (u : Uᴴ * U = 1) : ‖U.det‖ = 1 := by
  have h := congr(‖($(u)).det‖)
  rw [det_mul, det_conjTranspose, norm_mul, norm_star, det_one, norm_one] at h
  nlinarith [norm_nonneg U.det]

omit [Fintype I] in
private lemma id_bound (i j : I) : ‖(1 : Matrix I I ℂ) i j‖ ≤ 1 := by
  rw [one_apply]; split <;> simp

private lemma cap (u : Uᴴ * U = 1) (v : Vᴴ * V = 1)
    (eqn : U * diagonal (fun i => (s i : ℂ)) = (1 + (C - Cᴴ)) * V)
    {M : ℝ} (hM : 1 ≤ M) (hc : ∀ i j, ‖C i j‖ ≤ M) (i : I) :
    s i ≤ (3 * (Fintype.card I : ℝ)^2) * M := by
  have e := congr(Uᴴ * $(eqn))
  rw [← Matrix.mul_assoc, u, one_mul] at e
  have hb i j : ‖(1 + (C - Cᴴ)) i j‖ ≤ 3 * M := by
    rw [Matrix.add_apply, Matrix.sub_apply, conjTranspose_apply, show 3*M = M+(M+M) by ring]
    exact (norm_add_le _ _).trans <| add_le_add ((id_bound _ _).trans hM) <|
      (norm_sub_le _ _).trans <| add_le_add (hc _ _) (by rw [norm_star]; exact hc _ _)
  have u' i j : ‖Uᴴ i j‖ ≤ 1 := by
    rw [conjTranspose_apply, norm_star]
    exact entry_le_one u _ _
  have ht := mul_bound u' (mul_bound hb (entry_le_one v)) i i
  rw [← e, diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs] at ht
  exact ((le_abs_self _).trans ht).trans_eq (by ring)

public theorem exists_nf
    (mask : ∀ i j, C i j ≠ 0 → p i = false ∧ p j = true)
    {M : ℝ} (hM : 1 ≤ M) (hc : ∀ i j, ‖C i j‖ ≤ M) :
    Nonempty (ShearNF p C (3 * (Fintype.card I : ℝ)^2 * M)) := by
  have m : Cut p C := mask
  have skew : (C - Cᴴ)ᴴ = -(C - Cᴴ) := by simp
  have off i j (e : p i = p j) : (C - Cᴴ) i j = 0 := by
    have o i j (h : p i = p j) : C i j = 0 := by
      by_contra n
      simp [(m i j n).1, (m i j n).2] at h
    rw [Matrix.sub_apply, o i j e, conjTranspose_apply, o j i e.symm, star_zero, sub_zero]
  obtain ⟨U, V, s, u, v, w, hs, eqn⟩ := polar _ skew off
  have cs := cap u v eqn hM hc
  let r i := if p i then s i else (s i)⁻¹
  have pos i : 0 < r i := by
    have := zero_lt_one.trans_le (hs i)
    unfold r
    split
    · exact this
    exact inv_pos.mpr this
  obtain ⟨B, b, hb, e⟩ := tails u v w m hs eqn
  change _ = diagonal (fun i => (r i : ℂ)) * (1 + B) at e
  refine ⟨⟨U, (1 + B) * Vᴴ, V * (1 - B), r, pos, ?_, ?_, ?_, u, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    simpa only [r, ite_eq_left hi, Set.mem_Icc] using And.intro (hs i) (cs i)
  · intro i hi
    simpa only [r, hi, Bool.false_eq_true, ↓reduceIte, inv_inv, Set.mem_Icc] using
      And.intro (hs i) (cs i)
  · have h := congr(‖($(e)).det‖)
    rw [det_mul, det_conjTranspose, det_mul, m.facts.2, one_mul, norm_mul, norm_star,
      norm_det_one u, norm_det_one v, one_mul,
      det_mul, b.facts.2, mul_one, det_diagonal, norm_prod] at h
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pos _)] using h.symm
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, v, one_mul, mul_sub, mul_one,
      add_mul, b.facts.1, add_zero, one_mul, add_sub_cancel_right]
  · intro i j hi hj
    rw [add_mul, one_mul, mul_sub, mul_one, Matrix.add_apply, Matrix.sub_apply]
    have ne : p i ≠ p j := by simp [hi, hj]
    rw [w.conj i j ne, w i j ne, zero_add, zero_sub, neg_eq_zero]
    constructor
    · rw [mul_apply]
      refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left ?_ _
      by_contra n
      have := (b i k n).1
      simp [hi] at this
    · rw [mul_apply]
      refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_
      by_contra n
      have := (b k j n).2
      simp [hj] at this
  · intro i j
    have v' i j : ‖Vᴴ i j‖ ≤ 1 := by
      rw [conjTranspose_apply, norm_star]
      exact entry_le_one v _ _
    constructor
    · refine (mul_bound (a := 1 + 1) ?_ v' i j).trans_eq (by ring)
      intro i j
      rw [Matrix.add_apply]
      exact (norm_add_le _ _).trans (add_le_add (id_bound _ _) (hb _ _))
    · refine (mul_bound (b := 1 + 1) (entry_le_one v) ?_ i j).trans_eq (by ring)
      intro i j
      rw [Matrix.sub_apply]
      exact (norm_sub_le _ _).trans (add_le_add (id_bound _ _) (hb _ _))
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), ← e,
      Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.mp v, mul_one,
      ← Matrix.mul_assoc, mul_eq_one_comm.mp u, one_mul]

end ShearNF
end OAI.NumberTheory.BSD.RADCOM.Charge
