module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Arch

/-!
# Changing jet coordinates

Explicit matrices. Shift the reference center, scale variable.
Their cost is O(δ).
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open Filter Literal Panel

variable {p : ℕ} [Fact p.Prime] {X Y Z : Block}

lemma seg_id_blue : Ink.Blue (.id X : Ink X X (Cp p)) := by
  filter_upwards with E _ i j
  simp only [Ink.id, Matrix.one_apply]
  split <;> simp

lemma seg_seq_blue {M : Ink X Y (Cp p)} {N : Ink Y Z (Cp p)}
    (m : M.Blue) (n : N.Blue) : (M.seq N).Blue := by
  filter_upwards [m,n] with E hm hn ℓ i j
  rw [Ink.seq, Matrix.mul_apply]
  exact E.sum_mem fun _ _ => E.mul_mem (hn ..) (hm ..)

namespace Segue

/-- Admissible changes of jet coordinates. -/
@[expose] def Tune (M : Ink X X (Cp p)) (c : ℝ) : Prop :=
  M.Blue ∧ M.Bound c ∧ ∃ N : Ink X X (Cp p), N.Blue ∧ N.Bound c ∧
    M.seq N = .id X ∧ N.seq M = .id X

variable {c d : ℝ} {M N : Ink X X (Cp p)}

lemma Tune.mono (h : Tune M c) (l : c ≤ d) : Tune M d := by
  obtain ⟨m,mb,N,n,nb,eq⟩ := h
  exact ⟨m, mb.mono l, N, n, nb.mono l, eq⟩

lemma Tune.id : Tune (.id X : Ink X X (Cp p)) 0 := by
  have e : Ink.seq (.id X : Ink X X (Cp p)) (.id X) = .id X := by
    funext k
    exact one_mul _
  exact ⟨seg_id_blue, .id, .id X, seg_id_blue, .id, e, e⟩

lemma Tune.seq (m : Tune M c) (n : Tune N d) : Tune (M.seq N) (c+d) := by
  obtain ⟨m,mc,m',p,pc,em,fm⟩ := m
  obtain ⟨n,nd,n',q,qd,en,fn⟩ := n
  refine ⟨seg_seq_blue m n, mc.seq nd, n'.seq m', seg_seq_blue q p,
    (qd.seq pc).mono (add_comm ..).le, ?_, ?_⟩
  · funext ℓ
    simp only [Ink.seq, Ink.id]
    rw [mul_assoc, ← mul_assoc (n' ℓ), show n' ℓ * N ℓ = 1 from congrFun en ℓ, one_mul]
    exact congrFun em ℓ
  · funext ℓ
    simp only [Ink.seq, Ink.id]
    rw [mul_assoc, ← mul_assoc (M ℓ), show M ℓ * m' ℓ = 1 from congrFun fm ℓ, one_mul]
    exact congrFun fn ℓ

variable (δ : PosReal)

@[expose] def translate (a : Cp p) : Ink (jet δ) (jet δ) (Cp p) :=
  fun ℓ => Matrix.of fun (i j : Fin (order δ ℓ)) => shiftCoeff a j i

@[expose] def dilate (a : Cp p) : Ink (jet δ) (jet δ) (Cp p) :=
  fun ℓ => Matrix.diagonal fun (i : Fin (order δ ℓ)) => a ^ i.val

variable {a : Cp p}

lemma tune_translate (ha : ∀ᶠ E in stages p, a ∈ E) (h : ‖a‖ ≤ 1) :
    Tune (translate δ a) 0 := by
  have blue (a : Cp p) (h : ∀ᶠ E in stages p, a ∈ E) : (translate δ a).Blue := by
    filter_upwards [h] with E h ℓ i j using shiftCoeff_mem h _ _
  have bound (a : Cp p) (h : ‖a‖ ≤ 1) : (translate δ a).Bound 0 := by
    apply Ink.Bound.of_eventually
    filter_upwards with ℓ i j
    rw [zero_mul, Real.exp_zero]
    exact norm_shiftCoeff h ..
  have eq (a b : Cp p) (h : a + b = 0) :
      (translate δ a).seq (translate δ b) = .id _ := by
    funext ℓ i j
    change Fin (order δ ℓ) at i j
    rw [Ink.seq, translate, translate, Matrix.mul_apply, Ink.id, Matrix.one_apply]
    simp only [Matrix.of_apply]
    have := shiftCoeff_add a b j.isLt i.val
    rw [h, shiftCoeff_zero, ← Fin.sum_univ_eq_sum_range] at this
    simp only [Fin.val_inj] at this
    refine Eq.trans ?_ this.symm
    apply Finset.sum_congr rfl
    exact fun _ _ => mul_comm ..
  exact ⟨blue a ha, bound a h, translate δ (-a),
    blue _ (ha.mono fun E => E.neg_mem), bound _ (by rwa [norm_neg]),
    eq _ _ (add_neg_cancel a), eq _ _ (neg_add_cancel a)⟩

lemma order_le (ℓ) : order δ ℓ ≤ (δ : ℝ) * ℓ :=
  Nat.floor_le (mul_nonneg δ.prop.le (Nat.cast_nonneg _))

lemma tune_dilate (ha : ∀ᶠ E in stages p, a ∈ E) (h : a ≠ 0) :
    Tune (dilate δ a) (|Real.log ‖a‖| * (δ : ℝ)) := by
  have blue (a : Cp p) (h : ∀ᶠ E in stages p, a ∈ E) : (dilate δ a).Blue := by
    filter_upwards [h] with E h ℓ i j
    rw [dilate, Matrix.diagonal_apply]
    split
    · exact E.pow_mem h _
    · exact E.zero_mem
  have bound (a : Cp p) (h : a ≠ 0) :
      (dilate δ a).Bound (|Real.log ‖a‖| * (δ : ℝ)) := by
    apply Ink.Bound.of_eventually
    filter_upwards with ℓ i j
    change Fin (order δ ℓ) at i j
    rw [dilate, Matrix.diagonal_apply]
    split
    · have : ‖a‖ ^ i.val = Real.exp (i.val * Real.log ‖a‖) := by
        rw [Real.exp_nat_mul,Real.exp_log (norm_pos_iff.mpr h)]
      rw [norm_pow, this, mul_comm _ (Real.log _), mul_assoc]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul (le_abs_self _)
        ((Nat.cast_le (α := ℝ)).mpr i.isLt.le |>.trans (order_le δ ℓ))
        (Nat.cast_nonneg _) (abs_nonneg _)
    · rw [norm_zero]; positivity
  have eq (a b : Cp p) (h : b * a = 1) :
      (dilate δ a).seq (dilate δ b) = .id _ := by
    funext ℓ
    rw [Ink.seq, dilate, dilate, Matrix.diagonal_mul_diagonal]
    simp only [← mul_pow, h, one_pow]
    exact Matrix.diagonal_one
  have bi := bound a⁻¹ (inv_ne_zero h)
  rw [norm_inv, Real.log_inv, abs_neg] at bi
  exact ⟨blue a ha, bound a h, dilate δ a⁻¹,
    blue _ (ha.mono fun E => E.inv_mem), bi,
    eq _ _ (inv_mul_cancel₀ h), eq _ _ (mul_inv_cancel₀ h)⟩

variable {δ}
variable {P : Panel p}

/-- Start with columns the jet in polynomial coordinates
`(z - c)^i`. Translate, then dilate, producing exactly coefficients in
polynomial coordinates `((z - d)/scale)^i`. -/
lemma jet_translate_dilate (c d scale : Cp p)
    (M : Ink X (jet δ) (Cp p)) (ℓ : ℕ) (w : Pt P)
    (f : Pt P → Cp p) (b : Pin p) (j : X.idx ℓ)
    (h : ∀ i : Fin (order δ ℓ), M ℓ i j = b.jet w c (order δ ℓ) f i)
    (i : Fin (order δ ℓ)) :
    M.seq ((translate δ (d-c)).seq (dilate δ scale)) ℓ i j =
      scale ^ i.val * b.jet w d (order δ ℓ) f i := by
  rw [Ink.seq, Ink.seq, Matrix.mul_assoc, dilate, Matrix.diagonal_mul, Matrix.mul_apply,
    b.jet_shift d c, ← Fin.sum_univ_eq_sum_range]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ => ?_)
  rw [h k, mul_comm]
  rfl

end Segue

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
