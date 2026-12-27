module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Round

/-!
# Cost of a real matrix wire

Measured by shear displacement. Subadditive, invariant under
invertible change of frame, has an associated graded inequality,
and controlled on the identity wire by length defect. This yields
clean comparator rules and a bound on scalar wires for round states;
the latter implies in turn a bound on dilation speed and growth.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix

namespace BSD.Ad.World.Pad

variable {S : World} {I J : Span} {α β γ δ : Type}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]

variable (x : S.Pad I α) (y : S.Pad I β)

lemma shearCost_nonneg (f : Matrix β α ℝ) : 0 ≤ x.shearCost f y := dist_nonneg

@[simp] lemma shearCost_zero : x.shearCost 0 y = 0 := by
  simp [shearCost, Deck.act_one]

lemma shearCost_add (f g : Matrix β α ℝ) :
    x.shearCost (f + g) y ≤ x.shearCost f y + x.shearCost g y := by
  rw [shearCost, shearMatrix_add, Deck.act_mul _ (by simp) (by simp)]
  refine (dist_triangle _ ((x.ten y).act (shearMatrix f)) _).trans_eq ?_
  rw [Deck.act_dist]
  rfl

lemma shearCost_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix β α ℝ) :
    x.shearCost (∑ i ∈ s, f i) y ≤ ∑ i ∈ s, x.shearCost (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (shearCost_add ..).trans (add_le_add le_rfl ih)

@[simp] lemma shearCost_neg (f : Matrix β α ℝ) :
    x.shearCost (-f) y = x.shearCost f y := by
  rw [shearCost, ← Deck.act_dist (shearMatrix f), ← Deck.act_mul _ (by simp) (by simp),
    ← shearMatrix_add, add_neg_cancel, shearMatrix_zero, Deck.act_one, dist_comm]
  rfl

lemma shearCost_perm (a : α ≃ γ) (b : β ≃ δ) (f : Matrix β α ℝ) :
    (x.perm a).shearCost (reindex b a f) (y.perm b) = x.shearCost f y := by
  rw [shearCost, ← perm_sumCongr, ← reindex_shearMatrix, ← Deck.act_perm, dist_perm]
  rfl

lemma shearCost_frame {A : Matrix α α ℝ} {B : Matrix β β ℝ} {f g : Matrix β α ℝ}
    (ha : A.det ≠ 0) (hb : B.det ≠ 0) (h : B*f = g*A) :
    (x.act A).shearCost g (y.act B) = x.shearCost f y := by
  have hp : (blockSum A B).det ≠ 0 := by simp [ha,hb]
  rw [shearCost, ← Deck.act_ten _ _ ha hb, ← Deck.act_mul _ (by simp) hp,
    Rotor.shear_frame h, Deck.act_mul _ hp (by simp), Deck.act_dist]
  rfl

lemma shearCost_source {A : Matrix α α ℝ} (ha : A.det ≠ 0) (f : Matrix β α ℝ) :
    (x.act A).shearCost f y = x.shearCost (f*A) y := by
  simpa only [Deck.act_one] using
    x.shearCost_frame y ha (B := 1) (by simp) (Matrix.one_mul (f*A))

lemma shearCost_target {B : Matrix β β ℝ} (hb : B.det ≠ 0) (f : Matrix β α ℝ) :
    x.shearCost f (y.act B) = x.shearCost (B⁻¹*f) y := by
  have h : B * (B⁻¹ * f) = f * (1 : Matrix α α ℝ) := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb)]
    simp
  simpa only [Deck.act_one] using x.shearCost_frame y (A := 1) (by simp) hb h

lemma shearCost_dilate (s t : ℝ) (f : Matrix β α ℝ) :
    (x.dilate s).shearCost f (y.dilate t) = x.shearCost (Real.exp (s-t) • f) y := by
  apply shearCost_frame _ _ (exp_det _) (exp_det _)
  rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← Real.exp_add, add_sub_cancel,
    Matrix.mul_smul, Matrix.mul_one]

lemma shearCost_clip (h : J ≤ I) (f : Matrix β α ℝ) :
    (x.clip h).shearCost f (y.clip h) ≤ x.shearCost f y := by
  rw [shearCost, ← Deck.clip_ten, ← Deck.act_clip]
  exact Deck.clip_dist ..

variable (z : S.Pad I γ)

@[simp] lemma shearCost_cols_right (g : Matrix γ β ℝ) :
    (x.ten y).shearCost (fromCols 0 g) z = y.shearCost g z := by
  rw [shearCost, ← dist_perm (Equiv.sumAssoc ..), Deck.act_perm, Rotor.cols_assoc,
    ten_assoc, Deck.act_ten _ _ (by simp) (by simp), Deck.act_one, dist_ten_left]
  rfl

@[simp] lemma shearCost_cols_left (f : Matrix γ α ℝ) :
    (x.ten y).shearCost (fromCols f 0) z = x.shearCost f z := by
  rw [← shearCost_perm _ _ (Equiv.sumComm α β) (Equiv.refl γ),
    Rotor.cols_swap, ten_swap, perm_refl, shearCost_cols_right]

@[simp] lemma shearCost_rows_left (f : Matrix β α ℝ) :
    x.shearCost (fromRows f 0) (y.ten z) = x.shearCost f y := by
  rw [shearCost, ← ten_assoc, ← Rotor.rows_assoc, ← Deck.act_perm,
    dist_perm, Deck.act_ten _ _ (by simp) (by simp), Deck.act_one, dist_ten_right]
  rfl

@[simp] lemma shearCost_rows_right (g : Matrix γ α ℝ) :
    x.shearCost (fromRows 0 g) (y.ten z) = x.shearCost g z := by
  rw [← shearCost_perm _ _ (Equiv.refl α) (Equiv.sumComm β γ),
    Rotor.rows_swap, ten_swap, perm_refl, shearCost_rows_left]

lemma shearCost_cols (f : Matrix γ α ℝ) (g : Matrix γ β ℝ) :
    (x.ten y).shearCost (fromCols f g) z ≤ x.shearCost f z + y.shearCost g z := by
  rw [Rotor.cols_split f g]
  exact (shearCost_add ..).trans_eq (by simp)

lemma shearCost_rows (f : Matrix β α ℝ) (g : Matrix γ α ℝ) :
    x.shearCost (fromRows f g) (y.ten z) ≤ x.shearCost f y + x.shearCost g z := by
  rw [Rotor.rows_split f g]
  exact (shearCost_add ..).trans_eq (by simp)

/-! ## Grading -/

lemma shearCost_grade (p : S.Pad I (α ⊕ β)) (q : S.Pad I (γ ⊕ δ))
    (f : Matrix γ α ℝ) (g : Matrix δ β ℝ) (u : Matrix δ α ℝ) :
    p.head.shearCost f q.head ^ 2 + p.tail.shearCost g q.tail ^ 2 ≤
      p.shearCost (fromBlocks f 0 u g) q ^ 2 := by
  unfold shearCost
  rw [← dist_perm (Equiv.sumSumSumComm α β γ δ), Deck.act_perm, Rotor.shear_shuffle]
  refine le_of_eq_of_le ?_ (Deck.d2_grade ..)
  rw [Deck.act_head _ (by simp) (by simp), Deck.act_tail _ (by simp) (by simp),
    Deck.grade_head, Deck.grade_tail]

lemma shearCost_grade_head (p : S.Pad I (α ⊕ β)) (q : S.Pad I (γ ⊕ δ))
    (f : Matrix γ α ℝ) (g : Matrix δ β ℝ) (u : Matrix δ α ℝ) :
    p.head.shearCost f q.head ≤ p.shearCost (fromBlocks f 0 u g) q :=
  le_of_sq_le_sq
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (shearCost_grade ..))
    (shearCost_nonneg ..)

lemma shearCost_grade_tail (p : S.Pad I (α ⊕ β)) (q : S.Pad I (γ ⊕ δ))
    (f : Matrix γ α ℝ) (g : Matrix δ β ℝ) (u : Matrix δ α ℝ) :
    p.tail.shearCost g q.tail ≤ p.shearCost (fromBlocks f 0 u g) q :=
  le_of_sq_le_sq
    ((le_add_of_nonneg_left (sq_nonneg _)).trans (shearCost_grade ..))
    (shearCost_nonneg ..)


lemma shearCost_from_head (p : S.Pad I (α ⊕ β)) (f : Matrix γ α ℝ) :
    p.head.shearCost f z ≤ p.shearCost (fromCols f 0) z := by
  have h := p.shearCost_grade_head (z.ten z) f 0 0
  rw [Deck.head_ten, ← fromRows_fromCols_eq_fromBlocks, fromCols_zero,
    shearCost_rows_left] at h
  exact h

lemma shearCost_from_tail (p : S.Pad I (α ⊕ β)) (f : Matrix γ α ℝ) (g : Matrix γ β ℝ) :
    p.tail.shearCost g z ≤ p.shearCost (fromCols f g) z := by
  have h := p.shearCost_grade_tail (z.ten z) 0 g f
  rw [Deck.tail_ten, ← fromRows_fromCols_eq_fromBlocks, fromCols_zero,
    shearCost_rows_right] at h
  exact h

lemma shearCost_to_head (q : S.Pad I (β ⊕ γ)) (f : Matrix β α ℝ) (g : Matrix γ α ℝ) :
    x.shearCost f q.head ≤ x.shearCost (fromRows f g) q := by
  have h := (x.ten x).shearCost_grade_head q f 0 g
  rw [Deck.head_ten, ← fromCols_fromRows_eq_fromBlocks, fromRows_zero,
    shearCost_cols_left] at h
  exact h

lemma shearCost_to_tail (q : S.Pad I (β ⊕ γ)) (g : Matrix γ α ℝ) :
    x.shearCost g q.tail ≤ x.shearCost (fromRows 0 g) q := by
  have h := (x.ten x).shearCost_grade_tail q 0 g 0
  rw [Deck.tail_ten, ← fromCols_fromRows_eq_fromBlocks, fromRows_zero,
    shearCost_cols_right] at h
  exact h

/-! ## Comparator rules -/

variable (x' : S.Pad I α) (y' : S.Pad I β) (f : Matrix β α ℝ)

private lemma shearCost_join_row (g : Matrix β α ℝ) :
    ((x.ten x').act (upperMatrix (-1))).shearCost (fromCols f g) y =
      (x.ten x').shearCost (fromCols f (-f+g)) y := by
  rw [shearCost_source _ _ (by simp)]
  simp [upperMatrix, fromCols_mul_fromBlocks]

private lemma shearCost_join_col (g : Matrix β α ℝ) :
    x.shearCost (fromRows f g) ((y.ten y').act (upperMatrix (-1))) =
      x.shearCost (fromRows (f+g) g) (y.ten y') := by
  rw [shearCost_target _ _ (by simp), inv_upperMatrix]
  simp [upperMatrix, fromBlocks_mul_fromRows]

lemma shearCost_from_low :
    (x.low x').shearCost f y ≤ x.shearCost f y + x'.shearCost f y := by
  rw [low_eq]
  refine (shearCost_from_head ..).trans ?_
  rw [shearCost_join_row, add_zero]
  exact (shearCost_cols ..).trans_eq (by rw [shearCost_neg])

lemma shearCost_to_high :
    x.shearCost f (y.high y') ≤ x.shearCost f y + x.shearCost f y' := by
  rw [high_eq]
  refine (shearCost_to_tail ..).trans ?_
  rw [shearCost_join_col, zero_add]
  exact shearCost_rows ..

lemma shearCost_from_high_left :
    (x.high x').shearCost f y ≤ x.shearCost f y := by
  rw [high_eq]
  refine (shearCost_from_tail y _ f f).trans_eq ?_
  rw [shearCost_join_row, neg_add_cancel, shearCost_cols_left]

lemma shearCost_from_high_right :
    (x.high x').shearCost f y ≤ x'.shearCost f y := by
  rw [high_eq]
  refine (shearCost_from_tail y _ 0 f).trans_eq ?_
  rw [shearCost_join_row, neg_zero, zero_add, shearCost_cols_right]

lemma shearCost_to_low_left :
    x.shearCost f (y.low y') ≤ x.shearCost f y := by
  rw [low_eq]
  refine (shearCost_to_head x _ f 0).trans_eq ?_
  rw [shearCost_join_col, add_zero, shearCost_rows_left]

lemma shearCost_to_low_right :
    x.shearCost f (y.low y') ≤ x.shearCost f y' := by
  rw [low_eq]
  refine (shearCost_to_head x _ f (-f)).trans_eq ?_
  rw [shearCost_join_col, add_neg_cancel, shearCost_rows_right, shearCost_neg]

lemma shearCost_block (w : S.Pad I δ) (g : Matrix δ γ ℝ) :
    (x.ten z).shearCost (blockSum f g) (y.ten w) ^ 2 =
      x.shearCost f y ^ 2 + z.shearCost g w ^ 2 := by
  rw [shearCost, ← Deck.shuffle x y z w, ← shearMatrix_shuffle, ← Deck.act_perm,
    dist_perm, Deck.act_ten _ _ (by simp) (by simp), dist_sq_ten]
  rfl

lemma shearCost_compare :
    (x.low x').shearCost f (y.low y') ^ 2 +
      (x.high x').shearCost f (y.high y') ^ 2 ≤
    x.shearCost f y ^ 2 + x'.shearCost f y' ^ 2 := by
  rw [low_eq, low_eq, high_eq, high_eq]
  refine (shearCost_grade _ _ _ _ 0).trans_eq ?_
  have h : upperMatrix (-1) * blockSum f f = blockSum f f * upperMatrix (-1) := by
    simp [upperMatrix,blockSum,fromBlocks_multiply]
  rw [← blockSum, shearCost_frame _ _ (by simp) (by simp) h, shearCost_block]

/-! ## Scalars -/

variable {x}

private lemma Round.shearCost_exp (hx : x.Round) (hl : x.Local) (t : ℝ) :
    x.shearCost (Real.exp t • 1) x ^ 2 ≤
      I.width^2 * Fintype.card α * Real.log (1 + Real.exp t ^ 2) := by
  have h := Deck.shearCost_one (hl.dilate t) hl
  rw [hx.gap_dilate hl, Pad.dilate, shearCost_source _ _ (exp_det _), Matrix.one_mul] at h
  exact h.trans_eq (by unfold Rotor.wing; ring)

lemma Round.shearCost_scalar_sq (hx : x.Round) (hl : x.Local) (z : ℝ) :
    x.shearCost (z • 1) x ^ 2 ≤
      I.width^2 * Fintype.card α * Real.log (1 + z ^ 2) := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · simpa only [Real.exp_log (neg_pos.mpr h), neg_smul, shearCost_neg, neg_sq] using
      hx.shearCost_exp hl (Real.log (-z))
  · simp
  · simpa only [Real.exp_log h] using hx.shearCost_exp hl (Real.log z)

lemma Round.shearCost_scalar (hx : x.Round) (hl : x.Local) (z : ℝ) :
    x.shearCost (z • 1) x ≤ Real.sqrt (Fintype.card α) * |z| := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (hx.shearCost_scalar_sq hl z).trans ?_
  have : I.width^2 ≤ 1 := by simpa using pow_le_pow_left₀ I.width_nonneg I.width_le 2
  rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity), mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (sq_nonneg _)).trans (mul_le_of_le_one_left (by positivity) this)
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1+z^2 by positivity)]

lemma Round.shearCost_speed (hx : x.Round) (t : ℝ) :
    x.shearCost ((Real.exp (-t) - Real.exp t) • 1) x ^ 2 =
      2 * dist (x.dilate t) x ^ 2 := by
  obtain ⟨a,b,h,hmat⟩ := Rotor.speed_exp α t
  have h' : b^2 + a^2 = 1 := by rwa [add_comm]
  rw [shearCost, ← Deck.act_dist (rotPair α a b), hx _ _ h,
    ← Deck.act_mul _ (Rotor.nonsingular _ h) (by simp), ← hmat,
    Deck.act_mul _ (by rw [det_blockSum]; exact mul_ne_zero (exp_det _) (exp_det _))
      (Rotor.nonsingular _ h'), hx _ _ h', Deck.act_ten _ _ (exp_det _) (exp_det _),
    dist_sq_ten, ← Pad.dilate, ← Pad.dilate]
  have hd : dist x (x.dilate (-t)) = dist (x.dilate t) x := by
    rw [← dist_dilate x (x.dilate (-t)) t, dilate_dilate, neg_add_cancel, dilate_zero]
  rw [hd, dist_comm x, two_mul]

lemma Round.speed_lift (hx : x.Round) (hl : x.Local) (t : ℝ) :
    2 * dist (x.dilate t) x ^ 2 ≤
      I.width^2 * Fintype.card α * Rotor.liftCost t := by
  rw [← hx.shearCost_speed]
  exact hx.shearCost_scalar_sq hl _

lemma Round.growth (hx : x.Round) (hl : x.Local) (t : ℝ) :
    dist (x.dilate t) x ^ 2 ≤ Fintype.card α * |t| := by
  have : I.width^2 ≤ 1 := by simpa using pow_le_pow_left₀ I.width_nonneg I.width_le 2
  have h := (hx.speed_lift hl t).trans
    (mul_le_mul_of_nonneg_left (Rotor.liftCost_linear t) (by positivity))
  rw [mul_assoc] at h
  have h' := h.trans (mul_le_of_le_one_left (by positivity) this)
  linarith

lemma Round.speed (hx : x.Round) (hl : x.Local) (t : ℝ) :
    dist (x.dilate t) x ≤ Real.sqrt (2 * Fintype.card α) * |t| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs, Real.sq_sqrt (by positivity)]
  have : I.width^2 ≤ 1 := by simpa using pow_le_pow_left₀ I.width_nonneg I.width_le 2
  have h := (hx.speed_lift hl t).trans
    (mul_le_mul_of_nonneg_left (Rotor.liftCost_square t) (by positivity))
  rw [mul_assoc] at h
  have h' := h.trans (mul_le_of_le_one_left (by positivity) this)
  linarith

end BSD.Ad.World.Pad

end OAI.NumberTheory.BirchSwinnertonDyer
