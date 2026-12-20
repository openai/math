module

public import OAI.NumberTheory.BSD.C11.A.Center.SheetVariance

/-!
# Word calibration

The calibration at real probes on two coordinates adds over letters.
Consequently the new Euler after centering, even at arbitrary real pegs
of the quaternionic chart, is asymptotically bounded below by 0,
as will follow from `Bonus`.
Also record fourth moment bounds on the word shifts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness Filter Topology QHerm
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

namespace Pick

variable {C : Stage} [C.Tensor] [C.Full] {ℓ : Type} (P : Pick C ℓ)
variable (w : Shape (Fin 2))

def wordPrice (β : ℝ) (r s : w.axis) : ℝ :=
  ∑ j, P.wordWt w j * (
    re (P.wordShift w j) r r * re (P.wordShift w j) s s - β * re (P.wordShift w j) r s ^ 2)

def wordCalib (β : ℝ) (k : ℕ) (r s : w.axis) : ℝ :=
  P.euler w k (rankOne (QCol.e r)) (rankOne (QCol.e s)) - k * P.wordPrice w β r s

/-- Uncentered fourth moment of word shifts. -/
def wordFourth (X : QHerm w.axis) : ℝ :=
  ∑ j, P.wordWt w j * ⟪X, P.wordShift w j⟫ ^ 4

lemma wordFourth_nonneg (X) : 0 ≤ P.wordFourth w X :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (P.wordWt_nonneg w _) (by positivity))

lemma wordWt_mul_prod (f : w.idx → P.L → ℝ) :
    ∑ j, P.wordWt w j * ∏ i, f i (j i) = ∏ i, ∑ l, P.p l * f i l := by
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib, wordWt]

private lemma wordWt_cross_zero {i i' : w.idx} (hi : i ≠ i')
    (f g : P.L → ℝ) (hf : ∑ l, P.p l * f l = 0) :
    ∑ j, P.wordWt w j * (f (j i) * g (j i')) = 0 := by
  have e := P.wordWt_mul_prod w fun k l =>
    (if k = i then f l else 1) * (if k = i' then g l else 1)
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at e
  rw [e]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [hi])

lemma re_wordShift_pick (j) (i i') (r s) :
    re (P.wordShift w j) (w.pick i r) (w.pick i' s) =
      if i = i' then P.g (j i) r s else 0 := by
  rw [re_apply, wordShift, Shape.shifts, blocks_apply, w.coord_pick, w.coord_pick]
  split <;> rfl

private lemma coord_localize (i r k) :
    P.m * w.localize (QCol.e (w.pick i r)) k =
      if k = i then P.coord r else 0 := by
  split
  next hk =>
    rw [hk, coord]
    congr 1
    ext s j : 1
    by_cases h : s = r <;> simp [QCol.ofReal_apply, h]
  next hk =>
    have hz : w.localize (QCol.e (w.pick i r)) k = 0 := by
      ext s j : 1
      simp [hk]
    rw [hz, Matrix.mul_zero]

lemma euler_pick (k : ℕ) (i i' : w.idx) (r s : Fin 2) :
    P.euler w k (rankOne (QCol.e (w.pick i r))) (rankOne (QCol.e (w.pick i' s))) =
      if i = i' then
        k * P.S.e (.one ..) (rankOne (P.coord r)) (rankOne (P.coord s))
      else 0 := by
  rw [P.euler_rankOne, Finset.sum_eq_single i]
  · by_cases h : i = i' <;> simp [P.coord_localize, h]
  · intro l _ h
    simp [P.coord_localize, h]
  · simp

namespace Good
variable [C.TensorFlat] [C.TensorVol] {P} {β : Set.Ioc (0:ℝ) 1} (h : P.Good β)
include h

lemma sum_wordWt : ∑ j, P.wordWt w j = 1 := by
  simpa [h.sum_p] using P.wordWt_mul_prod w fun _ _ => 1

lemma marginal_wordWt (i : w.idx) (f : P.L → ℝ) :
    ∑ j, P.wordWt w j * f (j i) = ∑ l, P.p l * f l := by
  have e := P.wordWt_mul_prod w fun k l => if k = i then f l else 1
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true] at e
  rw [e, Finset.prod_eq_single i]
  · simp
  · intro k _ hk; simp [hk, h.sum_p]
  · simp

lemma wordVar_pick (i : w.idx) (r) :
    P.wordVar w (QCol.e (w.pick i r)) = P.varAt (P.coord r) := by
  rw [wordVar, Finset.sum_eq_single i]
  · rw [P.coord_localize, ite_eq_left rfl]
  · intro k _ hk; rw [P.coord_localize, ite_eq_right hk, h.varAt_zero]
  · simp

private lemma sum_g_apply (r s) : ∑ l, P.p l * P.g l r s = 0 := by
  have hz := congrArg (fun x : Herm (Fin 2) ℝ => x r s) h.sum_g
  simpa [Herm.mat_sum, Matrix.sum_apply] using hz

lemma wordPrice_pick (i i' : w.idx) (r s : Fin 2) :
    P.wordPrice w β (w.pick i r) (w.pick i' s) =
      if i = i' then ∑ l, P.p l * (P.g l r r * P.g l s s - β.val * P.g l r s ^ 2)
      else 0 := by
  simp only [wordPrice, re_wordShift_pick, ite_true]
  by_cases he : i = i'
  · subst i'
    simpa using h.marginal_wordWt w i
      (fun l => P.g l r r * P.g l s s - β.val * P.g l r s ^ 2)
  · simpa [he] using P.wordWt_cross_zero w he (fun l => P.g l r r)
      (fun l => P.g l s s) (h.sum_g_apply r r)

lemma wordCalib_pick (k : ℕ) (i i' : w.idx) (r s : Fin 2) :
    P.wordCalib w β k (w.pick i r) (w.pick i' s) =
      if i = i' then k * P.calib β r s else 0 := by
  rw [wordCalib, P.euler_pick, h.wordPrice_pick, calib, mul_sub]
  split <;> simp

end Good
end Pick

namespace RawW.Good

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
    [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol]
    {R : RawW C} {a : ℝ} {β : Set.Ioc (0:ℝ) 1} (h : R.Good a β)
variable (w : Shape (Fin 2))
include h

lemma wordVar (r : w.axis) :
    Tendsto (fun n => ((R.P n).wordVar w (QCol.e r)).toReal) wFilter (𝓝 0) := by
  obtain ⟨i,u,rfl⟩ := w.exists_pick r
  simp_rw [(h.stage _).wordVar_pick]
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h.bVar u)
  rw [ENNReal.toReal_zero] at ht
  exact ht

lemma wordCalib (k : ℕ) (r s : w.axis) :
    Tendsto (fun n => (R.P n).wordCalib w β k r s) wFilter (𝓝 0) := by
  obtain ⟨i,u,rfl⟩ := w.exists_pick r
  obtain ⟨j,v,rfl⟩ := w.exists_pick s
  simp_rw [(h.stage _).wordCalib_pick]
  split
  · simpa using (h.calib u v).const_mul (k : ℝ)
  · exact tendsto_const_nhds

lemma fourth_shift_entry (r s : w.axis) :
    ∃ K, ∀ n, ∑ j, (R.P n).wordWt w j * re ((R.P n).wordShift w j) r s ^ 4 ≤ K := by
  obtain ⟨i,u,rfl⟩ := w.exists_pick r
  obtain ⟨j,v,rfl⟩ := w.exists_pick s
  simp only [Pick.re_wordShift_pick]
  split
  · obtain ⟨K,hK⟩ := h.tag.fourth u v
    refine ⟨K,fun n => ?_⟩
    rw [(h.stage n).marginal_wordWt w i (fun l => (R.P n).g l u v ^ 4)]
    exact hK n
  · exact ⟨0, by simp⟩

omit h in
private lemma norm_fourth {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) :
    ‖A‖ ^ 4 ≤ Fintype.card (ι × ι) * ∑ t : ι × ι, A t.1 t.2 ^ 4 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι × ι => (1:ℝ))
    (fun t => A t.1 t.2 ^ 2)
  rw [show 4 = 2*2 from rfl, pow_mul, Matrix.frobenius_norm_sq, ← Fintype.sum_prod_type']
  simpa [← pow_mul] using h

lemma wordFourth (X : QHerm w.axis) :
    ∃ K, ∀ n, (R.P n).wordFourth w X ≤ K := by
  choose K hK using h.fourth_shift_entry w
  let d : ℝ := ‖(re X).mat‖ ^ 4 * Fintype.card (w.axis × w.axis)
  have hd : 0 ≤ d := by unfold d; positivity
  refine ⟨d * ∑ t : w.axis × w.axis, K t.1 t.2, fun n => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hK t.1 t.2 n) hd)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum, mul_left_comm d]
  apply mul_le_mul_of_nonneg_left _ ((R.P n).wordWt_nonneg w j)
  conv_lhs => rw [← Pick.wordShift_real, inner_ofReal, ← (by decide : Even 4).pow_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _).trans ?_
  unfold d
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_fourth _) (by positivity)

omit h in
private lemma price_bound (β : Set.Ioc (0:ℝ) 1) (x y z : ℝ) :
    -(1 + x^4 + y^4 + z^4) ≤ x*y - β.val * z^2 := by
  -- certificates 0.5(x+y)^2 + (x²-1/4)^2 + (y²-1/4)^2 + (z²−1/2)^2
  linarith only [sq_nonneg (x + y), sq_nonneg (x^2 - 1/4), sq_nonneg (y^2 - 1/4),
    sq_nonneg (z^2 - 1/2), mul_le_mul_of_nonneg_right β.property.2 (sq_nonneg z)]

private lemma price_lo (r s : w.axis) :
    ∃ K, ∀ n, K ≤ (R.P n).wordPrice w β r s := by
  choose f hf using h.fourth_shift_entry w
  refine ⟨-(1 + f r r + f s s + f r s), fun n => ?_⟩
  refine le_trans (neg_le_neg (add_le_add (add_le_add (add_le_add
    ((h.stage n).sum_wordWt w).le (hf r r n)) (hf s s n)) (hf r s n))) ?_
  rw [← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_one_add, ← mul_add, ← mul_add, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (price_bound β ..) ((R.P n).wordWt_nonneg w j)

lemma euler_ge (k : ℕ) (r s : w.axis) :
    (wFilter : Filter ℕ).IsBoundedUnder (· ≥ ·) fun n =>
      (R.P n).euler w k (rankOne (QCol.e r)) (rankOne (QCol.e s)) := by
  obtain ⟨K,hK⟩ := h.price_lo w r s
  obtain ⟨c,hc⟩ := (h.wordCalib w k r s).isBoundedUnder_ge
  refine ⟨c + k * K, ?_⟩
  rw [eventually_map] at hc ⊢
  exact hc.mono fun n hn => (add_le_add hn
    (mul_le_mul_of_nonneg_left (hK n) (Nat.cast_nonneg k))).trans_eq (sub_add_cancel ..)

end RawW.Good
end OAI.NumberTheory.BSD.C11
