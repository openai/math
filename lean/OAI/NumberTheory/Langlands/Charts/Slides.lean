module

public import OAI.NumberTheory.Langlands.Charts.Price.Fleck
public import OAI.NumberTheory.Langlands.Charts.Witness

/-! # Witnesses with identity matrix, probes, price monotonicity -/

@[expose] public section

noncomputable section
open Filter Topology Set

namespace OAI.NumberTheory.Langlands.Charts


open scoped Ac

variable {C : Ac} [Tensor C] [Rows C] {H : Charts C} {A B : Row C}

def pilot (H : Charts C) (h : A.Same B) (t : ℝ) :=
  H.sum h (H.shift (H.origin A) (-t)) (H.origin B)

namespace Rel

abbrev Slide (R : H.Rel) (x y : H A) := R x (aid _) y

namespace Theory

variable {R : H.Rel} (T : R.Theory)
include T

theorem slide_trans {x y z : H A} (a : R.Slide x y) (b : R.Slide y z) : R.Slide x z := by
  unfold Slide
  simpa using T.seq .rfl .rfl a b

theorem slide_act {x y : H A} (e : A.Iso B) (a : R.Slide x y) :
    R.Slide (H.act e x) (H.act e y) := by
  unfold Slide
  simpa using T.seq e.same.symm e.same (T.act e x).2 (T.seq .rfl e.same a (T.act e y).1)

theorem slide_mul {x y : H A} {x' y' : H B} (a : R.Slide x y) (b : R.Slide x' y') :
    R.Slide (H.mul x x') (H.mul y y') := by
  have r := T.mul .rfl .rfl a b
  rw [tMap_aid] at r
  exact r

theorem slide_sum {x y : H A} {x' y' : H B} (h : A.Same B) (a : R.Slide x y) (b : R.Slide x' y') :
    R.Slide (H.sum h x x') (H.sum h y y') := by
  have r := T.sum h h .rfl a b
  rw [bip.map_aid] at r
  exact r

theorem slide_shift {x y : H A} {s t : ℝ} (h : s ≤ t) (a : R.Slide x y) :
    R.Slide (H.shift x s) (H.shift y t) :=
  T.slide_trans (T.shift .rfl s a) (T.shift_mono y h)

theorem slide_down (x : H A) {t : ℝ} (ht : 0 ≤ t) : R.Slide (H.shift x (-t)) x :=
  T.slide_trans (T.shift_mono _ (neg_nonpos.mpr ht)) (T.shift_zero x).1

theorem pilot_origin (h : A.Same B) {t : ℝ} (ht : 0 ≤ t) :
    R.Slide (H.pilot h t) (H.origin _) :=
  T.slide_trans (T.slide_sum h (T.slide_down _ ht) (T.aid _)) (T.sum_origin h).1

theorem origin_pilot (h : A.Same B) {t : ℝ} (ht : 0 ≤ t) :
    R.Slide (H.shift (H.origin _) (-t)) (H.pilot h t) :=
  T.to_sum h.left.symm (T.shift h.left.symm _ (T.origin h.left.symm _))
    (T.seq_eq h.right.symm .rfl (T.shift h.right.symm _ (T.origin h.right.symm bip.snd))
      (T.slide_down _ ht) (by simp))

end Theory

end Rel

namespace Price

variable {P : H.Price} {x y : H A} {J : ℝ}

theorem slide_left (w : P.Left.Slide x y) (z : H A) (hJ : 0 < J) : P.Q x z J ≤ P.Q y z J :=
  div_le_div_of_nonneg_right (by simpa using P.okLeft.mono .rfl .rfl w (aid _) z hJ) A.dim_pos.le

theorem slide_right (w : P.Right.Slide x y) (z : H A) (hJ : 0 < J) : P.Q z y J ≤ P.Q z x J :=
  div_le_div_of_nonneg_right (by simpa using P.okRight.mono .rfl .rfl w (aid _) z hJ) A.dim_pos.le

theorem slide_left_eq (w : P.Left.Iso x (.refl _) y) (z : H A) (hJ : 0 < J) :
    P.Q x z J = P.Q y z J :=
  le_antisymm (slide_left w.1 _ hJ) (slide_left w.2 _ hJ)

theorem slide_right_eq (w : P.Right.Iso x (.refl _) y) (z : H A) (hJ : 0 < J) :
    P.Q z x J = P.Q z y J :=
  le_antisymm (slide_right w.2 _ hJ) (slide_right w.1 _ hJ)

namespace Good

variable (p : P.Good)
include p

theorem Q_nn (x y : H A) (hJ : 0 < J) : 0 ≤ P.Q x y J :=
  div_nonneg (p.nonneg .rfl _ _ _ hJ) A.dim_pos.le

theorem Q_down (x y : H A) (t) (hJ : 0 < J) :
    P.Q x (H.shift y (-t)) J = Real.exp (t / J) * P.Q x y J := by
  rw [Q, Q, p.shift_right .rfl _ _ _ _ hJ, neg_neg, mul_div_assoc]

theorem Q_up (x y : H A) (t) (hJ : 0 < J) :
    P.Q (H.shift x t) y J = Real.exp (t / J) * P.Q x y J := by
  rw [Q, Q, p.shift_left .rfl _ _ _ _ hJ, mul_div_assoc]

theorem Q_blocks (h : A.Same B) (x y : H A) (z w : H B) (hJ : 0 < J) :
    P.Q (H.sum h x z) (H.sum h y w) J =
      (A.dim * P.Q x y J + B.dim * P.Q z w J) / (A.dim + B.dim) := by
  have r := p.sum h h .rfl x z (aid _) (aid _) y w hJ
  rw [bip.map_aid] at r
  unfold Q
  rw [mul_div_cancel₀ _ A.dim_pos.ne', mul_div_cancel₀ _ B.dim_pos.ne', Row.dim_sum]
  exact congrArg (· / _) r

theorem Q_pair (x y : H A) (z w : H B) (hJ : 0 < J) :
    P.Q (H.mul x z) (H.mul y w) J = P.Q x y J * P.Q z w J := by
  have r := p.mul .rfl .rfl x z (aid _) (aid _) y w hJ
  rw [tMap_aid] at r
  unfold Q
  rw [div_mul_div_comm, Row.dim_mul]
  exact congrArg (· / _) r

omit p in
private theorem Q_both_le (e : A.Iso B) {x y : H A} {z w : H B}
    (l : P.Left x e.hom z) (r : P.Right w e.inv y) (hJ : 0 < J) :
    P.Q x y J ≤ P.Q z w J := by
  have h := P.okLeft.mono e.same e.same.symm l e.inv y hJ
  have k := P.okRight.mono e.same.symm .rfl r (aid _) z hJ
  rw [e.hom_inv] at h
  rw [Mor.aid_seq] at k
  rw [Q, Q, e.dim_eq]
  exact div_le_div_of_nonneg_right (h.trans k) B.dim_pos.le

end Good

def cap (P : H.Price) (x : H A) (J : ℝ) :=
  max (P.Q x (H.origin _) J) (P.Q (H.origin _) x J)

theorem mild_cap (P : H.Price) (x : H A) : P.Mild (P.cap x) x :=
  fun _ _ => ⟨le_max_left .., le_max_right ..⟩

namespace Mild

variable {M N : ℝ → ℝ}

theorem mono (h : P.Mild M x) (k : ∀ J, 0 < J → M J ≤ N J) : P.Mild N x :=
  fun J hJ => ⟨(h J hJ).1.trans (k J hJ), (h J hJ).2.trans (k J hJ)⟩

variable (p : P.Good)
include p

theorem nonneg (h : P.Mild M x) (hJ : 0 < J) : 0 ≤ M J :=
  (p.Q_nn _ _ hJ).trans (h J hJ).1

theorem act (e : A.Iso B) (h : P.Mild M x) : P.Mild M (H.act e x) := by
  intro J hJ
  exact ⟨(Good.Q_both_le e.symm (p.lower.act e x).2 (p.upper.origin e.same _) hJ).trans (h J hJ).1,
    (Good.Q_both_le e.symm (p.lower.origin e.same.symm _) (p.upper.act e x).1 hJ).trans (h J hJ).2⟩

theorem shift {t c : ℝ} (h : P.Mild M x) (ht : |t| ≤ c) :
    P.Mild (fun J => Real.exp (c / J) * M J) (H.shift x t) := by
  intro J hJ
  rw [p.Q_up _ _ _ hJ]
  nth_rw 2 [← neg_neg t]
  rw [p.Q_down _ _ _ hJ]
  constructor
  · exact mul_le_mul (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ((le_abs_self _).trans ht) hJ.le))
      (h J hJ).1 (p.Q_nn _ _ hJ) (Real.exp_pos _).le
  · exact mul_le_mul (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ((neg_le_abs _).trans ht) hJ.le))
      (h J hJ).2 (p.Q_nn _ _ hJ) (Real.exp_pos _).le

theorem mul {z : H B} (h : P.Mild M x) (k : P.Mild N z) :
    P.Mild (M * N) (H.mul x z) := by
  intro J hJ
  rw [← slide_right_eq (p.upper.mul_origin A B) _ hJ, ← slide_left_eq (p.lower.mul_origin A B) _ hJ,
    p.Q_pair _ _ _ _ hJ, p.Q_pair _ _ _ _ hJ]
  exact ⟨mul_le_mul (h J hJ).1 (k J hJ).1 (p.Q_nn _ _ hJ) (h.nonneg p hJ),
    mul_le_mul (h J hJ).2 (k J hJ).2 (p.Q_nn _ _ hJ) (h.nonneg p hJ)⟩

theorem sum {z : H B} (e : A.Same B) (h : P.Mild M x) (k : P.Mild M z) :
    P.Mild M (H.sum e x z) := by
  intro J hJ
  rw [← slide_right_eq (p.theoryRight.sum_origin e) _ hJ,
    ← slide_left_eq (p.theoryLeft.sum_origin e) _ hJ,
    p.Q_blocks _ _ _ _ _ hJ, p.Q_blocks _ _ _ _ _ hJ]
  have := A.dim_pos
  have := B.dim_pos
  obtain ⟨_, _⟩ := h J hJ
  obtain ⟨_, _⟩ := k J hJ
  constructor <;> rw [div_le_iff₀' (add_pos A.dim_pos B.dim_pos), add_mul] <;>
    gcongr

end Mild

end Price

end OAI.NumberTheory.Langlands.Charts
