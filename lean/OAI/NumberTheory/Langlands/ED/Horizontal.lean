module

public import OAI.NumberTheory.Langlands.ED.Family
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ED.WidthReal

/-!
# Polynomials at all widths

Rank is constant. Degree is affine with positive linear part; this uses
boundedness of subbundle degrees in a fixed bundle. Consequently each
horizontal family has its own positive semidefinite Gram form.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections
open scoped Ac ComplexOrder ComplexConjugate

variable {d : Type} {P : Matrix d d ℂ → ℂ}

namespace Rect

theorem line_sq (hp : Rect P) (W : Width d) (x : d → GaussRat) (q : ℚ) :
    P (W + q • Width.sq x).mat =
      P W.mat + q * (P (W + Width.sq x).mat - P W.mat) := by
  rw [Width.mat_add, Width.mat_smul, Width.mat_add, Width.mat_sq, hp.aff]

variable [Finite d]

private theorem constant (hp : Rect P)
    (h : ∀ (W : Width d) (x : d → GaussRat),
      P (W + Width.sq x).mat = P W.mat) (V : Matrix d d ℂ) :
    P V = P 0 := by
  have eq (X : Width d) : ∀ W : Width d, P (W + X).mat = P W.mat := by
    induction X using Width.sq_induction with
    | square x => exact fun W => h W x
    | add X Y p q =>
      intro W
      rw [← add_assoc, q, p]
    | neg X p =>
      intro W
      simpa [-Width.mat_add, -Width.mat_neg] using (p (W + -X)).symm
  exact congrFun (hp.poly.ext_mat (.const (P 0)) fun W => by simpa using eq W 0) V

theorem nonneg_ray {a b : ℂ} (h : ∀ n : ℕ, 0 ≤ a + n * b) : 0 ≤ b := by
  simp only [Complex.le_def, Complex.zero_re, Complex.zero_im, Complex.add_re,
    Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero] at *
  constructor
  · by_contra! hn
    obtain ⟨n,h'⟩ := exists_nat_gt (a.re / -b.re)
    have := (div_lt_iff₀ (neg_pos.mpr hn)).mp h'
    linarith [(h n).1]
  · have u := (h 0).2
    have v := (h 1).2
    push_cast at u v
    linarith

theorem constant_of_nonneg (hp : Rect P) (h : ∀ W : Width d, 0 ≤ P W.mat) :
    ∀ V, P V = P 0 := by
  apply hp.constant
  intro W x
  apply sub_eq_zero.mp
  refine le_antisymm (neg_nonneg.mp (nonneg_ray (a := P W.mat) (fun n => ?_)))
    (nonneg_ray (a := P W.mat) (fun n => ?_))
  · simpa only [hp.line_sq, Rat.cast_neg, Rat.cast_natCast, neg_mul, mul_neg]
      using h (W + (-(n : ℚ)) • Width.sq x)
  · simpa only [hp.line_sq, Rat.cast_natCast] using h (W + (n : ℚ) • Width.sq x)

omit [Finite d] in
theorem linear (L : Matrix d d ℂ →ₗ[ℂ] ℂ) : Rect L where
  poly := .linear L
  aff W x y t := by simp

theorem affine_of_mono (hp : Rect P)
    (h : ∀ (W : Width d) (x : d → GaussRat),
      P W.mat ≤ P (W + Width.sq x).mat) (V : Matrix d d ℂ) :
    P V = P 0 + hp.poly.diff 0 V := by
  let L := hp.poly.diff 0
  have hh := (hp.sub (linear L)).constant (fun W x => ?_) V
  · simpa [sub_eq_iff_eq_add, L] using hh
  · let y := GaussRat.toComplex ∘ x
    have hn : ∀ V : Width d, 0 ≤ dxy y y P V.mat := by
      intro V
      unfold y
      rw [dxy, ← Width.mat_sq, ← Width.mat_add]
      exact sub_nonneg.mpr (h V x)
    have e : P (W.mat + dir y y) - P W.mat = L (dir y y) := by
      rw [show L (dir y y) = _ from hp.diff 0 y y]
      exact (hp.deriv y y).constant_of_nonneg hn W.mat
    rw [Pi.sub_apply, Pi.sub_apply, Width.mat_add, Width.mat_sq, map_add]
    linear_combination e

end Rect

namespace Scalar

variable [Division] [Fintype d] [PencilExtension.{0}] {R : Arith}
variable {s : Scalar R} {A : Diagram d R.B}

namespace Family

theorem rank_constant (ha : s.Family Set.univ A) (V : Matrix d d ℂ) :
    euler brank Set.univ A V = brank (A 0) := by
  rw [ha.isRank.toRect.constant_of_nonneg]
  · rw [← Width.mat_zero, ha.isRank.eval (Set.mem_univ _)]
  · intro W
    rw [ha.isRank.eval (Set.mem_univ _)]
    exact_mod_cast brank_nonneg (A W)

theorem brank_apply (ha : s.Family Set.univ A) (W : Width d) :
    brank (A W) = brank (A 0) :=
  Complex.ofReal_injective (by rw [← ha.isRank.eval (Set.mem_univ _), ha.rank_constant])

variable [R.Coherent]

omit [Division] [PencilExtension] in
private theorem deg_bound (B : R.B) :
    ∃ c, ∀ ⦃X⦄ (f : Mor X (R.obj B)), f.Monic → R.deg X ≤ c := by
  obtain ⟨c,h⟩ := Arith.Coherent.bounded B
  refine ⟨c,fun X f hf => ?_⟩
  rw [R.deg_iso (hf.iso f.range.incl_monic f.range.range_incl.symm)]
  refine EReal.coe_le_coe_iff.mp (le_trans ?_ (h ((B : R.Bundle).fiber f.range)))
  unfold Arith.Bundle.d
  exact le_iSup₂_of_le f.range rfl le_rfl

theorem degree_mono (ha : s.Family Set.univ A) (W : Width d) (x : d → GaussRat) :
    euler bdeg Set.univ A W.mat ≤ euler bdeg Set.univ A (W + Width.sq x).mat := by
  obtain ⟨c,h⟩ := deg_bound (bip (A W) (A W))
  let P := euler bdeg Set.univ A
  refine sub_nonneg.mp (Rect.nonneg_ray (a := c - P W.mat) (fun n => ?_))
  let q : ℚ := n
  let V := W + (-q) • Width.sq x
  have r : V + q • Width.sq x = W := by simp [V, neg_smul]
  have h' : P V.mat ≤ c := by
    rw [← r] at h
    obtain ⟨_,_,_,_,hh⟩ := PencilExtension.square.{0} V x q (by unfold q; positivity)
    have short := hh ha.effective ha.pencil (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
    unfold P
    rw [ha.isDegree.eval (Set.mem_univ _)]
    exact_mod_cast (show bdeg (A V) ≤ c from h _ short.monic)
  convert sub_nonneg.mpr h' using 1
  unfold P V q
  rw [ha.isDegree.toRect.line_sq, Rat.cast_neg, Rat.cast_natCast]
  ring

theorem degree_affine (ha : s.Family Set.univ A) (V : Matrix d d ℂ) :
    euler bdeg Set.univ A V =
      bdeg (A 0) + ha.isDegree.poly.diff 0 V := by
  rw [ha.isDegree.toRect.affine_of_mono ha.degree_mono]
  congr 1
  rw [← Width.mat_zero, ha.isDegree.eval (Set.mem_univ _)]

theorem gram_nonneg (ha : s.Family Set.univ A) (x : d → ℂ) : 0 ≤ gram A x x := by
  unfold gram
  apply div_nonneg _ (by exact_mod_cast brank_nonneg (A 0))
  unfold dxy
  refine GaussRat.denseRange_row.induction_on x ?_ (fun y => ?_)
  · exact isClosed_le continuous_const
      ((ha.isDegree.poly.continuous.comp (by fun_prop)).sub continuous_const)
  · rw [← Width.mat_sq, ← Width.mat_zero, ← Width.mat_add]
    exact sub_nonneg.mpr (ha.degree_mono 0 y)

end Family

namespace Horizontal

variable (ha : s.Horizontal A) (hs : s.Valid)
variable (x y z : d → ℂ)
include ha hs

theorem rank (W : Width d) : brank (A W) = brank (A 0) :=
  (ha.family hs).brank_apply W

theorem pos_every (W : Width d) : 0 < brank (A W) := by rw [ha.rank hs]; exact ha.pos

omit hs [PencilExtension] in
theorem ne : (brank (A 0) : ℂ) ≠ 0 := by exact_mod_cast ha.pos.ne'

theorem conj_gram : conj (gram A x y) = gram A y x := by
  rw [gram, gram, map_div₀, ((ha.family hs).isDegree.real Upper.univ).conj_dxy (star_zero _),
    Complex.conj_ofReal]

theorem gram_add_left : gram A (x + y) z = gram A x z + gram A y z := by
  simp only [gram, (ha.family hs).isDegree.toRect.dxy_add_left, Pi.add_apply, add_div]

theorem gram_add_right : gram A x (y + z) = gram A x y + gram A x z := by
  simp only [gram, (ha.family hs).isDegree.toRect.dxy_add_right, Pi.add_apply, add_div]

theorem gram_smul_left (c : ℂ) : gram A (c • x) y = c * gram A x y := by
  simp only [gram, (ha.family hs).isDegree.toRect.dxy_smul_left, Pi.smul_apply,
    smul_eq_mul, mul_div_assoc]

theorem gram_smul_right (c : ℂ) : gram A x (c • y) = conj c * gram A x y := by
  simp only [gram, (ha.family hs).isDegree.toRect.dxy_smul_right, Pi.smul_apply,
    smul_eq_mul, mul_div_assoc]

theorem gram_diag (x : d → GaussRat) :
    gram A (GaussRat.toComplex ∘ x) (GaussRat.toComplex ∘ x) =
      ((bdeg (A (Width.sq x)) - bdeg (A 0)) / brank (A 0) : ℝ) := by
  push_cast
  rw [gram, dxy, zero_add, ← Width.mat_sq, (ha.family hs).isDegree.eval (Set.mem_univ _)]
  congr 2
  rw [← Width.mat_zero, (ha.family hs).isDegree.eval (Set.mem_univ _)]

variable [R.Coherent]

theorem gram_nonneg : 0 ≤ gram A x x := (ha.family hs).gram_nonneg x

theorem dxy_eq (W : Matrix d d ℂ) :
    dxy x y (euler bdeg Set.univ A) W = brank (A 0) * gram A x y := by
  rw [gram, mul_div_cancel₀ _ ha.ne,
    ← (ha.family hs).isDegree.toRect.diff 0, dxy, (ha.family hs).degree_affine,
    (ha.family hs).degree_affine W, map_add]
  ring

end Horizontal
end Scalar
end OAI.NumberTheory.Langlands.ED
