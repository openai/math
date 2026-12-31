module

public import OAI.NumberTheory.Langlands.ED.AnomalyBasic
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Anomaly API (Paper 2)

The amplification tests will yield a factorization and a bound.
This file: class and derived mixed-derivative formulas.
See also the independent scaling lemma (`Scale`), and the bilinearity
and compatibility lemmas (`AnomalyBasic`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections
open scoped ComplexConjugate ComplexOrder

namespace Scalar

variable [Division] {R : Arith}

/-- Contractivity and factorization, relative to any anchor. -/
structure PositiveTests (s : Scalar R) : Prop where
  vBound {d : Type} [Fintype d] {D : Set (Width d)} {A : Diagram d R.B}
    (ha : s.Vertical D A) (x y : d → ℂ) :
    ‖s.vomega D A x y‖^2 ≤ (vgram D A x x).re * (vgram D A y y).re
  hBound {d : Type} [Fintype d] {B : Diagram d R.B}
    (hb : s.Horizontal B) (x y : d → ℂ) :
    ‖s.homega B x y‖^2 ≤ (gram B x x).re * (gram B y y).re
  vv {d e : Type} [Fintype d] [Fintype e] {D : Set (Width d)} {E : Set (Width e)}
    {A : Diagram d R.B} {B : Diagram e R.B}
    (ha : s.Vertical D A) (hb : s.Vertical E B) (x y : d → ℂ) (u v : e → ℂ) :
    s.anomalyVV D E A B x y u v = s.vomega D A x y * conj (s.vomega E B u v)
  vh {d e : Type} [Fintype d] [Fintype e] {D : Set (Width d)}
    {A : Diagram d R.B} {B : Diagram e R.B}
    (ha : s.Vertical D A) (hb : s.Horizontal B) (x y : d → ℂ) (u v : e → ℂ) :
    s.anomalyVH D A B x y u v = s.vomega D A x y * conj (s.homega B u v)

end Scalar

/-- Amplification tests theorem. -/
class AnomalyAPI [Division] : Prop where
  tests {R : Arith} [R.Coherent] {s : Scalar R} : s.Valid → s.PositiveTests

variable {d e : Type} [Fintype d] [Fintype e]

/-- Splitting of a polynomial as product on block-widths. -/
def PolySplit (P : Matrix d d ℂ → ℂ) (Q : Matrix e e ℂ → ℂ)
    (S : Matrix (d ⊕ e) (d ⊕ e) ℂ → ℂ) : Prop :=
  ∀ W V, S (sumMat W V) = P W * Q V

namespace PolySplit

variable {P : Matrix d d ℂ → ℂ} {Q : Matrix e e ℂ → ℂ}
  {S : Matrix (d ⊕ e) (d ⊕ e) ℂ → ℂ} (h : PolySplit P Q S)
include h

omit [Fintype d] [Fintype e] in
theorem zero : S 0 = P 0 * Q 0 := by simpa using h 0 0

omit [Fintype e] in
theorem left (x y : d → ℂ) :
    PolySplit (dxy x y P) Q (dxy (leftRow x) (leftRow y) S) := by
  intro W V
  rw [dxy, dir_left, ← sumMat_add, add_zero, h, h, dxy, sub_mul]

omit [Fintype d] in
theorem right (u v : e → ℂ) :
    PolySplit P (dxy u v Q) (dxy (rightRow u) (rightRow v) S) := by
  intro W V
  rw [dxy, dir_right, ← sumMat_add, add_zero, h, h, dxy, mul_sub]

end PolySplit

omit [Fintype d] in
theorem Poly.quadratic_hess {P : Matrix d d ℂ → ℂ} (hp : Poly P)
    (h : ∀ W, (pathPoly (fun z => P (z • W))).natDegree ≤ 2)
    (x y u v : d → ℂ) (W : Matrix d d ℂ) :
    dxy x y (dxy u v P) W = dxy x y (dxy u v P) 0 := by
  let X := dir x y
  let Y := dir u v
  have eq V : dxy x y (dxy u v P) V = (hp.hess 0 X Y + hp.hess 0 Y X) / 2 := by
    rw [dxy, dxy, dxy,
      hp.quadratic_expansion (h (_ + _ + _)), hp.quadratic_expansion (h (V + X)),
      hp.quadratic_expansion (h (V + Y)), hp.quadratic_expansion (h V)]
    unfold X Y
    simp only [map_add, LinearMap.add_apply]
    ring
  exact (eq W).trans (eq 0).symm

variable [Division] [PencilExtension.{0}] {R : Arith} {s : Scalar R}
variable {D : Set (Width d)} {E : Set (Width e)}
  {A : Diagram d R.B} {B : Diagram e R.B} {X : Diagram (d ⊕ e) R.B}

namespace Scalar.Vertical

open CategoryTheory.Langlands

variable (ha : s.Vertical D A) (hs : s.Valid)
include ha hs

section Tape

variable (hb : s.Vertical E B) (hx : IsBox s.target (tensorBi _) D E A B X)
include hb hx

/-- Full product rank polynomial quadratic in *all* entries together. -/
theorem vv_quadratic :
    ∀ W, (pathPoly (fun z => euler brank (joint D E) X (z • W))).natDegree ≤ 2 := by
  classical
  have a := ha.family hs
  have b := hb.family hs
  obtain ⟨L,h⟩ := ha.affine
  obtain ⟨M,k⟩ := hb.affine
  have t := (a.box b hx).rank_state (zero_mem_joint ha.zero hb.zero)
  let I := (1 : Width d).mat
  let J := (1 : Width e).mat
  let r := euler brank D A 0
  let s' := euler brank E B 0
  apply t.radial_growth (Width.positive_one.sum Width.positive_one)
  apply pathPoly_quadratic (a := r * s') (b := L I * s' + r * M J) (c := L I * M J)
  intro z
  have eq : z • sumMat I J = sumMat (z • I) (z • J) := by
    ext i j; cases i <;> cases j <;> simp [sumMat]
  rw [mat_sum, eq, a.split_rank b hx, h (_ • _), k (_ • _)]
  simp only [r, s', map_smul, smul_eq_mul]
  ring

variable (x y : d → ℂ) (u v : e → ℂ)

theorem vv_dxy_cross (W : Matrix (d ⊕ e) (d ⊕ e) ℂ) :
    dxy (leftRow x) (rightRow u) (dxy (rightRow v) (leftRow y)
      (euler brank (joint D E) X)) W =
      -(vgram D A x y * vgram E B v u) := by
  have a := ha.family hs
  have b := hb.family hs
  have t := (a.box b hx).isRank.toRect
  rw [t.poly.quadratic_hess (ha.vv_quadratic hs hb hx), t.dxy_swap_right, Pi.neg_apply]
  exact congrArg Neg.neg ((PolySplit.right (a.split_rank b hx) v u).left x y).zero

variable [R.Coherent] [Division.Laws] [AnomalyAPI]

theorem vv_dxy (W : Matrix (d ⊕ e) (d ⊕ e) ℂ) :
    dxy (leftRow x) (rightRow u) (dxy (leftRow y) (rightRow v)
      (euler brank (joint D E) X)) W =
      -(s.vomega D A x y * conj (s.vomega E B u v)) := by
  have a := ha.family hs
  have b := hb.family hs
  have t := (a.box b hx).isRank.toRect
  rw [t.poly.quadratic_hess (ha.vv_quadratic hs hb hx), a.box_rank b hx,
    ← (AnomalyAPI.tests hs).vv ha hb, Scalar.anomalyVV, anomaly, neg_neg]

end Tape

variable (hb : s.Horizontal B) (hx : IsBox s.target (tensorBi _) D Set.univ A B X)
include hb hx
variable (x y : d → ℂ) (u v : e → ℂ)

theorem vh_dxy_cross :
    dxy (leftRow x) (rightRow u) (dxy (rightRow v) (leftRow y)
      (euler bdeg (joint D Set.univ) X)) 0 =
      -(brank (B 0) * (vgram D A x y * gram B v u)) := by
  have a := ha.family hs
  have b := hb.family hs
  have t := (a.box b hx).isDegree.toRect
  rw [t.dxy_swap_right, Pi.neg_apply, gram, mul_left_comm, mul_div_cancel₀ _ hb.ne]
  rw [dxy, dxy, dxy, dir_left, dir_right, ← sumMat_zero (d := d) (e := e)]
  simp only [← sumMat_add, add_zero, a.split_degree b hx, b.rank_constant, vgram, dxy]
  ring

variable [R.Coherent] [Division.Laws] [AnomalyAPI]

theorem vh_dxy :
    dxy (leftRow x) (rightRow u) (dxy (leftRow y) (rightRow v)
      (euler bdeg (joint D Set.univ) X)) 0 =
      -(brank (B 0) * (s.vomega D A x y * conj (s.homega B u v))) := by
  rw [(ha.family hs).box_degree (hb.family hs) hx, ← (AnomalyAPI.tests hs).vh ha hb,
    Scalar.anomalyVH, mul_div_cancel₀ _ hb.ne, anomaly, neg_neg]

end Scalar.Vertical
end OAI.NumberTheory.Langlands.ED
