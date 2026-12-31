module

public import OAI.NumberTheory.Langlands.ED.Scalar.AmbientSkew
public import OAI.NumberTheory.Langlands.ED.AnomalyBasic

/-!
# External pairing compatibility for the skew form

Parallel to `Pairing` (using second variable).
-/

public section

namespace OAI.NumberTheory.Langlands.ED.Scalar.Horizontal

open ArithmeticIntersections

variable [Division] [Division.Laws] [PencilExtension.{0}]
variable {R : Arith}
variable {d e : Type} [Fintype d] [Fintype e]
variable {s : Scalar R} {A : Diagram d R.B} {B : Diagram e R.B}
variable (ha : s.Horizontal A) (hs : s.Valid)
include ha hs

theorem homega_add_right (x y z : d → ℂ) :
    s.homega A x (y + z) = s.homega A x y + s.homega A x z := by
  rw [ha.homega_swap hs x y, ha.homega_swap hs x z, ha.homega_swap hs,
    ha.homega_add hs, neg_add]

theorem homega_smul_right (x y : d → ℂ) (k : ℂ) :
    s.homega A x (k • y) = k * s.homega A x y := by
  rw [ha.homega_swap hs x y, ha.homega_swap hs, ha.homega_smul hs, mul_neg]

theorem homega_sub_right (x y z : d → ℂ) :
    s.homega A x (y - z) = s.homega A x y - s.homega A x z :=
  eq_sub_iff_add_eq.mpr <| by rw [← ha.homega_add_right hs, sub_add_cancel]

theorem homega_sub (x y z : d → ℂ) :
    s.homega A (x - y) z = s.homega A x z - s.homega A y z :=
  eq_sub_iff_add_eq.mpr <| by rw [← ha.homega_add hs, sub_add_cancel]

variable (hb : s.Horizontal B)
include hb

theorem skewPair_eq {X} (h : s.Product A B X) (x : d → ℂ) (y : e → ℂ) :
    s.skewPair A B x y = s.homega X (leftRow x) (rightRow y) := by
  have i := (ha.product_cross hs hb).unique h hs.effective .univ .univ
  rw [joint_univ] at i
  simpa using! (ha.cross hs hb).homega_compare hs (ha.product hb h) i.compare
    (leftRow x) (rightRow y)

theorem skewPair_swap (x : d → ℂ) (y : e → ℂ) :
    s.skewPair A B x y = -s.skewPair B A y x := by
  have h := (ha.product_cross hs hb).swap (hb.product_cross hs ha) hs.effective .univ .univ
  rw [joint_univ, joint_univ] at h
  rw [ha.skewPair_eq hs hb (ha.product_cross hs hb), (ha.cross hs hb).homega_swap hs,
    (ha.cross hs hb).homega_compare hs (hb.cross hs ha) h, rowAct_mark_right, rowAct_mark_left,
    show (@Sum.swap d e) ∘ Sum.inr = Sum.inl from rfl,
    show (@Sum.swap d e) ∘ Sum.inl = Sum.inr from rfl, rowAct_inl, rowAct_inr]
  rfl

theorem skewPair_add_right (x : d → ℂ) (y z : e → ℂ) :
    s.skewPair A B x (y + z) = s.skewPair A B x y + s.skewPair A B x z := by
  rw [ha.skewPair_eq hs hb (ha.product_cross hs hb), rightRow_add]
  exact (ha.cross hs hb).homega_add_right hs ..

theorem skewPair_smul_right (x : d → ℂ) (y : e → ℂ) (k : ℂ) :
    s.skewPair A B x (k • y) = k * s.skewPair A B x y := by
  rw [ha.skewPair_eq hs hb (ha.product_cross hs hb), rightRow_smul]
  exact (ha.cross hs hb).homega_smul_right hs ..

theorem skewPair_sub_right (x : d → ℂ) (y z : e → ℂ) :
    s.skewPair A B x (y - z) = s.skewPair A B x y - s.skewPair A B x z :=
  eq_sub_iff_add_eq.mpr <| by rw [← ha.skewPair_add_right hs hb, sub_add_cancel]

variable {f : Type} [Fintype f] {C : Diagram f R.B}

theorem skewPair_compare (hc : s.Horizontal C)
    {L : Matrix e f GaussRat} (h : Compares Set.univ B Set.univ C L)
    (x : d → ℂ) (y : e → ℂ) :
    s.skewPair A B x y = s.skewPair A C x (rowAct L y) := by
  have k := Compares.id.box h (ha.product_cross hs hb) (ha.product_cross hs hc)
    hs.effective .univ .univ .univ .univ
  rw [joint_univ, joint_univ] at k
  rw [ha.skewPair_eq hs hb (ha.product_cross hs hb),
    (ha.cross hs hb).homega_compare hs (ha.cross hs hc) k,
    rowAct_fromBlocks_left, rowAct_fromBlocks_right, rowAct_id]
  rfl

variable [R.Coherent]

theorem skewPair_spect {Z : R.B} (hz : 0 < brank Z) (x : d → ℂ) (y : e → ℂ) :
    s.skewPair A (B.post (tRight Z)) x y = s.skewPair A B x y := by
  rw [ha.skewPair_eq hs (hb.spect hs hz)
    ((ha.product_cross hs hb).tRight hs.effective s.preservesTensor Z)]
  exact (ha.cross hs hb).homega_spect hs hz ..

variable (hc : s.Horizontal C) {X : Diagram (e ⊕ f) R.B} (h : s.Product B C X)
include hc h

theorem skewPair_left (x : d → ℂ) (y : e → ℂ) :
    s.skewPair A X x (leftRow y) = s.skewPair A B x y := by
  rw [← ha.skewPair_spect hs hb hc.pos,
    ha.skewPair_compare hs (hb.spect hs hc.pos) (hb.product hc h) (h.compare_left hc), rowAct_inl]

theorem skewPair_right (x : d → ℂ) (z : f → ℂ) :
    s.skewPair A X x (rightRow z) = s.skewPair A C x z := by
  rw [← ha.skewPair_spect hs hc hb.pos,
    ha.skewPair_compare hs (hc.spect hs hb.pos) (hb.product hc h) (h.compare_right hb), rowAct_inr]

end OAI.NumberTheory.Langlands.ED.Scalar.Horizontal
