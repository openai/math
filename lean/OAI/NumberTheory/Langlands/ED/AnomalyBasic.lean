module

public import OAI.NumberTheory.Langlands.ED.Scalar.Scale
public import OAI.NumberTheory.Langlands.ED.Pairing

/-!
# Anomaly preliminaries

* Vertical Gram.
* Naturality of the alternating forms, including compatibility when
  adjoining another horizontal family. Does not need the positivity
  or rank-one theorem.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections
open scoped ComplexConjugate ComplexOrder

variable {d e f : Type}

section Anomaly

variable {P : Matrix (d ⊕ e) (d ⊕ e) ℂ → ℂ} (x y : d → ℂ) (u v w : e → ℂ)

theorem Rect.anomaly_swap (h : Rect P) :
    anomaly P x y u v = -anomaly P x y v u := by
  rw [anomaly, anomaly, h.dxy_swap_right, Pi.neg_apply]

theorem Rect.anomaly_add (h : Rect P) :
    anomaly P x y (u + w) v = anomaly P x y u v + anomaly P x y w v := by
  unfold anomaly
  rw [rightRow_add, (h.deriv ..).dxy_add_right, Pi.add_apply, neg_add]

theorem Rect.anomaly_smul (h : Rect P) (c : ℂ) :
    anomaly P x y (c • u) v = conj c * anomaly P x y u v := by
  unfold anomaly
  rw [rightRow_smul, (h.deriv ..).dxy_smul_right, Pi.smul_apply, smul_eq_mul, mul_neg]

variable [Fintype d] [Fintype e] {Q : Matrix (d ⊕ f) (d ⊕ f) ℂ → ℂ}

theorem anomaly_compare (L : Matrix e f GaussRat)
    (h : ∀ W, P W = Q (matAct (Matrix.fromBlocks (markMatrix id) 0 0 L) W)) :
    anomaly P x y u v = anomaly Q x y (rowAct L u) (rowAct L v) := by
  rw [anomaly, dxy_matAct _ (dxy_matAct _ h _ _),
    rowAct_fromBlocks_left, rowAct_fromBlocks_left, rowAct_fromBlocks_right,
    rowAct_fromBlocks_right, rowAct_id, rowAct_id, map_zero, anomaly]

end Anomaly

variable [Division] [PencilExtension.{0}] [Fintype d] [Fintype e] {R : Arith}

namespace Scalar

variable {s : Scalar R} {D : Set (Width d)} {E : Set (Width e)}
  {A : Diagram d R.B} {B : Diagram e R.B}

namespace Vertical

variable (ha : s.Vertical D A) (hs : s.Valid)
include ha hs

variable (x y z : d → ℂ)

omit [PencilExtension] hs in
theorem dxy_eq (W : Matrix d d ℂ) :
    dxy x y (euler brank D A) W = vgram D A x y := by
  obtain ⟨L,h⟩ := ha.affine
  rw [dxy, vgram, dxy, zero_add, h (_ + _), h W, h (dir x y), map_add]
  ring

theorem vgram_add_left :
    vgram D A (x + z) y = vgram D A x y + vgram D A z y := by
  unfold vgram
  rw [(ha.family hs).isRank.toRect.dxy_add_left, Pi.add_apply]

theorem vgram_smul_left (c : ℂ) :
    vgram D A (c • x) y = c * vgram D A x y := by
  unfold vgram
  rw [(ha.family hs).isRank.toRect.dxy_smul_left, Pi.smul_apply, smul_eq_mul]

theorem conj_vgram : conj (vgram D A x y) = vgram D A y x :=
  ((ha.family hs).rank_state ha.zero).real.conj_dxy (star_zero _) ..

theorem vgram_nonneg : 0 ≤ vgram D A x x :=
  (((ha.family hs).rank_state ha.zero).deriv x).base

variable [Division.Laws]

theorem vomega_swap :
    s.vomega D A x y = -s.vomega D A y x := by
  unfold vomega
  split
  · rename_i h
    have hx := (((Classical.choice h).vertical.family hs).prod (ha.family hs)).isRank.toRect
    dsimp only
    unfold anomalyVV
    rw [hx.anomaly_swap]
    simp [neg_div]
  · simp

theorem vomega_add :
    s.vomega D A (x + z) y = s.vomega D A x y + s.vomega D A z y := by
  unfold vomega
  split
  · rename_i h
    have hx := (((Classical.choice h).vertical.family hs).prod (ha.family hs)).isRank.toRect
    dsimp only
    unfold anomalyVV
    rw [hx.anomaly_add]
    simp [add_div]
  · simp

theorem vomega_smul (k : ℂ) :
    s.vomega D A (k • x) y = k * s.vomega D A x y := by
  unfold vomega
  split
  · rename_i h
    have hx := (((Classical.choice h).vertical.family hs).prod (ha.family hs)).isRank.toRect
    dsimp only
    unfold anomalyVV
    rw [hx.anomaly_smul]
    simp; ring
  · simp

theorem vomega_compare (hb : s.Vertical E B) {L : Matrix d e GaussRat}
    (h : Compares D A E B L) (x y : d → ℂ) :
    s.vomega D A x y = s.vomega E B (rowAct L x) (rowAct L y) := by
  unfold vomega
  split
  · rename_i hc
    have f := (Classical.choice hc).vertical.family hs
    have a := ha.family hs
    have b := hb.family hs
    have k := Compares.id.box h (f.isBox a) (f.isBox b) hs.effective
      f.upper.domain a.upper.domain f.upper b.upper
    dsimp only
    unfold anomalyVV
    rw [anomaly_compare _ _ _ _ L ((f.prod a).compare_rank (f.prod b) k)]
  · rfl

end Vertical

namespace Horizontal

variable [Division.Laws] (ha : s.Horizontal A) (hs : s.Valid)
include ha hs

variable (x y z : d → ℂ)

theorem homega_swap :
    s.homega A x y = -s.homega A y x := by
  unfold homega
  split
  · rename_i h
    have hx := (((Classical.choice h).vertical.family hs).prod (ha.family hs)).isDegree.toRect
    dsimp only
    unfold anomalyVH
    rw [hx.anomaly_swap]
    simp [neg_div]
  · simp

theorem homega_add :
    s.homega A (x + z) y = s.homega A x y + s.homega A z y := by
  unfold homega
  split
  · rename_i h
    have hx := (((Classical.choice h).vertical.family hs).prod (ha.family hs)).isDegree.toRect
    dsimp only
    unfold anomalyVH
    rw [hx.anomaly_add]
    simp [add_div]
  · simp

theorem homega_smul (k : ℂ) :
    s.homega A (k • x) y = k * s.homega A x y := by
  unfold homega
  split
  · rename_i h
    have hx := (((Classical.choice h).vertical.family hs).prod (ha.family hs)).isDegree.toRect
    dsimp only
    unfold anomalyVH
    rw [hx.anomaly_smul]
    simp; ring
  · simp

theorem homega_compare (hb : s.Horizontal B) {L : Matrix d e GaussRat}
    (h : Compares Set.univ A Set.univ B L) (x y : d → ℂ) :
    s.homega A x y = s.homega B (rowAct L x) (rowAct L y) := by
  unfold homega
  split
  · rename_i hc
    have f := (Classical.choice hc).vertical.family hs
    have a := ha.family hs
    have b := hb.family hs
    have k := Compares.id.box h (f.isBox a) (f.isBox b) hs.effective
      f.upper.domain .univ f.upper .univ
    dsimp only
    unfold anomalyVH
    rw [anomaly_compare _ _ _ _ L ((f.prod a).compare_degree (f.prod b) k),
      brank_iso (h.app (Set.mem_univ (0 : Width d))).some, Width.zero_pull]
  · rfl

end Horizontal

/-! Changing the model of a product doesn't affect its polynomial. -/

namespace Family

open CategoryTheory.Langlands

variable {X : Diagram (d ⊕ e) R.B} [Division.Laws]
variable (ha : s.Family D A) (hb : s.Family E B)
  (hx : IsBox s.target (tensorBi _) D E A B X)
include ha hb hx

theorem box_rank :
    euler brank (joint D E) X = euler brank (joint D E) (s.prod D E A B) := by
  have i := hx.unique (ha.isBox hb) ha.effective ha.upper.domain hb.upper.domain
  have a := ha.box hb hx
  have b := ha.prod hb
  refine a.isRank.poly.ext_upper b.isRank.poly a.upper (fun W h => ?_)
  rw [a.isRank.eval h, b.isRank.eval h, brank_iso (i.app h).some]
theorem box_degree :
    euler bdeg (joint D E) X = euler bdeg (joint D E) (s.prod D E A B) := by
  have i := hx.unique (ha.isBox hb) ha.effective ha.upper.domain hb.upper.domain
  have a := ha.box hb hx
  have b := ha.prod hb
  refine a.isDegree.poly.ext_upper b.isDegree.poly a.upper (fun W h => ?_)
  rw [a.isDegree.eval h, b.isDegree.eval h, bdeg_iso (i.app h).some]

end Family

namespace Vertical

variable [R.Coherent] [Division.Laws]

theorem anomaly_spect (ha : s.Vertical D A) (hs : s.Valid) (hb : s.Horizontal B)
    {Z : R.B} (hZ : 0 < brank Z)
    (x y : d → ℂ) (u v : e → ℂ) :
    s.anomalyVH D A (B.post (tRight Z)) x y u v = s.anomalyVH D A B x y u v := by
  have a := ha.family hs
  have b := hb.family hs
  have t := a.prod b
  have k := (a.isBox b).tRight a.effective s.preservesTensor Z
  have zero := (a.box_scales ha.zero b (a.isBox b)).rank.anomaly_zero
    t.isRank.toRect x y u v
  rw [anomalyVH, anomalyVH,
    show brank ((B.post (tRight Z)) 0) = _ from brank_tensor (B 0) Z, Complex.ofReal_mul,
    ← a.box_degree (b.spect Z) k, t.spect_degree]
  refine (congrArg (· / _) ?_).trans (mul_div_mul_right _ _ (show (brank Z : ℂ) ≠ 0 by
    exact_mod_cast hZ.ne'))
  simp only [anomaly, dxy] at zero ⊢
  linear_combination bdeg Z * zero

end Vertical

namespace Horizontal

variable [Division.Laws] [R.Coherent] (ha : s.Horizontal A) (hs : s.Valid)
include ha hs

theorem homega_spect {Z : R.B} (hZ : 0 < brank Z) (x y : d → ℂ) :
    s.homega (A.post (tRight Z)) x y = s.homega A x y := by
  unfold homega
  split
  · rename_i h
    dsimp only
    rw [(Classical.choice h).vertical.anomaly_spect hs ha hZ]
  · rfl

variable (hb : s.Horizontal B) {X : Diagram (d ⊕ e) R.B} (h : s.Product A B X)
include hb h

theorem homega_left (x y : d → ℂ) :
    s.homega X (leftRow x) (leftRow y) = s.homega A x y := by
  rw [← ha.homega_spect hs hb.pos,
    (ha.spect hs hb.pos).homega_compare hs (ha.product hb h) (h.compare_left hb),
    rowAct_inl, rowAct_inl]

theorem homega_right (x y : e → ℂ) :
    s.homega X (rightRow x) (rightRow y) = s.homega B x y := by
  rw [← hb.homega_spect hs ha.pos,
    (hb.spect hs ha.pos).homega_compare hs (ha.product hb h) (h.compare_right ha),
    rowAct_inr, rowAct_inr]

end Horizontal

end Scalar
end OAI.NumberTheory.Langlands.ED
