module

public import OAI.NumberTheory.Langlands.ED.Horizontal

/-!
# External pairing

The internal Gram form is preserved under substitutions and adjoining
spectators. Consequently so is the external pairing against any fixed
mark. In particular we can add marks by going to a product.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections
open scoped Ac ComplexConjugate ComplexOrder

variable [Division] {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable {R : Arith}

theorem Diagram.IsoOn.compare [Division.Laws]
    {C : Ac} {D : Set (Width d)} {A B : Diagram d C} (h : A.IsoOn B D) :
    Compares D A D B (markMatrix id) := by
  have e : Compares D B D B (markMatrix id) := Compares.id
  exact ⟨e.mem, h.trans e.iso⟩

namespace Scalar

open CategoryTheory.Langlands

/-- All-width product condition. -/
abbrev Product (s : Scalar R) (A : Diagram d R.B) (B : Diagram e R.B)
    (X : Diagram (d ⊕ e) R.B) : Prop :=
  IsBox s.target (tensorBi R.B) Set.univ Set.univ A B X

/-- All-width product. -/
abbrev cross (s : Scalar R) (A : Diagram d R.B) (B : Diagram e R.B) :=
  ED.cross s.target A B

variable {s : Scalar R} {A : Diagram d R.B} {B : Diagram e R.B}

namespace Family

variable {D : Set (Width d)}

theorem spect (ha : s.Family D A) (Z : R.B) : s.Family D (A.post (tRight Z)) where
  valid := ha.valid
  upper := ha.upper
  pencil := ha.pencil.post ha.effective (s.preservesTensor.right Z)

variable [PencilExtension.{0}]

theorem spect_rank (ha : s.Family D A) (Z : R.B) :
    euler brank D (A.post (tRight Z)) = fun W => euler brank D A W * brank Z := by
  apply (ha.spect Z).isRank.eq_of_eval ha.upper (ha.isRank.poly.mul (.const _))
  intro W hw
  change _ = (brank (A W ⊗ₒ Z) : ℂ)
  rw [ha.isRank.eval hw, brank_tensor]
  push_cast; rfl

theorem spect_degree (ha : s.Family D A) (Z : R.B) :
    euler bdeg D (A.post (tRight Z)) = fun W =>
      euler brank D A W * bdeg Z + euler bdeg D A W * brank Z := by
  apply (ha.spect Z).isDegree.eq_of_eval ha.upper
    (.add (ha.isRank.poly.mul (.const _)) (ha.isDegree.poly.mul (.const _)))
  intro W hw
  change _ = (bdeg (A W ⊗ₒ Z) : ℂ)
  rw [ha.isRank.eval hw, ha.isDegree.eval hw, bdeg_tensor]
  push_cast; rfl

end Family

variable {X : Diagram (d ⊕ e) R.B}

theorem Product.rank_zero (h : s.Product A B X) : brank (X 0) = brank (A 0) * brank (B 0) :=
  (brank_iso (h.splitting.isoAt (Set.mem_univ _) (Set.mem_univ _) Width.sum_zero_zero.symm)).trans
    (brank_tensor ..)

namespace Horizontal

variable (ha : s.Horizontal A)
include ha

theorem product (hb : s.Horizontal B) (h : s.Product A B X) : s.Horizontal X where
  pencil := by simpa only [joint_univ] using h.pencil
  pos := h.rank_zero.symm ▸ mul_pos ha.pos hb.pos

variable (hs : s.Valid)
include hs

theorem spect {Z : R.B} (hz : 0 < brank Z) : s.Horizontal (A.post (tRight Z)) where
  pencil := ((ha.family hs).spect Z).pencil
  pos := by
    change 0 < brank (A 0 ⊗ₒ Z)
    rw [brank_tensor]
    exact mul_pos ha.pos hz

variable [PencilExtension.{0}]

theorem gram_spect {Z : R.B} (hz : 0 < brank Z) (x y : d → ℂ) :
    gram (A.post (tRight Z)) x y = gram A x y := by
  have a := ha.family hs
  rw [gram, gram, a.spect_degree, dxy, dxy, a.rank_constant, a.rank_constant,
    show brank ((A.post (tRight Z)) 0) = _ from brank_tensor (A 0) Z]
  rw [Complex.ofReal_mul, add_sub_add_left_eq_sub, ← sub_mul]
  exact mul_div_mul_right _ _ (by exact_mod_cast hz.ne')

theorem subst (L : Matrix e d GaussRat) : s.Horizontal (A.subst L) where
  pencil := PencilExtension.subst hs.effective ha.pencil .univ (fun _ _ => Set.mem_univ _)
  pos := by
    change 0 < brank (A ((0 : Width e).pull L))
    rw [Width.zero_pull]
    exact ha.pos

theorem gram_compare (hb : s.Horizontal B)
    {L : Matrix d e GaussRat} (h : Compares Set.univ A Set.univ B L)
    (x y : d → ℂ) :
    gram A x y = gram B (rowAct L x) (rowAct L y) := by
  rw [gram, gram,
    dxy_matAct _ ((ha.family hs).compare_degree (hb.family hs) h), map_zero,
    brank_iso (h.app (Set.mem_univ (0 : Width d))).some, Width.zero_pull]

variable [Division.Laws]

theorem product_cross (hb : s.Horizontal B) : s.Product A B (s.cross A B) :=
  (ha.family hs).isBox (hb.family hs)

theorem cross (hb : s.Horizontal B) : s.Horizontal (s.cross A B) :=
  ha.product hb (ha.product_cross hs hb)

variable (hb : s.Horizontal B)
include hb

theorem pair_eq (h : s.Product A B X) (x : d → ℂ) (y : e → ℂ) :
    s.pair A B x y = gram X (leftRow x) (rightRow y) := by
  have i := (ha.product_cross hs hb).unique h hs.effective .univ .univ
  rw [joint_univ] at i
  simpa using! (ha.cross hs hb).gram_compare hs (ha.product hb h) i.compare
    (leftRow x) (rightRow y)

theorem pair_conj (x : d → ℂ) (y : e → ℂ) :
    conj (s.pair A B x y) = s.pair B A y x := by
  have h := (ha.product_cross hs hb).swap (hb.product_cross hs ha) hs.effective .univ .univ
  rw [joint_univ, joint_univ] at h
  rw [ha.pair_eq hs hb (ha.product_cross hs hb), (ha.cross hs hb).conj_gram hs,
    (ha.cross hs hb).gram_compare hs (hb.cross hs ha) h, rowAct_mark_right, rowAct_mark_left,
    show (@Sum.swap d e) ∘ Sum.inr = Sum.inl from rfl,
    show (@Sum.swap d e) ∘ Sum.inl = Sum.inr from rfl, rowAct_inl, rowAct_inr]
  rfl

theorem pair_add (x y : d → ℂ) (z : e → ℂ) :
    s.pair A B (x + y) z = s.pair A B x z + s.pair A B y z := by
  rw [ha.pair_eq hs hb (ha.product_cross hs hb), leftRow_add]
  exact (ha.cross hs hb).gram_add_left hs ..

theorem pair_smul (x : d → ℂ) (z : e → ℂ) (c : ℂ) :
    s.pair A B (c • x) z = c * s.pair A B x z := by
  rw [ha.pair_eq hs hb (ha.product_cross hs hb), leftRow_smul]
  exact (ha.cross hs hb).gram_smul_left hs ..

variable {C : Diagram f R.B}

theorem pair_compare (hc : s.Horizontal C)
    {L : Matrix d f GaussRat} (h : Compares Set.univ A Set.univ C L)
    (x : d → ℂ) (y : e → ℂ) :
    s.pair A B x y = s.pair C B (rowAct L x) y := by
  have k := h.box Compares.id (ha.product_cross hs hb) (hc.product_cross hs hb)
    hs.effective .univ .univ .univ .univ
  rw [joint_univ, joint_univ] at k
  rw [ha.pair_eq hs hb (ha.product_cross hs hb),
    (ha.cross hs hb).gram_compare hs (hc.cross hs hb) k,
    rowAct_fromBlocks_left, rowAct_fromBlocks_right, rowAct_id]
  rfl

theorem pair_spect {Z : R.B} (hz : 0 < brank Z) (x : d → ℂ) (y : e → ℂ) :
    s.pair (A.post (tRight Z)) B x y = s.pair A B x y := by
  rw [← hb.pair_conj hs (ha.spect hs hz),
    hb.pair_eq hs (ha.spect hs hz)
      ((hb.product_cross hs ha).tRight hs.effective s.preservesTensor Z),
    (hb.cross hs ha).gram_spect hs hz]
  exact hb.pair_conj hs ha ..

end Horizontal

variable [Division.Laws]

theorem Product.compare_left (h : s.Product A B X) (hb : s.Horizontal B) :
    Compares Set.univ (A.post (tRight (B 0))) Set.univ X (markMatrix Sum.inl) := by
  simpa only [joint_univ] using h.left hb.pencil (Set.mem_univ _)

theorem Product.compare_right (h : s.Product A B X) (ha : s.Horizontal A) :
    Compares Set.univ (B.post (tRight (A 0))) Set.univ X (markMatrix Sum.inr) := by
  have k := h.right ha.pencil (Set.mem_univ _)
  rw [joint_univ] at k
  exact ⟨k.mem, (B.iso_braid _ _).symm.trans k.iso⟩

namespace Horizontal

variable [PencilExtension.{0}] (ha : s.Horizontal A) (hs : s.Valid) (hb : s.Horizontal B)
variable (h : s.Product A B X)
include ha hs hb h

theorem gram_left (x y : d → ℂ) : gram X (leftRow x) (leftRow y) = gram A x y := by
  rw [← ha.gram_spect hs hb.pos,
    (ha.spect hs hb.pos).gram_compare hs (ha.product hb h) (h.compare_left hb),
    rowAct_inl, rowAct_inl]

theorem gram_right (x y : e → ℂ) : gram X (rightRow x) (rightRow y) = gram B x y := by
  rw [← hb.gram_spect hs ha.pos,
    (hb.spect hs ha.pos).gram_compare hs (ha.product hb h) (h.compare_right ha),
    rowAct_inr, rowAct_inr]

variable {C : Diagram f R.B}
theorem pair_left (hc : s.Horizontal C) (x : d → ℂ) (z : f → ℂ) :
    s.pair X C (leftRow x) z = s.pair A C x z := by
  rw [← ha.pair_spect hs hc hb.pos,
    (ha.spect hs hb.pos).pair_compare hs hc (ha.product hb h) (h.compare_left hb), rowAct_inl]

theorem pair_right (hc : s.Horizontal C) (y : e → ℂ) (z : f → ℂ) :
    s.pair X C (rightRow y) z = s.pair B C y z := by
  rw [← hb.pair_spect hs hc ha.pos,
    (hb.spect hs ha.pos).pair_compare hs hc (ha.product hb h) (h.compare_right ha), rowAct_inr]

theorem pair_sum (hc : s.Horizontal C) (x : d → ℂ) (y : e → ℂ) (z : f → ℂ) :
    s.pair X C (leftRow x + rightRow y) z = s.pair A C x z + s.pair B C y z := by
  rw [(ha.product hb h).pair_add hs hc, ha.pair_left hs hb h hc, ha.pair_right hs hb h hc]

end Horizontal
end Scalar
end OAI.NumberTheory.Langlands.ED
