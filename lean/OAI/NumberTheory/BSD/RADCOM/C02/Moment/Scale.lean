module
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Glue
import OAI.NumberTheory.BSD.RADCOM.C02.PP.TileBasic
import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Stack

/-!
# Algebra of scale pairings

From the raw pairing properties at one scale derive

* PP rank;
* increasing differences and diminishing marginal returns;
* desk axioms;
* Q identities.

Part of the Glue (paired-desk realization) proof.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Moment

open PP OAI.NumberTheory.HeckeWeil.G Layout
open scoped ENNReal

variable {ι : Type 1} {τ : Type} {X Y : Tile ι τ}
variable {A B : Rows ι} {L : Layout τ}

namespace Scale

lemma Orth.symm {x : X A L} {y : Y A L} (h : Orth x y) : Orth y x := by
  obtain ⟨_,_,e,f,h,he,hf⟩ := h
  exact ⟨_,_,f,e,by simpa using congrArg Mat.tr h, hf, he⟩

lemma Orth.inl_inr (x : X A L) (y : Y B L) :
    Orth (A := A.sum B) (X.push .inl x) (Y.push .inr y) :=
  ⟨_,_,.inl,.inr, Mat.fst_inr, ⟨_,rfl⟩, ⟨_,rfl⟩⟩

namespace Laws
variable [Nonempty ι] {r : Scale X Y} {J} (h : r.Laws J)
include h

lemma adj' (hab : Bal A B) (f : Mat A B) (x : X B L) (y : Y A L) :
    r x (Y.push f y) = r (X.push f.tr x) y :=
  (h.adj hab.symm f.tr x y).symm

lemma rev : r.rev.Laws J where
  mono hy hx := h.mono hx hy
  lift_left y x := h.lift_right x y
  lift_right y x := h.lift_left x y
  rel f y x := h.rel f x y
  adj hab f y x := h.adj' hab f x y
  block y y' x x' ho := by
    rw [add_comm, sup_comm y, sup_comm x]
    exact h.block x' x y' y ho.symm
  diag y y' x x' ho ho' := h.diag x x' y y' ho'.symm ho.symm

lemma both (hab : Bal A B) {f g : Mat A B} (hg : g.tr ⋄ f = .id)
    (x : X A L) (y : Y A L) : r (X.push f x) (Y.push g y) = r x y := by
  rw [h.adj' hab, ← X.push_comp, hg, X.push_id]

lemma iso (e : Iso A B) (x : X A L) (y : Y A L) :
    r (X.push e.hom x) (Y.push e.inv.tr y) = r x y :=
  h.both e.bal (g := e.inv.tr) (f := e.hom) e.inv_hom x y

lemma gate (g : A.Gate B) (x : X A L) (y : Y A L) :
    r (X.push (.gate g) x) (Y.push (.gate g) y) = r x y := by
  have k := h.iso (.gate g) x y
  rw [Iso.gate_hom, Iso.gate_inv, Mat.tr_gate] at k
  exact k

lemma inl (hab : Bal A B) (x : X A L) (y : Y A L) :
    r (A := A.sum B) (X.push .inl x) (Y.push .inl y) = r x y :=
  h.both hab.left.symm (g := .inl) (f := .inl) Mat.fst_inl x y

lemma inr (hab : Bal A B) (x : X B L) (y : Y B L) :
    r (A := A.sum B) (X.push .inr x) (Y.push .inr y) = r x y :=
  h.both hab.right.symm (g := .inr) (f := .inr) Mat.snd_inr x y

lemma sum (hab : Bal A B) (x : X A L) (z : X B L) (y : Y A L) (w : Y B L) :
    r (X.sum x z) (Y.sum y w) = r x y + r z w := by
  rw [Tile.sum, Tile.sum, h.diag _ _ _ _ (Orth.inl_inr x w) (Orth.inl_inr y z).symm,
    h.inl hab, h.inr hab]

lemma stack (I : Slots) (x : I → X A L) (y : I → Y A L) :
    r (X.stack I x) (Y.stack I y) = ∑ i, r (x i) (y i) := by
  induction I using slots_induction with
  | base I e => rw [slots_base I e, X.stack_base I _ e, Y.stack_base I _ e, h.gate]
  | step I K e ih =>
    rw [slots_step I K e, X.stack_step I K _ e, Y.stack_step I K _ e, h.gate,
      h.sum (bal_array K A), ih]

lemma triangular (hab : Bal A B) (x : X A L) (z : X (A.sum B) L)
    (y : Y A L) (w : Y B L) :
    r x y + r (X.push .snd z) w ≤ r (X.push .inl x ⊔ z) (Y.sum y w) := by
  have H := h.block _ z (Y.push .inl y) _ (Orth.inl_inr x w)
  rw [h.inl hab, h.adj' hab.right.symm] at H
  exact H

lemma isRank : IsRank X J r.rank where
  mono hx := h.mono hx le_rfl
  push hab f x := (h.adj hab f x _).trans_le (h.mono le_rfl (Y.push_o _ _))
  rel g x := by unfold rank; rw [← Y.rel_o _ g, h.rel]
  lift x t := h.lift_left x _ t
  sum hab x y := by unfold rank; rw [← Y.sum_o, h.sum hab]
  triangular hab x y := by unfold rank; rw [← Y.sum_o]; exact h.triangular hab x y _ _

/-! ### Increasing differences -/

private lemma folded (a b : X A L) (y : Y A L) :
    r (X.sum a b) (Y.push (Mat.inl + Mat.inr) y) = r (a ⊔ b) y := by
  rw [h.adj' (Bal.refl A).left.symm, Mat.tr_add]
  change r (X.push (Mat.fst + Mat.snd) _) _ = _
  simp [X.push_sum, X.push_id]

lemma sub_left (a b : X A L) (y : Y A L) : r (a ⊔ b) y ≤ r a y + r b y := by
  rw [← h.folded, ← h.sum .rfl]
  exact h.mono le_rfl (Y.push_add _ _ _)

/-- Folding while peeling a term using off-diagonal orthogonality. -/
lemma exchange {a b x : X A L} {u v y : Y A L}
    (ha : x ≤ a) (hb : x ≤ b) (hu : y ≤ u) (hv : y ≤ v) :
    r x v + r (a ⊔ b) y ≤ r a u + r b v := by
  -- Fold along the diagonal, peel x on the anti-diagonal.
  let e : Mat A (A.sum A) := Mat.pair ((-1 : ℚ) • .id) .id
  let f : Mat A (A.sum A) := Mat.inl + Mat.inr
  have hre : Mat.snd ⋄ e = .id := Mat.snd_pair ..
  have hfe : f.tr ⋄ e = 0 := by
    change (Mat.fst + Mat.snd) ⋄ e = 0
    rw [Mat.add_comp, hre, Mat.fst_pair, neg_one_smul, neg_add_cancel]
  have hx : X.push e x ≤ X.sum a b :=
    (X.push_pair_le _ _ _).trans <|
      X.sum_mono ((X.push_scalar (-1) _).trans ha) ((X.push_id _).trans_le hb)
  have hy : Y.push f y ≤ Y.sum u v :=
    (Y.push_add _ _ _).trans (Y.sum_mono hu hv)
  have ho : Orth (Y.push f y) (X.push e x) :=
    ⟨_,_,f,e,hfe, ⟨_,rfl⟩, ⟨_,rfl⟩⟩
  rw [← h.both (Bal.refl A).left.symm (f := e) (g := .inr) hre x v, ← h.folded,
    ← h.sum .rfl a b]
  exact (h.block _ _ _ _ ho.symm).trans
    (h.mono (sup_le hx le_rfl) (sup_le le_sup_right hy))

lemma dim_left {x x' : X A L} (hx : x ≤ x') (a : X A L) (y : Y A L) :
    r (x' ⊔ a) y + r x y ≤ r (x ⊔ a) y + r x' y := by
  have k := h.exchange (b := x ⊔ a) (y := y) hx le_sup_left le_rfl le_rfl
  rw [← sup_assoc, sup_eq_left.mpr hx] at k
  rw [add_comm, add_comm (r (x ⊔ a) y)]; exact k

lemma super {x x' : X A L} {y y' : Y A L} (hx : x ≤ x') (hy : y ≤ y') :
    r x y' + r x' y ≤ r x y + r x' y' := by
  simpa only [sup_eq_right.mpr hx] using h.exchange le_rfl hx le_rfl hy

end Scale.Laws

/-! ### Desk laws -/
namespace Glue

variable [Nonempty ι] {D : Glue X Y}

/-- Mass in the extended nonnegative reals. -/
@[expose] def μ (A : Rows ι) : ℝ≥0∞ := ENNReal.ofReal (mass A)

lemma μ_ne (A : Rows ι) : μ A ≠ 0 := (ENNReal.ofReal_pos.mpr (mass_pos A)).ne'
lemma μ_finite (A : Rows ι) : μ A ≠ ⊤ := ENNReal.ofReal_ne_top

lemma μ_sum (A B : Rows ι) : μ (A.sum B) = μ A + μ B := by
  unfold μ; rw [mass_sum, ENNReal.ofReal_add (mass_pos _).le (mass_pos _).le]

lemma μ_real (A : Rows ι) : (μ A).toReal = mass A := ENNReal.toReal_ofReal (mass_pos A).le

lemma μ_eq_cancel (A : Rows ι) {a b} (h : μ A * a = μ A * b) : a = b :=
  (ENNReal.mul_right_inj (μ_ne A) (μ_finite A)).mp h

lemma μ_le_cancel (A : Rows ι) {a b} (h : μ A * a ≤ μ A * b) : a ≤ b :=
  (ENNReal.mul_le_mul_iff_right (μ_ne A) (μ_finite A)).mp h

lemma scale_eq (D : Glue X Y) (J) (x : X A L) (y : Y A L) :
    D.scale J x y = μ A * (D.desk A L).Q x y J := rfl

namespace Laws
variable {J : ℝ} (h : D.Laws)
include h

lemma rev : D.rev.Laws where
  scale hJ := (h.scale hJ).rev
  origin hJ := h.origin hJ
  anti hJ hJJ' := h.anti hJ hJJ'
  half hJ x y := (h.half hJ y x).trans_eq (max_comm ..)
  ten hJ _ _ _ _ hx hy := h.ten hJ hx hy

lemma desk (A : Rows ι) (L : Layout τ) : (D.desk A L).Laws where
  origin hJ := h.origin hJ A L
  anti hJ := h.anti hJ
  half hJ := h.half hJ
  lift_left hJ x y s := by
    apply μ_eq_cancel A; rw [mul_left_comm (μ A)]
    exact (h.scale hJ).lift_left x y s
  lift_right hJ x y s := by
    apply μ_eq_cancel A; rw [mul_left_comm (μ A)]
    exact (h.scale hJ).lift_right x y s
  mono hJ _ _ _ _ hx hy := μ_le_cancel A ((h.scale hJ).mono hx hy)
  sub_left hJ x a y := by
    apply μ_le_cancel A; rw [mul_add]; exact (h.scale hJ).sub_left x a y
  sub_right hJ x y b := by
    apply μ_le_cancel A; rw [mul_add]; exact (h.scale hJ).rev.sub_left y b x
  dim_left hJ _ _ hx a y := by
    apply μ_le_cancel A; rw [mul_add, mul_add]; exact (h.scale hJ).dim_left hx a y
  dim_right hJ x _ _ hy b := by
    apply μ_le_cancel A; rw [mul_add, mul_add]; exact (h.scale hJ).rev.dim_left hy b x
  super hJ _ _ _ _ hx hy := by
    apply μ_le_cancel A; rw [mul_add, mul_add]; exact (h.scale hJ).super hx hy

lemma Q_iso (hJ : 0 < J) (e : Iso A B) (x : X A L) (y : Y A L) :
    (D.desk B L).Q (X.push e.hom x) (Y.push e.inv.tr y) J = (D.desk A L).Q x y J := by
  apply μ_eq_cancel B
  rw [← scale_eq, show μ B = μ A by unfold μ; rw [e.mass_eq]]
  exact (h.scale hJ).iso e x y

lemma Q_gate (hJ : 0 < J) (g : A.Gate B) (x : X A L) (y : Y A L) :
    (D.desk B L).Q (X.push (.gate g) x) (Y.push (.gate g) y) J =
      (D.desk A L).Q x y J := by
  have k := h.Q_iso hJ (.gate g) x y
  rw [Iso.gate_hom, Iso.gate_inv, Mat.tr_gate] at k
  exact k

lemma Q_rel (hJ : 0 < J) {M} (g : Hom L M) (x : X A L) (y : Y A L) :
    (D.desk _ _).Q (X.rel g x) (Y.rel g y) J = (D.desk A L).Q x y J :=
  μ_eq_cancel A ((h.scale hJ).rel g x y)

lemma Q_sum (hJ : 0 < J) (hab : Bal A B)
    (x : X A L) (z : X B L) (y : Y A L) (w : Y B L) :
    μ (A.sum B) * (D.desk _ _).Q (X.sum x z) (Y.sum y w) J =
      μ A * (D.desk _ _).Q x y J + μ B * (D.desk _ _).Q z w J :=
  (h.scale hJ).sum hab x z y w

lemma Q_stack (hJ : 0 < J) (I : Slots) (x : I → X A L) (y : I → Y A L) :
    Fintype.card I * (D.desk _ _).Q (X.stack I x) (Y.stack I y) J =
      ∑ j, (D.desk A L).Q (x j) (y j) J := by
  have m : μ (arrayRows I A) = μ A * Fintype.card I := by
    unfold μ
    rw [mass_array, mul_comm, ENNReal.ofReal_mul (mass_pos A).le, ENNReal.ofReal_natCast]
  apply μ_eq_cancel A
  rw [Finset.mul_sum, ← mul_assoc, ← m]
  exact (h.scale hJ).stack I x y

end Glue.Laws
end OAI.NumberTheory.BSD.RADCOM.Moment
