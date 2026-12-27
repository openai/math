module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Full

/-!
Real matrix arrows in full order. Matrices can vary arbitrarily.
Compatible arrows descend to finite label wires.

Arrows are defined by shear invariance. For composition we probe
a shear by a block row, using frame change to multiply the
coefficients.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter _root_.Matrix Matrix

namespace BSD.Ad.Macro.Roll
open World.Pad.Deck (act_mul act_ten act_perm)
open Obj (Iso)

variable {I : Type} {e : Macro I} {J K : Span}
variable {α β γ δ : Type}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]

variable {x x' : e.Roll J α} {y y' : e.Roll J β} {z : e.Roll J γ}
variable {f g : I → Matrix β α ℝ}

lemma Arrow.congr (hf : x.Arrow f y) (h : f =ᶠ[e.filter] g) : x.Arrow g y :=
  (full_act_congr _ (h.symm.mono fun _ hi => congrArg shearMatrix hi)).trans hf

lemma Arrow.change (hf : x.Arrow f y) (hx : x.full = x'.full)
    (hy : y.full = y'.full) : x'.Arrow f y' := by
  have hxy := (ten_full_eq ..).mpr ⟨hx,hy⟩
  exact ((act_full_eq ..).mpr hxy.symm).trans (hf.trans hxy)

lemma arrow_zero (x : e.Roll J α) (y : e.Roll J β) : x.Arrow 0 y := by
  rw [Arrow, show (fun i => shearMatrix ((0 : I → Matrix β α ℝ) i)) = 1 by funext; simp,
    act_one]

lemma Arrow.add (hf : x.Arrow f y) (hg : x.Arrow g y) : x.Arrow (f+g) y := by
  refine Eq.trans ?_ (((act_full_eq _ _ (fun i => shearMatrix (f i))).mpr hg).trans hf)
  apply full_congr (Eventually.of_forall ?_)
  intro i
  simp [shearMatrix_add, act_mul]

lemma Arrow.neg (hf : x.Arrow f y) : x.Arrow (-f) y := by
  apply (act_full_eq _ _ (fun i => shearMatrix (f i))).mp
  refine Eq.trans ?_ (show _ = _ from Eq.symm hf)
  apply full_congr (Eventually.of_forall ?_)
  intro i
  rw [p_act,p_act, ← act_mul _ (by simp) (by simp), ← shearMatrix_add]
  simp [World.Pad.Deck.act_one]

lemma Arrow.sub (hf : x.Arrow f y) (hg : x.Arrow g y) : x.Arrow (f-g) y := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma arrow_sum {ι : Type*} (s : Finset ι) (v : ι → I → Matrix β α ℝ)
    (h : ∀ i ∈ s, x.Arrow (v i) y) : x.Arrow (∑ i ∈ s, v i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using arrow_zero x y
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

lemma arrow_frame {A : I → Matrix α α ℝ} {B : I → Matrix β β ℝ}
    (ha : ∀ᶠ i in e.filter, (A i).det ≠ 0)
    (hb : ∀ᶠ i in e.filter, (B i).det ≠ 0)
    (h : ∀ᶠ i in e.filter, B i * f i = g i * A i) :
    (x.act A).Arrow g (y.act B) ↔ x.Arrow f y := by
  let k := fun i => blockSum (A i) (B i)
  have hk : ((x.act A).ten (y.act B)).full = ((x.ten y).act k).full := by
    apply full_congr
    filter_upwards [ha,hb] with i ai bi
    exact (act_ten _ _ ai bi).symm
  rw [Arrow, Arrow, (act_full_eq _ _ (fun i => shearMatrix (g i))).mpr hk, hk,
    ← act_full_eq _ (x.ten y) k]
  refine eq_iff_eq_cancel_right.mpr ?_
  apply full_congr
  filter_upwards [ha,hb,h] with i ai bi hi
  simp only [p_act,k]
  have hdet : (blockSum (A i) (B i)).det ≠ 0 := by simp [ai,bi]
  rw [← act_mul _ (by simp) hdet, Rotor.shear_frame hi, act_mul _ hdet (by simp)]

lemma arrow_act_source {A : I → Matrix α α ℝ}
    (ha : ∀ᶠ i in e.filter, (A i).det ≠ 0) :
    (x.act A).Arrow f y ↔ x.Arrow (fun i => f i * A i) y := by
  conv_lhs => rw [← y.act_one]
  exact arrow_frame ha (by simp) (by simp)

lemma arrow_perm (a : α ≃ γ) (b : β ≃ δ) :
    (x.perm a).Arrow (fun i => reindex b a (f i)) (y.perm b) ↔ x.Arrow f y := by
  have hk : (x.perm a).ten (y.perm b) = (x.ten y).perm (a.sumCongr b) :=
    ext fun _ => (World.Pad.perm_sumCongr ..).symm
  rw [Arrow, Arrow, hk, ← perm_full_eq _ (x.ten y) (a.sumCongr b)]
  refine eq_iff_eq_cancel_right.mpr ?_
  congr 1
  apply ext
  intro i
  simp only [p_perm, p_act, act_perm, reindex_shearMatrix]

/-! ## Passage to label arrows -/

private lemma arrow_peek_iff {A : Strip (I × ℕ) (α ⊕ β)}
    (h : e.full.Passes A.left A.right (fun j => f j.1)) :
    (x.peek A.left).Arrow (Wire.run A.left A.right (fun j => f j.1)) (y.peek A.right) ↔
      ((x.ten y).act (fun i => shearMatrix (f i))).peek A = (x.ten y).peek A := by
  rw [h.arrow_iff (x.peek_ten y A)]
  have z := peek_act (x.ten y) (g := fun i => shearMatrix (f i)) h.shear
  exact ⟨fun k => z.eqn.symm.trans k.eqn, fun k => k ▸ z⟩

lemma Arrow.peek (hf : x.Arrow f y) {A : Strip (I × ℕ) α} {B : Strip (I × ℕ) β}
    (h : e.full.Passes A B (fun j => f j.1)) :
    (x.peek A).Arrow (Wire.run A B (fun j => f j.1)) (y.peek B) :=
  (arrow_peek_iff (A := fun j => Sum.elim (A j) (B j)) h).mpr (peek_congr hf _)

lemma Arrow.restrict (hf : x.Arrow f y) {A : Strip I α} {B : Strip I β}
    (h : e.Passes A B f) :
    (x.restrict A).Arrow (Wire.run A.outer B.outer (fun j => f j.1)) (y.restrict B) :=
  hf.peek (e.eventually_fst.mpr h)

lemma arrow_wire_iff
    (h : e.full.Passes (film I α) (film I β) (fun j => f j.1)) :
    x.Arrow f y ↔ x.full.Arrow (Wire.run (film I α) (film I β) (fun j => f j.1)) y.full :=
  (arrow_peek_iff (A := film I (α ⊕ β)) h).symm

@[simp] lemma arrow_one :
    x.Arrow 1 x' ↔ x'.full ≤ x.full := by
  rw [arrow_wire_iff (Passes.one _)]
  change x.full.Arrow (Wire.run _ _ 1) x'.full ↔ _
  rw [Wire.run_one, Obj.arrow_id]

lemma arrow_invertible {A : I → Matrix α α ℝ}
    (ha : ∀ᶠ i in e.filter, (A i).det ≠ 0) :
    x.Arrow A x' ↔ x'.full ≤ (x.act A).full := by
  rw [← arrow_one, arrow_act_source ha]
  simp

/-! ## Padding -/

lemma ten_assoc :
    ((x.ten y).ten z).perm (Equiv.sumAssoc ..) = x.ten (y.ten z) :=
  ext fun _ => World.Pad.ten_assoc ..

lemma ten_swap : (x.ten y).perm (Equiv.sumComm ..) = y.ten x :=
  ext fun _ => World.Pad.ten_swap ..

lemma perm_refl : x.perm (Equiv.refl _) = x :=
  ext fun _ => World.Pad.perm_refl ..

lemma arrow_cols_right :
    (z.ten x).Arrow (fun i => fromCols 0 (f i)) y ↔ x.Arrow f y := by
  let a := Equiv.sumAssoc γ α β
  have h :
      (((z.ten x).ten y).act (fun i => shearMatrix (fromCols 0 (f i)))).perm a =
        z.ten ((x.ten y).act (fun i => shearMatrix (f i))) := by
    apply ext
    intro i
    simp only [p_perm,p_act,p_ten,a, act_perm, World.Pad.ten_assoc,
      Rotor.cols_assoc]
    rw [act_ten _ _ (by simp) (by simp), World.Pad.Deck.act_one]
  rw [Arrow, ← perm_full_eq _ _ (Equiv.sumAssoc γ α β), h, ten_assoc, ten_full_eq]
  exact and_iff_right rfl

lemma arrow_cols_left :
    (x.ten z).Arrow (fun i => fromCols (f i) 0) y ↔ x.Arrow f y := by
  rw [← arrow_perm (Equiv.sumComm ..) (Equiv.refl _)]
  simp only [Rotor.cols_swap, ten_swap, perm_refl, arrow_cols_right]

lemma arrow_rows_left :
    x.Arrow (fun i => fromRows (f i) 0) (y.ten z) ↔ x.Arrow f y := by
  have h :
      (x.ten (y.ten z)).act (fun i => shearMatrix (fromRows (f i) 0)) =
        (((x.ten y).act (fun i => shearMatrix (f i))).ten z).perm (Equiv.sumAssoc ..) := by
    rw [← ten_assoc]
    apply ext
    intro i
    simp only [p_act,p_perm,p_ten]
    rw [← Rotor.rows_assoc, ← act_perm, act_ten _ _ (by simp) (by simp),
      World.Pad.Deck.act_one]
  rw [Arrow, h, ← ten_assoc, perm_full_eq, ten_full_eq]
  exact and_iff_left rfl

lemma arrow_rows_right :
    x.Arrow (fun i => fromRows 0 (f i)) (z.ten y) ↔ x.Arrow f y := by
  rw [← arrow_perm (Equiv.refl _) (Equiv.sumComm ..)]
  simp only [Rotor.rows_swap, ten_swap, perm_refl, arrow_rows_left]

/-- Read the composite out of a block row. -/
lemma Arrow.comp {k : I → Matrix γ β ℝ} (hk : y.Arrow k z) (hf : x.Arrow f y) :
    x.Arrow (fun i => k i * f i) z := by
  have a : (x.ten y).Arrow (fun i => fromCols 0 (k i)) z := arrow_cols_right.mpr hk
  let F := fun i => shearMatrix (f i)
  have b : ((x.ten y).act F).Arrow (fun i => fromCols 0 (k i)) z :=
    a.change (Eq.symm hf) rfl
  rw [arrow_act_source (by simp [F])] at b
  simp only [F, shearMatrix, fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero,
    zero_add] at b
  refine (arrow_cols_left (z:=y)).mp ((b.sub a).congr (Eventually.of_forall ?_))
  intro i
  ext _ (_|_) <;> simp

lemma Arrow.mono (hf : x.Arrow f y) (hx : x.full ≤ x'.full) (hy : y'.full ≤ y.full) :
    x'.Arrow f y' := by
  simpa using (arrow_one.mpr hy).comp (hf.comp (arrow_one.mpr hx))

lemma arrow_cols {k : I → Matrix β γ ℝ} :
    (x.ten z).Arrow (fun i => fromCols (f i) (k i)) y ↔ x.Arrow f y ∧ z.Arrow k y := by
  constructor
  · intro h
    have l : x.Arrow (fun _ => fromRows 1 0) (x.ten z) :=
      (arrow_rows_left (f:=1)).mpr (arrow_one.mpr le_rfl)
    have r : z.Arrow (fun _ => fromRows 0 1) (x.ten z) :=
      (arrow_rows_right (f:=1)).mpr (arrow_one.mpr le_rfl)
    exact ⟨by simpa [fromCols_mul_fromRows] using h.comp l,
      by simpa [fromCols_mul_fromRows] using h.comp r⟩
  · rintro ⟨l,r⟩
    exact ((arrow_cols_left.mpr l).add (arrow_cols_right.mpr r)).congr
      (Eventually.of_forall fun i => (Rotor.cols_split ..).symm)

lemma arrow_rows {k : I → Matrix γ α ℝ} :
    x.Arrow (fun i => fromRows (f i) (k i)) (y.ten z) ↔ x.Arrow f y ∧ x.Arrow k z := by
  constructor
  · intro h
    have l : (y.ten z).Arrow (fun _ => fromCols 1 0) y :=
      (arrow_cols_left (f:=1)).mpr (arrow_one.mpr le_rfl)
    have r : (y.ten z).Arrow (fun _ => fromCols 0 1) z :=
      (arrow_cols_right (f:=1)).mpr (arrow_one.mpr le_rfl)
    exact ⟨by simpa [fromCols_mul_fromRows] using l.comp h,
      by simpa [fromCols_mul_fromRows] using r.comp h⟩
  · rintro ⟨l,r⟩
    exact ((arrow_rows_left.mpr l).add (arrow_rows_right.mpr r)).congr
      (Eventually.of_forall fun i => (Rotor.rows_split ..).symm)

/-! ## Comparator and clip -/

lemma ten_low :
    ((x.low x').ten (y.low y')).full = ((x.ten y).low (x'.ten y')).full := by
  rw [full_low]
  refine ((full_ten ..).eq_iff ((x.full_ten y).inf (x'.full_ten y'))).mp ?_
  rw [full_low, full_low, Obj.tensor_inf]

lemma ten_high :
    ((x.high x').ten (y.high y')).full = ((x.ten y).high (x'.ten y')).full := by
  rw [full_high]
  refine ((full_ten ..).eq_iff ((x.full_ten y).sup (x'.full_ten y'))).mp ?_
  rw [full_high, full_high, Obj.tensor_sup]

lemma Arrow.low (h : x.Arrow f y) (k : x'.Arrow f y') :
    (x.low x').Arrow f (y.low y') := by
  rw [Arrow, (act_full_eq ..).mpr ten_low, ten_low, act_low,
    full_low, full_low, show _ = _ from h, show _ = _ from k]

lemma Arrow.high (h : x.Arrow f y) (k : x'.Arrow f y') :
    (x.high x').Arrow f (y.high y') := by
  rw [Arrow, (act_full_eq ..).mpr ten_high, ten_high, act_high,
    full_high, full_high, show _ = _ from h, show _ = _ from k]

lemma arrow_from_low :
    (x.low x').Arrow f y ↔ x.Arrow f y ∧ x'.Arrow f y := by
  constructor
  · intro h
    exact ⟨h.mono (by rw [full_low]; exact inf_le_left) le_rfl,
      h.mono (by rw [full_low]; exact inf_le_right) le_rfl⟩
  · rintro ⟨h,k⟩
    exact (h.low k).change rfl (by simp [full_low])

lemma arrow_to_high :
    x.Arrow f (y.high y') ↔ x.Arrow f y ∧ x.Arrow f y' := by
  constructor
  · intro h
    exact ⟨h.mono le_rfl (by rw [full_high]; exact le_sup_left),
      h.mono le_rfl (by rw [full_high]; exact le_sup_right)⟩
  · rintro ⟨h,k⟩
    exact (h.high k).change (by simp [full_high]) rfl

lemma ten_clip (h : K ≤ J) :
    (x.clip h).ten (y.clip h) = (x.ten y).clip h :=
  ext fun _ => (World.Pad.Deck.clip_ten h ..).symm

lemma Arrow.clip (hf : x.Arrow f y) (h : K ≤ J) : (x.clip h).Arrow f (y.clip h) := by
  rw [Arrow, ten_clip, ← clip_act, full_clip, full_clip, show _ = _ from hf]

/-! ## Scalars -/

lemma arrow_dilate (s t : I → ℝ) :
    (x.dilate s).Arrow f (y.dilate t) ↔
      x.Arrow (fun i => Real.exp (s i - t i) • f i) y := by
  apply arrow_frame (Eventually.of_forall fun _ => World.Pad.exp_det _)
    (Eventually.of_forall fun _ => World.Pad.exp_det _) (Eventually.of_forall ?_)
  intro i
  rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← Real.exp_add, add_sub_cancel,
    Matrix.mul_smul, Matrix.mul_one]

lemma Arrow.dilate (hf : x.Arrow f y) (t : I → ℝ) :
    (x.dilate t).Arrow f (y.dilate t) := by
  simpa [arrow_dilate]

lemma arrow_scalar_iff {r : I → ℝ} (hr : ∀ᶠ i in e.filter, r i ≠ 0) :
    x.Arrow (fun i => r i • 1) x' ↔
      x'.full ≤ (x.dilate (fun i => Real.log |r i|)).full := by
  rw [arrow_invertible]
  · refine iff_of_eq (congrArg (x'.full ≤ ·) (full_congr ?_))
    filter_upwards [hr] with i hi
    rw [dilate, p_act, p_act, Real.exp_log (abs_pos.mpr hi)]
    rcases abs_choice (r i) with h|h
    · rw [h]
    · rw [h, neg_smul, (x.round i).act_neg]
  · filter_upwards [hr] with i hi using by simp [hi]

lemma arrow_scalar {r t : I → ℝ} (hr : ∀ᶠ i in e.filter, |r i| ≤ Real.exp (t i))
    (h : x'.full ≤ (x.dilate t).full) :
    x.Arrow (fun i => r i • 1) x' := by
  rcases Ultrafilter.eventually_or.mp
      (show ∀ᶠ i in e.filter, r i = 0 ∨ r i ≠ 0 from .of_forall fun _ => em _) with a | a
  · apply (arrow_zero ..).congr
    filter_upwards [a] with i hi using by simp [hi]
  · apply (arrow_scalar_iff a).mpr
    apply h.trans (x.dilate_le_dilate ?_)
    filter_upwards [hr,a] with i hi ai
    exact (Real.log_le_iff_le_exp (abs_pos.mpr ai)).mpr hi

lemma Arrow.smul {r : I → ℝ} {C : ℝ} (hf : x.Arrow f y)
    (hr : ∀ᶠ i in e.filter, |r i| ≤ C) :
    x.Arrow (fun i => r i • f i) y := by
  have h : y.Arrow (fun i => r i • 1) y := arrow_scalar (t:=fun _ => C)
    (hr.mono fun _ hi => hi.trans (by linarith [Real.add_one_le_exp C])) (by simp)
  simpa using h.comp hf

end BSD.Ad.Macro.Roll

end OAI.NumberTheory.BirchSwinnertonDyer
