module
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.WidthInput
public import OAI.NumberTheory.BSD.RADCOM.HMat.Complex
import OAI.NumberTheory.BSD.RADCOM.EC.RR.Matrix
import OAI.NumberTheory.BSD.RADCOM.EC.AG.AffineOps

/-!
# Euler characteristic formula

Over an algebraically closed field, Euler characteristic equals the signed
complex determinant, for every width, even singular.

Induct on the number of axes and, within that, on integral matrices by
axial steps and congruences.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.RRAux
open CategoryTheory AG AG.Space QMat

variable {E : Curve} {F : Type} [Field F] [E.Smooth F] {I : OptI F}

private def Good (E : Curve) [E.Smooth F] (I : OptI F)
    {ι : Type} [Finite ι] (c : ι → Color) (W : HMat ι) : Prop :=
  ∀ (L : Line (E.powX F c)), E.HasWidth I c L W → L.euler = W.complexDet

section
variable {ι : Type} [Fintype ι] {c : ι → Color} {L : Line (E.powX F c)} {W : HMat ι}
variable [WidthInput]

private lemma width_sub (j : ι) (b : pt F ⟶ (coord E c j).X F)
    (h : E.HasWidth I c L (W + (unitRow j).sq)) :
    E.HasWidth I c (L - wall E c j b) W := by
  have hz := h.add (((WidthInput.get E I c).width_wall j b).neg)
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, add_sub_cancel_right] at hz
  exact hz

variable [Coh] [EllInput]
variable (ih : ∀ (j : ι) (V : HMat {i // i ≠ j}), Good E I (tailColor c j) V)
include ih

private lemma euler_step (j : ι) (b : pt F ⟶ (coord E c j).X F)
    (h : E.HasWidth I c L (W + (unitRow j).sq)) :
    L.euler = (W + (unitRow j).sq).complexDet ↔
      (L - wall E c j b).euler = W.complexDet := by
  rw [euler_axis L j b, ih j _ _ ((WidthInput.get E I c).insert h j b),
    complexDet_step, add_left_inj]

private lemma step (j : ι) :
    Good E I c W ↔ Good E I c (W + (unitRow j).sq) := by
  constructor
  · intro h L hL
    exact (euler_step ih j 0 hL).mpr (h _ (width_sub j 0 hL))
  · intro h L hL
    have h' := hL.add ((WidthInput.get E I c).width_wall j 0)
    simpa only [add_sub_cancel_right] using (euler_step ih j 0 h').mp (h _ h')

private lemma euler_twist (j : ι) (b : pt F ⟶ (coord E c j).X F)
    (h : E.HasWidth I c L W) :
    L.euler = (L - wall E c j 0 + wall E c j b).euler := by
  have w := WidthInput.get E I c
  have h' := (h.add (w.width_wall j 0).neg).add (w.width_wall j b)
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, sub_add_cancel] at h'
  rw [euler_axis L j 0, euler_axis (L - _ + _) j b, add_sub_cancel_right,
    ih j _ _ (w.insert h j 0), ih j _ _ (w.insert h' j b)]

private lemma good_zero [IsAlgClosed F] [UnaryRR] [CubeLaw] [Nonempty ι] :
    Good E I c 0 := by
  intro L h
  let j : ι := Classical.ofNonempty
  obtain ⟨d,hd,hm⟩ := (WidthInput.get E I c).model h .zero
  have hj : d j = 0 := by
    have hx := hd j
    have hz : (0 : HMat ι).diagonal j = 0 := rfl
    simp [hz] at hx
    exact hx
  obtain ⟨b,hb⟩ := hm.twist j hj
  rw [complexDet_zero, euler_twist ih j b h]
  exact euler_zero _ _ hb

omit ih

private lemma move {B : QMat ι ι} (hB : B.Integral I.isSome c c)
    (he : B * B = 1) (h : Good E I c (W.pull B)) :
    Good E I c W := by
  intro L hL
  have w := WidthInput.get E I c
  have hi := w.comp hB hB 1 (by rwa [one_smul])
  rw [one_smul] at hi
  let e : E.powX F c ≅ E.powX F c := ⟨_,_,hi,hi⟩
  have := power_projective E F c
  have h' : (L.pull e.hom).euler = (W.pull B).complexDet :=
    h _ (w.linear hL hB)
  rw [Coh.euler_iso L e, h', complexDet_move _ hB he]

omit [WidthInput] in
private lemma good_empty [IsEmpty ι] : Good E I c W := by
  intro L _
  have := power_projective E F c
  let e : pt F ≅ E.powX F c := (piEmptyIso _).symm
  rw [Coh.euler_iso L e, Coh.euler_pt, complexDet_empty]

include ih

private lemma dimension_step [IsAlgClosed F] [UnaryRR] [CubeLaw] :
    Good E I c W := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact good_empty
  intro L hL
  have h := integral_induction (Good E I c) (good_zero ih) (fun _ _ => step ih)
    (fun _ _ _ => move) W ((WidthInput.get E I c).integral hL)
  exact h L hL

end

variable [Coh] [EllInput] [WidthInput] [UnaryRR] [CubeLaw] [IsAlgClosed F]

private lemma good_all (n : ℕ) : ∀ {ι : Type} [Finite ι], Nat.card ι = n →
    ∀ (c : ι → Color) (W : HMat ι), Good E I c W := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ι _ hn c W
    classical
    let := Fintype.ofFinite ι
    refine dimension_step fun j V => ih _ ?_ rfl _ V
    rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_lt (x := j) (not_not.mpr rfl)

public theorem euler_eq {ι : Type} [Finite ι] {c : ι → Color} {L W}
    (h : E.HasWidth I c L W) :
    L.euler = W.complexDet :=
  good_all _ rfl _ _ _ h

end OAI.NumberTheory.BSD.RADCOM.RRAux
