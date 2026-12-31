module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Band.Gallery
public import OAI.NumberTheory.Langlands.FundamentalCurve.Band.Wells

import OAI.NumberTheory.Langlands.Profile.Translate

/-! Identity-address cost of scalar bands. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Band

open _root_.MeasureTheory _root_.Filter Set _root_.Topology TimeGroup

def brim (P Q : Scalar) : NNReal := ⟨_, add_nonneg P.mass_nonneg Q.mass_nonneg⟩

lemma brim_left (P Q : Scalar) : P.mass ≤ brim P Q :=
  le_add_of_nonneg_right Q.mass_nonneg

lemma brim_right (P Q : Scalar) : Q.mass ≤ brim P Q :=
  le_add_of_nonneg_left P.mass_nonneg

open ArithmeticIntersections Tower
open scoped Ac
variable {B : Base} [B.Valid] [B.R.NeutralTensor]
  {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
  {J : Type} [Finite J] {y i : J}

def bank (A : T.Atlas) [A.Valid] (y i : J) (P Q : Scalar) :=
  length A y i (brim P Q) P Q 1

variable [ContactCore]
  (A : T.Atlas) [A.Valid] (hi : i ≠ y)
  {w : NNReal} {P Q : Scalar}

include hi

lemma length_reindex {I : Type} [Finite I] (g : J ↪ I) (z d) :
    length A (g y) (g i) w P Q z d = length A y i w P Q z d := by
  let r : PPTrial (T.prod J).pred ℝ (A.tapeWire w) :=
    .sup (.cut (wall A i w P)) (.cut (wall A y w Q))
  simp only [length, ← wall_reindex A]
  let h := (T.diagLaws hi).val_reindex g z d
    (X := A.tapeWire w) (V := (T.prod J).pred) (I := ℝ)
  exact congrArg₂ (· - ·) (h .top id id) (h r id id)

lemma length_act (v : J → T.Z) (z d) :
    length A y i w (P.right (atTime (v i).1.toAdd)) (Q.right (atTime (v y).1.toAdd))
      ((v y)⁻¹ * z * v i) (scale (v y) * d) =
    scale (v y) * length A y i w P Q z d := by
  let r : PPTrial (T.prod J).pred ℝ (A.tapeWire w) :=
    .sup (.cut (wall A i w P)) (.cut (wall A y w Q))
  simp only [length, ← wall_act A _ v, mul_sub]
  let h := (T.diagLaws hi).val_act v z d
    (X := A.tapeWire w) (V := (T.prod J).pred) (I := ℝ)
  exact congrArg₂ (· - ·) (h .top id id) (h r id id)

lemma length_address (z d) :
    length A y i w P Q z d = length A y i w (P.right (atTime (-z.1.toAdd))) Q 1 d := by
  classical
  let v := fun j => if j = y then 1 else z⁻¹
  have h := length_act A hi (P := P) (Q := Q) (w := w) v z d
  rw [show v y = 1 by simp [v], show v i = z⁻¹ by simp [v,hi],
      show atTime (1 : T.Z).1.toAdd = 1 from rfl, Profile.right_one,
      inv_one, one_mul, mul_inv_cancel, scale_one, one_mul, one_mul] at h
  exact h.symm

variable [A.Unit]

lemma length_bank (hw : P.mass + Q.mass ≤ w) {d} (hd : 0 ≤ d) :
    length A y i w P Q 1 d = bank A y i P Q d := by
  have he := length_eventually A hi (w := brim P Q) (P := P) (Q := Q) le_rfl
  obtain ⟨t, ht, e, e'⟩ :=
    ((eventually_ge_atTop d).and (he.and (length_eventually A hi hw))).exists
  exact (tag_width A (diag_heads hi 1) ((T.diagLaws hi).tangent 1).lights hi
    (brim_left P Q) (show brim P Q ≤ w from hw) hd ht (e.trans e'.symm)).symm

lemma bank_split {s : Set ℝ} (hs : MeasurableSet s) {d} (hd : 0 ≤ d) :
    bank A y i P Q d =
      bank A y i (mask P hs) (mask Q hs) d +
      bank A y i (mask P hs.compl) (mask Q hs.compl) d := by
  have b {s} (hs : MeasurableSet s) :
      (mask P hs).mass + (mask Q hs).mass ≤ brim P Q :=
    add_le_add (Profile.mass_le_mass (mask_le _ _)) (Profile.mass_le_mass (mask_le _ _))
  rw [← length_bank A hi (b hs) hd, ← length_bank A hi (b hs.compl) hd]
  have he := length_eventually A hi (w := brim P Q) (P := P) (Q := Q) le_rfl
  obtain ⟨t, ht, e, e₀, e₁⟩ := ((eventually_ge_atTop d).and (he.and
    ((length_eventually A hi (b hs)).and (length_eventually A hi (b hs.compl))))).exists
  exact tag_split A (diag_heads hi 1) ((T.diagLaws hi).tangent 1).lights hi
    (Q := Q) (brim_left P Q) hs hd ht
    (e.trans ((mask_interaction P Q hs).trans (congrArg₂ (· + ·) e₀.symm e₁.symm)))

theorem tariff : Tariff (bank A y i) where
  concave P Q := (diag_heads hi 1).concave _ _
  mono P Q := (diag_heads hi 1).mono _ _
  nn _ _ _ _ := sub_nonneg.mpr (rk_mono le_top)
  ub P Q _ hd := tag_ub A (diag_heads hi 1) (brim_left P Q) (brim_right P Q) hd
  lip P Q P' Q' _ hd := by
    let w := max (brim P Q) (brim P' Q')
    rw [← length_bank A hi (show P.mass + Q.mass ≤ w from le_max_left _ _) hd,
      ← length_bank A hi (show P'.mass + Q'.mass ≤ w from le_max_right _ _) hd]
    exact tag_lip A (diag_heads hi 1) P Q P' Q' hd
  split _ _ _ hs _ hd := bank_split A hi hs hd
  long P Q _ hd hp := length_long A hi le_rfl hd hp
  short hb hc hr hd h := length_short A hi hb hc (brim_left ..) (brim_right ..) hr hd h
  shift P Q x d hd := by
    have hw : (P.right (atTime x)).mass + (Q.right (atTime x)).mass ≤ brim P Q := by
      rw [Profile.mass_right, Profile.mass_right]
      exact le_rfl
    rw [← length_bank A hi hw hd]
    let v : T.Z := (Multiplicative.ofAdd x,1)
    have h := length_act A hi (P := P) (Q := Q) (w := brim P Q)
      (fun _ => v) 1 (d * Real.exp (-x))
    have hm : scale v * (d * Real.exp (-x)) = d := by
      rw [mul_comm d, ← mul_assoc, Real.exp_neg,
          show scale v = Real.exp x from rfl,
          mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
    rw [mul_one, inv_mul_cancel, hm] at h
    exact h

lemma length_bank_uniform (z : T.Z) (hw : P.mass + Q.mass ≤ w) {d} (hd : 0 ≤ d) :
    length A y i w P Q z d = bank A true false (P.right (atTime (-z.1.toAdd))) Q d := by
  let g : Bool ↪ J := ⟨fun b => bif b then y else i, by
    rintro (_|_) (_|_)
    · exact fun _ => rfl
    · exact fun h => (hi h).elim
    · exact fun h => (hi h.symm).elim
    · exact fun _ => rfl⟩
  rw [length_address A hi]
  exact (length_reindex A (by decide : false ≠ true) g 1 d).trans
    (length_bank A (by decide) (by rwa [Profile.mass_right]) hd)

end OAI.NumberTheory.Langlands.FundamentalCurve.Band
