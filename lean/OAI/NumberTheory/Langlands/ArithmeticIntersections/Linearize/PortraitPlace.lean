module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Clear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormRealize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Places in a clear portrait

The line path at a place and the effect of shifts on reference forms.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open Arith LMS
open scoped Ac

namespace Ref

variable {C : Ac.{0}} [Tensor C] [Rows C] {ι : Type} {L : ι → LMS C} {A B : Row C}

def slide (x : Ref L A) (i : ι) (t : ℝ) : Ref L A :=
  ((offset L 1 i t).mul x).act (.oneMul A)

@[simp] theorem slide_self (x : Ref L A) (i : ι) (t : ℝ) :
    x.slide i t i = shift (x i) t := by
  simp [slide, LMS.shift_mul, LMS.act_shift, LMS.act_oneMul]

@[simp] theorem slide_ne (x : Ref L A) {i j : ι} (h : j ≠ i) (t : ℝ) :
    x.slide i t j = x j := by
  simp [slide, h, LMS.act_oneMul]

@[simp] theorem slide_zero (i : ι) (t : ℝ) :
    (0 : Ref L A).slide i t = offset L A i t := by
  apply ext
  intro j
  by_cases h : j = i
  · subst j; simp
  simp [h]

@[simp] theorem slide_offset (i : ι) (s t : ℝ) :
    (offset L A i s).slide i t = offset L A i (s + t) := by
  apply ext
  intro j
  by_cases h : j = i
  · subst j; simp
  simp [h]

theorem single_mono (i : ι) {x y : L i A} (hx : IsScalarBound 0 x)
    (hy : IsScalarBound 0 y) (h : x ≤ y) :
    single i x hx ≤ single i y hy := by
  intro j
  by_cases k : j = i
  · subst j; simpa
  simp [k]

theorem offset_mono (i : ι) : Monotone (offset L A i) :=
  fun _ _ h => single_mono _ _ _ (shift_mono_right _ h)

theorem sup_offset {i j : ι} (h : i ≠ j) {s t : ℝ} (hs : s ≤ 0) (ht : t ≤ 0) :
    offset L A i s ⊔ offset L A j t = 0 := by
  apply ext
  intro k
  by_cases hi : k = i
  · subst k; simpa [h] using shift_le (0 : L i A) hs
  by_cases hj : k = j
  · subst k; simpa [hi] using shift_le (0 : L j A) ht
  simp [hi, hj]

@[simp] theorem single_zero (i : ι) (h) : single i (0 : L i A) h = 0 := by
  apply ext
  intro j
  by_cases k : j = i
  · subst j; simp
  simp [k]

variable (i : ι) {x : L i A} (hx : IsScalarBound 0 x)

theorem single_shift (t : ℝ) :
    single i (shift x t) (hx.shift _) = (single i x hx).slide i t := by
  apply ext
  intro j
  by_cases k : j = i
  · subst j; simp
  simp [k]

theorem single_inf {y : L i A} (hy : IsScalarBound 0 y) :
    single i (x ⊓ y) (hx.inf hy) = single i x hx ⊓ single i y hy := by
  apply ext
  intro j
  by_cases k : j = i
  · subst j; simp
  simp [k]

theorem single_act (e : A.Iso B) :
    single i ((L i).act e x) (act_bound _ e hx) = (single i x hx).act e := by
  apply ext
  intro j
  by_cases k : j = i
  · subst j; simp
  simp [k]

variable {y : L i B} (hy : IsScalarBound 0 y)

theorem single_sum (h : A.Same B) :
    single i ((L i).sum h x y) (sum_bound _ h hx hy) =
      (single i x hx).sum h (single i y hy) := by
  apply ext
  intro j
  by_cases k : j = i
  · subst j; simp
  simp [k]

theorem single_mul :
    single i ((L i).mul x y) (mul_bound _ hx hy) = (single i x hx).mul (single i y hy) := by
  apply ext
  intro j
  by_cases k : j = i
  · subst j; simp
  simp [k]

end Ref

namespace Portrait

variable {C : Ac.{0}} [Tensor C] [Rows C] {G : LMS C} [∀ A, LampOK (G A)]
  {ι : Type} [Fintype ι] {n : ι → ℝ} {L : ι → LMS C} {R : ∀ i, G.Solar (L i)}
  {H : G.Height n L R} {m : Tuner H} {E : Arith} (P : Portrait m E) {A B : Row C}

abbrev funG : TFun C E.G := P.F.seq E.genT

def path (i : ι) (t : ℝ) : E.UnitForm :=
  (P.form (Ref.offset L 1 i t)).reframe P.funG.unit.symm

theorem path_zero (i : ι) : P.path i 0 = E.unit.form := by
  rw [path, Ref.offset_zero, P.form_zero, Form.reframe_eq_iff_reframe_symm,
    IsoA.symm_symm]
  exact (Reform.of P.F).unit

theorem form_slide (x : Ref L A) (i : ι) (t : ℝ) :
    P.form (x.slide i t) = P.path i t +ᵥ P.form x := by
  let F := P.funG
  let u := F.unit.tensor (.refl (F A.obj))
  have k : u.trans ((F.mul (tUnit C) A.obj).trans (F.iso (tLUnit A.obj))) =
      tLUnit (F A.obj) := IsoA.ext (F.lunit _)
  rw [Ref.slide, P.form_act, P.form_mul, ← Form.reframe_trans, Form.vadd_def,
    path, Form.tensor_reframe_left, ← Form.reframe_trans]
  change _ = Form.reframe _ (u.symm.trans (tLUnit (F A.obj)))
  rw [← k, ← IsoA.trans_assoc, IsoA.symm_trans_self, IsoA.refl_trans]
  rfl

theorem path_add (i : ι) (s t : ℝ) : P.path i (s + t) = P.path i s + P.path i t := by
  rw [path, add_comm s t, ← Ref.slide_offset, P.form_slide, Form.vadd_reframe]
  rfl

theorem form_single_deg (i : ι) {x : L i A} (hx : IsScalarBound 0 x) :
    (P.form (Ref.single i x hx)).deg =
      (P.form (0 : Ref L A)).deg + A.dim * (n i * rk x) := by
  rw [P.form_deg, P.form_deg, Ready.adjTop_zero, Height.adjTop, Finset.sum_eq_single i]
  · rw [Ref.single_self, mul_add]
  · intro b _ h; simp [h]
  · simp

theorem path_deg (i : ι) (t : ℝ) : (P.path i t).deg = n i * t := by
  have h : (P.path i 0).deg = 0 := by rw [path_zero, Bundle.deg_form]; exact E.deg_unit
  rw [path, Form.deg_reframe, Ref.offset_zero] at h
  rw [path, Form.deg_reframe, Ref.offset, P.form_single_deg, h]
  simp [rk_shift]

namespace Clear

variable {P} (c : P.Clear)

def place (i : ι) : E.Place where
  path := P.path i
  weight := n i
  weight_pos := c.pos i
  path_mono := fun _ _ h => Form.reframe_mono (c.mono (Ref.offset_mono i h)) _
  path_zero := P.path_zero i
  path_add := P.path_add i
  path_deg := P.path_deg i

@[simp] theorem weight (i : ι) : (c.place i).weight = n i := rfl

theorem form_slide (x : Ref L A) (i : ι) (t : ℝ) :
    P.form (x.slide i t) = (P.form x).shift (c.place i) t := P.form_slide x i t

theorem form_offset (A) (i : ι) (t : ℝ) :
    P.form (Ref.offset L A i t) = (E.genForm (P.F A.obj)).shift (c.place i) t := by
  rw [← Ref.slide_zero, c.form_slide, P.form_zero]

private theorem lub_reframe {X Y : E.G} (e : IsoA X Y)
    {f g t : Form X} (h : IsLUB {f, g} t) :
    IsLUB {f.reframe e, g.reframe e} (t.reframe e) := by
  constructor
  · rintro _ (rfl | rfl) <;> exact Form.reframe_mono (h.1 (by simp)) _
  · intro z hz
    have l (x : Form X) : x.reframe e ≤ z ↔ x ≤ z.reframe e.symm := by
      rw [Form.reframe_le_iff, Form.le_reframe_iff]
      rfl
    rw [l]
    apply h.2
    rintro _ (rfl | rfl) <;> exact (l _).mp (hz (by simp))

theorem lub_path {i j : ι} (h : i ≠ j) {s t : ℝ} (hs : s ≤ 0) (ht : t ≤ 0) :
    IsLUB {(c.place i).path s, (c.place j).path t} E.unit.form := by
  rw [← P.path_zero i, path, Ref.offset_zero, ← Ref.sup_offset h hs ht]
  exact lub_reframe _ (c.lub ..)

end Clear
end Portrait
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
