module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.RowSym
public import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Bounded reference vectors as labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

variable {C : Ac.{0}} [Tensor C] [Rows C] {A B : Row C}

section

variable (S : LMS C) {x : S A} {y : S B}

theorem act_bound (e : A.Iso B) (hx : IsScalarBound 0 x) : IsScalarBound 0 (S.act e x) := by
  obtain ⟨t, hl, hu⟩ := hx
  refine ⟨t, ?_⟩
  simpa only [S.act_shift, S.act_zero] using And.intro (S.act_mono e hl) (S.act_mono e hu)

theorem sum_bound (h : A.Same B) (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) :
    IsScalarBound 0 (S.sum h x y) := by
  obtain ⟨s, hs, ks⟩ := hx
  obtain ⟨t, ht, kt⟩ := hy
  refine ⟨max s t, ?_⟩
  rw [← S.sum_zero_zero h, ← S.sum_shift, ← S.sum_shift]
  exact ⟨S.sum_mono h ((shift_mono_right _ (neg_le_neg (le_max_left ..))).trans hs)
      ((shift_mono_right _ (neg_le_neg (le_max_right ..))).trans ht),
    S.sum_mono h (ks.trans (shift_mono_right _ (le_max_left ..)))
      (kt.trans (shift_mono_right _ (le_max_right ..)))⟩

theorem mul_bound (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) :
    IsScalarBound 0 (S.mul x y) := by
  obtain ⟨s, hs, ks⟩ := hx
  obtain ⟨t, ht, kt⟩ := hy
  refine ⟨s + t, ?_⟩
  rw [← S.mul_zero_zero A B, neg_add, ← S.shift_mul_shift, ← S.shift_mul_shift]
  exact ⟨S.mul_mono hs ht, S.mul_mono ks kt⟩

end

variable {I : Type}

/-- A bounded choice of references at one row. -/
structure Ref (L : I → LMS C) (A : Row C) where
  val : ∀ i, L i A
  bound (i) : IsScalarBound 0 (val i)

namespace Ref

variable {L : I → LMS C}

instance : CoeFun (Ref L A) (fun _ => ∀ i, L i A) := ⟨val⟩

@[ext] theorem ext {x y : Ref L A} (h : ∀ i, x i = y i) : x = y := by
  cases x; cases y; congr; exact funext h

instance : Zero (Ref L A) := ⟨⟨0, fun _ => .refl _⟩⟩

@[simp] theorem zero_apply (i : I) : (0 : Ref L A) i = 0 := rfl

def act (e : A.Iso B) (x : Ref L A) : Ref L B :=
  ⟨fun i => (L i).act e (x i), fun i => act_bound _ e (x.bound i)⟩

def sum (h : A.Same B) (x : Ref L A) (y : Ref L B) : Ref L h.sum :=
  ⟨fun i => (L i).sum h (x i) (y i), fun i => sum_bound _ h (x.bound i) (y.bound i)⟩

def mul (x : Ref L A) (y : Ref L B) : Ref L (A * B) :=
  ⟨fun i => (L i).mul (x i) (y i), fun i => mul_bound _ (x.bound i) (y.bound i)⟩

@[simp] theorem act_apply (e : A.Iso B) (x : Ref L A) (i : I) :
    x.act e i = (L i).act e (x i) := rfl

@[simp] theorem sum_apply (h : A.Same B) (x : Ref L A) (y : Ref L B) (i : I) :
    x.sum h y i = (L i).sum h (x i) (y i) := rfl

@[simp] theorem mul_apply (x : Ref L A) (y : Ref L B) (i : I) :
    x.mul y i = (L i).mul (x i) (y i) := rfl

/-- All bounded references as symbols. -/
def rowSym (L : I → LMS C) : RowSym C where
  Pt := Ref L
  act := act
  sum := sum
  mul := mul
  act_refl _ := ext fun i => (L i).act_refl ..
  act_trans _ _ _ := ext fun i => (L i).act_trans ..
  act_zero _ := ext fun i => (L i).act_zero ..
  act_sum _ _ _ _ _ := ext fun i => (L i).act_sum ..
  act_sumAssoc _ _ _ _ _ := ext fun i => (L i).act_sumAssoc ..
  act_sumComm _ _ _ := ext fun i => (L i).act_sumComm ..
  sum_zero_zero _ := ext fun i => (L i).sum_zero_zero ..
  act_mul _ _ _ _ := ext fun i => (L i).act_mul ..
  act_mulAssoc _ _ _ := ext fun i => (L i).act_mulAssoc ..
  act_mulComm _ _ := ext fun i => (L i).act_mulComm ..
  act_oneMul _ := ext fun i => (L i).act_oneMul ..
  act_mulOne _ := ext fun i => (L i).act_mulOne ..
  act_sumMul _ _ _ _ := ext fun i => (L i).act_sumMul ..
  act_mulSum _ _ _ _ := ext fun i => (L i).act_mulSum ..
  mul_zero_zero _ _ := ext fun i => (L i).mul_zero_zero ..

open scoped Classical in
/-- One place only. -/
def single (i : I) (x : L i A) (hx : IsScalarBound 0 x) : Ref L A where
  val := Pi.single i x
  bound j := by
    by_cases h : j = i
    · subst j; simpa
    simp [h]

@[simp] theorem single_self (i : I) (x : L i A) (hx : IsScalarBound 0 x) :
    single i x hx i = x := by classical simp [single]

@[simp] theorem single_ne {i j : I} (h : j ≠ i) (x : L i A) (hx : IsScalarBound 0 x) :
    single i x hx j = 0 := by classical simp [single, h]

/-- A shift at one place. -/
def offset (L : I → LMS C) (A : Row C) (i : I) (t : ℝ) : Ref L A :=
  single i (shift 0 t) ((IsScalarBound.refl _).shift _)

@[simp] theorem offset_self (i : I) (t : ℝ) :
    offset L A i t i = shift 0 t := single_self ..

@[simp] theorem offset_ne {i j : I} (h : j ≠ i) (t : ℝ) :
    offset L A i t j = 0 := single_ne h ..

@[simp] theorem offset_zero (i : I) : offset L A i 0 = 0 := by
  apply ext
  intro j
  by_cases h : j = i
  · subst j; simp
  simp [h]

section

variable (x y : Ref L A) (i : I)

/-- Radius for pointwise shift comparison. -/
def width : ℝ := ((x.bound i).symm.trans (y.bound i)).choose

theorem width_spec : shift (x i) (-x.width y i) ≤ y i ∧ y i ≤ shift (x i) (x.width y i) :=
  ((x.bound i).symm.trans (y.bound i)).choose_spec

theorem width_mul_spec (w : Ref L B) :
    shift (w.mul x i) (-x.width y i) ≤ w.mul y i ∧
      w.mul y i ≤ shift (w.mul x i) (x.width y i) := by
  simpa only [mul_apply, ← LMS.mul_shift, LMS.mul_le_mul_right_iff] using x.width_spec y i

end

section

variable [Rows.Regular C]

abbrev symbols (L : I → LMS C) := (rowSym L).symbols

def lab : Ref L A ≃ (symbols L).sym A.obj :=
  (rowSym L).lab A

theorem lab_act (e : A.Iso B) (x : Ref L A) :
    (symbols L).Match e.toIsoA (lab x) (lab (x.act e)) :=
  ((rowSym L).lab_match e _ _).mpr rfl

theorem lab_sum (h : A.Same B) (x : Ref L A) (y : Ref L B) :
    lab (x.sum h y) = (symbols L).sum (lab x) (lab y) :=
  (rowSym L).lab_sum h x y

theorem lab_mul (x : Ref L A) (y : Ref L B) :
    lab (x.mul y) = (symbols L).tensor (lab x) (lab y) :=
  (rowSym L).lab_mul x y

theorem lab_zero : lab (0 : Ref L A) = (symbols L).base A.obj :=
  (rowSym L).lab_zero _

end
end Ref
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
