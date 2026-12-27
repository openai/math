module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ControlDefs

/-! Basic manipulation of matrix families, Bounds, Control. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log

universe u v
variable {I : Type u} {R : I → Type v} [∀ i, Ring (R i)]
variable {m n k l : I → Shape}

namespace MF
variable (a a' : MF R m k) (b b' : MF R k n) (c : MF R n l)

@[simp] theorem zero_mul (m : I → Shape) : (0 : MF R m k) * b = 0 :=
  ext (fun _ => Matrix.zero_mul _)
@[simp] theorem mul_zero (n : I → Shape) : a * (0 : MF R k n) = 0 :=
  ext (fun _ => Matrix.mul_zero _)
@[simp] theorem one_mul : (1 : MF R m m) * a = a := ext (fun _ => Matrix.one_mul _)
@[simp] theorem mul_one : a * (1 : MF R k k) = a := ext (fun _ => Matrix.mul_one _)
@[simp] theorem neg_mul : -a * b = -(a*b) := ext (fun _ => Matrix.neg_mul _ _)
@[simp] theorem mul_neg : a * -b = -(a*b) := ext (fun _ => Matrix.mul_neg _ _)
theorem add_mul : (a+a')*b = a*b+a'*b := ext (fun _ => Matrix.add_mul _ _ _)
theorem mul_add : a*(b+b') = a*b+a*b' := ext (fun _ => Matrix.mul_add _ _ _)
theorem sub_mul : (a-a')*b = a*b-a'*b := ext (fun _ => Matrix.sub_mul _ _ _)
theorem mul_sub : a*(b-b') = a*b-a*b' := ext (fun _ => Matrix.mul_sub _ _ _)
theorem mul_assoc : (a*b)*c = a*(b*c) := ext (fun _ => Matrix.mul_assoc _ _ _)

end MF

namespace Bounds
variable {B : Bounds R} {a b : MF R m n}

theorem Good.rows (h : B.Good a) : B.Size m := (B.size_of_good h).1
theorem Good.cols (h : B.Good a) : B.Size n := (B.size_of_good h).2

theorem good_zero (B : Bounds R) (hm : B.Size m) (hn : B.Size n) :
    B.Good (0 : MF R m n) :=
  B.good_bit hm hn (fun _ _ _ => .inl rfl)
theorem good_one (B : Bounds R) (hm : B.Size m) : B.Good (1 : MF R m m) :=
  B.good_bit hm hm (by
    intro i x y
    rw [MF.one_apply, Matrix.one_apply]
    split <;> simp)

theorem Good.mul {c : MF R n k} (ha : B.Good a) (hc : B.Good c) : B.Good (a*c) := B.good_mul ha hc
theorem Good.sub (ha : B.Good a) (hb : B.Good b) : B.Good (a-b) := B.good_sub ha hb
theorem Good.neg (ha : B.Good a) : B.Good (-a) := by
  simpa using (B.good_zero ha.rows ha.cols).sub ha
theorem Good.add (ha : B.Good a) (hb : B.Good b) : B.Good (a+b) := by
  simpa using ha.sub hb.neg

end Bounds

namespace Control
variable {C : Control R} {a b : MF R m n}

theorem Small.good (h : C.Small a) : C.Good a := C.good_of_small h
theorem Small.eq_zero [C.Exact] (h : C.Small a) : a = 0 := Exact.zero_of_small h
theorem Small.of_zero (hm : C.Size m) (hn : C.Size n) (h : a = 0) : C.Small a :=
  h ▸ C.small_zero hm hn
theorem Small.sub (ha : C.Small a) (hb : C.Small b) : C.Small (a-b) := C.small_sub ha hb
theorem Small.neg (ha : C.Small a) : C.Small (-a) := by
  simpa using (C.small_zero ha.good.rows ha.good.cols).sub ha
theorem Small.add (ha : C.Small a) (hb : C.Small b) : C.Small (a+b) := by
  simpa using ha.sub hb.neg
theorem Small.mul_right {c : MF R n k} (ha : C.Small a) (hc : C.Good c) :
    C.Small (a*c) := C.small_mul ha hc
theorem Small.mul_left {c : MF R k m} (ha : C.Small a) (hc : C.Good c) :
    C.Small (c*a) := C.mul_small hc ha

/-- Congruence modulo small matrices. -/
abbrev Rel (C : Control R) (a b : MF R m n) := C.Small (a-b)

theorem Rel.of_eq (hm : C.Size m) (hn : C.Size n) (he : a = b) : C.Rel a b :=
  Small.of_zero hm hn (sub_eq_zero.mpr he)
theorem Rel.eq [C.Exact] (h : C.Rel a b) : a = b := sub_eq_zero.mp h.eq_zero
theorem Rel.refl (ha : C.Good a) : C.Rel a a := .of_eq ha.rows ha.cols rfl
theorem Rel.symm (h : C.Rel a b) : C.Rel b a := by
  simpa only [Rel, neg_sub] using Small.neg h
theorem Rel.trans {c : MF R m n} (h : C.Rel a b) (h' : C.Rel b c) : C.Rel a c := by
  simpa only [Rel, sub_add_sub_cancel] using Small.add h h'

instance : Trans (@Rel I R _ m n C) (Rel C) (Rel C) := ⟨Rel.trans⟩

theorem Rel.add {c d : MF R m n} (h : C.Rel a b) (h' : C.Rel c d) :
    C.Rel (a+c) (b+d) := by
  rw [Rel, add_sub_add_comm]
  exact Small.add h h'
theorem Rel.neg (h : C.Rel a b) : C.Rel (-a) (-b) := by
  rw [Rel, neg_sub_neg]
  exact h.symm
theorem Rel.sub {c d : MF R m n} (h : C.Rel a b) (h' : C.Rel c d) :
    C.Rel (a-c) (b-d) := by
  simpa [sub_eq_add_neg] using h.add h'.neg

theorem Rel.mul_right {c : MF R n k} (h : C.Rel a b) (hc : C.Good c) :
    C.Rel (a*c) (b*c) := by
  rw [Rel, ← MF.sub_mul]
  exact Small.mul_right h hc
theorem Rel.mul_left {c : MF R k m} (h : C.Rel a b) (hc : C.Good c) :
    C.Rel (c*a) (c*b) := by
  rw [Rel, ← MF.mul_sub]
  exact Small.mul_left h hc

end Control

namespace Proj
variable {C : Control R}

theorem idem' (X : Proj C) : C.Rel (X.e*X.e) X.e := X.idem
@[simp] theorem idem_eq [C.Exact] (X : Proj C) : X.e*X.e = X.e := X.idem'.eq

/-- Free object on an admissible shape. -/
@[instance_reducible] def free (C : Control R) (m : I → Shape) (hm : C.Size m) : Proj C :=
  ⟨m, 1, C.good_one hm, .of_zero hm hm (by simp)⟩

end Proj
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
