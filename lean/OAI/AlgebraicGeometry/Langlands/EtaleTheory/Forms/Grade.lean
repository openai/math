module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms
public import Mathlib.Algebra.Module.Submodule.Defs

/-!
# Grading on forms
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms

variable {R A : Type} [CommRing R] [CommRing A] (f : R →+* A)

def proj (n : ℕ) : Forms f →+ Forms f :=
  lift f (fun a l => if l.length = n then sym f a l else 0) (by
    constructor
    all_goals
      intros
      try simp only [List.length_append, List.length_cons]
      split
      case isFalse => simp
    · apply (good f).add
    · apply (good f).sum
    · apply (good f).prod
    · apply (good f).const
    · apply (good f).alt)

lemma proj_sym (n : ℕ) (a : A) (l : List A) :
    proj f n (sym f a l) = if l.length = n then sym f a l else 0 := lift_sym ..

lemma proj_smul (n : ℕ) (a : A) (x : Forms f) :
    proj f n (a • x) = a • proj f n x := by
  induction x using induction with
  | sym => rw [smul_sym, proj_sym, proj_sym]; split <;> simp [smul_sym]
  | add _ _ ih jh => rw [smul_add, map_add, map_add, smul_add, ih, jh]

def grade (n : ℕ) : Submodule A (Forms f) where
  carrier := {x | proj f n x = x}
  add_mem' hx hy := (map_add _ _ _).trans (congrArg₂ (·+·) hx hy)
  zero_mem' := map_zero _
  smul_mem' a _ hx := (proj_smul ..).trans (congrArg (a • ·) hx)

variable {f} {n m : ℕ} {x y : Forms f}

lemma mem_grade : x ∈ grade f n ↔ proj f n x = x := Iff.rfl

lemma sym_mem (f : R →+* A) (a : A) (l : List A) (h : l.length = n) :
    sym f a l ∈ grade f n := by rw [mem_grade, proj_sym, ite_eq_left h]

lemma proj_mem (x : Forms f) : proj f n x ∈ grade f n := by
  induction x using induction with
  | sym =>
    rw [proj_sym]; split
    · exact sym_mem _ _ _ ‹_›
    · exact (grade f n).zero_mem
  | add _ _ ih jh => rw [map_add]; exact (grade f n).add_mem ih jh

@[elab_as_elim]
lemma grade_induction {P : ∀ x, x ∈ grade f n → Prop} (x) (hx : x ∈ grade f n)
    (sym : ∀ a l h, P (sym f a l) (sym_mem _ _ _ h))
    (add : ∀ x y hx hy, P x hx → P y hy → P (x+y) ((grade f n).add_mem hx hy)) :
    P x hx := by
  suffices ∀ z, P (proj f n z) (proj_mem z) by
    simpa only [mem_grade.mp hx] using this x
  intro z
  induction z using induction with
  | sym a l =>
    by_cases h : l.length = n
    · simpa only [proj_sym, ite_eq_left h] using sym a l h
    · simpa only [proj_sym, ite_eq_right h, sym_zero] using sym 0 (List.replicate n 0) (by simp)
  | add x y ih jh => simpa only [map_add] using add _ _ _ _ ih jh

lemma mul_mem_grade (hx : x ∈ grade f n) (hy : y ∈ grade f m) :
    x * y ∈ grade f (n+m) := by
  induction x, hx using grade_induction with
  | sym a l h =>
    induction y, hy using grade_induction with
    | sym _ _ h' =>
      rw [sym_mul_sym]
      apply sym_mem
      rw [List.length_append, h, h']
    | add _ _ _ _ ih jh => rw [mul_add]; exact (grade f _).add_mem ih jh
  | add _ _ _ _ ih jh => rw [add_mul]; exact (grade f _).add_mem ih jh

lemma C_mem (f : R →+* A) (a : A) : C f a ∈ grade f 0 := sym_mem f a [] rfl

lemma one_mem_grade (f : R →+* A) : (1 : Forms f) ∈ grade f 0 := C_mem f 1

lemma D_mem (f : R →+* A) (a : A) : D f a ∈ grade f 1 := sym_mem f 1 [a] rfl

lemma d_mem (hx : x ∈ grade f n) : d f x ∈ grade f (n+1) := by
  induction x, hx using grade_induction with
  | sym _ _ h =>
    rw [d_sym]
    apply sym_mem
    rw [List.length_cons, h]
  | add _ _ _ _ ih jh => rw [map_add]; exact (grade f _).add_mem ih jh

lemma D_comm (a : A) (hx : x ∈ grade f n) :
    D f a * x = ((-1 : ℤ)^n) • (x * D f a) := by
  induction x, hx using grade_induction with
  | sym _ _ h => rw [D_sym_comm, h]
  | add _ _ _ _ ih jh => rw [mul_add, ih, jh, add_mul, smul_add]

lemma graded_comm (hx : x ∈ grade f n) (hy : y ∈ grade f m) :
    x * y = ((-1 : ℤ)^(n*m)) • (y * x) := by
  induction x, hx using grade_induction with
  | sym a l h =>
    subst n
    induction l with
    | nil => simp [sym_nil, C_comm]
    | cons b l ih =>
      rw [← D_sym, mul_assoc, ih, mul_smul_comm, ← mul_assoc, D_comm b hy,
        smul_mul_assoc, smul_smul, ← pow_add, mul_assoc,
        List.length_cons, add_mul, one_mul]
  | add _ _ _ _ ih jh => rw [add_mul, ih, jh, mul_add, smul_add]

lemma d_mul (hx : x ∈ grade f n) (y : Forms f) :
    d f (x * y) = d f x * y + ((-1 : ℤ)^n) • (x * d f y) := by
  induction x, hx using grade_induction with
  | sym _ _ h => rw [d_sym_mul, h]
  | add _ _ _ _ ih jh =>
    rw [add_mul, map_add, ih, jh, map_add, add_mul, add_mul, smul_add,
      add_add_add_comm]

/-- Constant projection. -/
def coeff (f : R →+* A) : Forms f →+ A :=
  lift f (fun a l => if l.length = 0 then a else 0) (by
    constructor
    · intros; split <;> simp
    all_goals simp)

lemma coeff_C (f : R →+* A) (a : A) : coeff f (C f a) = a := by
  change coeff f (sym f a []) = _
  simp [coeff]

lemma C_injective (f : R →+* A) : Function.Injective (C f) :=
  Function.LeftInverse.injective (coeff_C f)

lemma C_coeff (x : Forms f) : C f (coeff f x) = proj f 0 x := by
  induction x using induction with
  | sym a l => cases l <;> simp [coeff, proj_sym, ← sym_nil]
  | add _ _ ih jh => rw [map_add, map_add, map_add, ih, jh]

lemma range_C (hx : x ∈ grade f 0) : ∃ a, C f a = x :=
  ⟨coeff f x, (C_coeff x).trans (mem_grade.mp hx)⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms
