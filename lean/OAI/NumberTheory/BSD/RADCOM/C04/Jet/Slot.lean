module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite jet slots
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

@[ext]
structure Slot (ι : Type) where
  span : ι → ℝ
  deg : ι → ℕ
  aux : ℕ

namespace Slot
variable {ι : Type} (s : Slot ι)

/-- Needs `[Fintype ι] [DecidableEq ι]` to realize a `Fintype` instance. -/
abbrev idx := Fin s.aux × ((i : ι) → Fin (s.deg i))

lemma card_idx [Fintype ι] [DecidableEq ι] :
    Fintype.card s.idx = s.aux * ∏ i, s.deg i := by
  simp [idx, Fintype.card_pi]

/-- Midpoint coordinate on `(0,a)`. -/
def mid (a : ℝ) {n : ℕ} (j : Fin n) : ℝ := a * ((j.val : ℝ) + 1 / 2) / n

def pos (i : ι) (j : Fin (s.deg i)) : ℝ := mid (s.span i) j

def ages (x : s.idx) (i : ι) : ℝ := s.pos i (x.2 i)

end Slot

/-- Coordinates varying along the internal (innermost) ultrafilter. -/
@[ext]
structure Shape (ι : Type) where
  span : ι → ℝ
  deg : ℕ → ι → ℕ
  aux : ℕ → ℕ

namespace Shape
variable {ι : Type} (s : Shape ι)

@[instance_reducible]
def slot (k : ℕ) : Slot ι := ⟨s.span, s.deg k, s.aux k⟩

@[simp] lemma span_slot (k : ℕ) : (s.slot k).span = s.span := rfl

end Shape

namespace Slot
variable {ι : Type} (s : Slot ι)

lemma mid_strictMono {a : ℝ} (ha : 0 < a) (n : ℕ) :
    StrictMono (mid a (n := n)) := by
  intro j k h
  have hn := j.pos
  have : (j.val : ℝ) < (k.val : ℝ) := by exact_mod_cast (Fin.lt_def.mp h)
  unfold mid
  gcongr

lemma mid_mem {a : ℝ} (ha : 0 < a) {n : ℕ} (j : Fin n) : mid a j ∈ Set.Ioo 0 a := by
  have hn := j.pos
  unfold mid
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    apply mul_lt_mul_of_pos_left _ ha
    have : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    linarith

lemma pos_strictMono (i : ι) (ha : 0 < s.span i) : StrictMono (s.pos i) := mid_strictMono ha _

lemma pos_mem (i : ι) (ha : 0 < s.span i) (j) : s.pos i j ∈ Set.Ioo 0 (s.span i) :=
  mid_mem ha j

variable [Fintype ι] {R : Type*} [CommRing R]

abbrev Ops (R : Type*) := (i : ι) → Matrix (Fin (s.deg i)) (Fin (s.deg i)) R

/-- Section-wise matrix tensor. -/
def prod (A : s.Ops R) : Matrix s.idx s.idx R :=
  Matrix.of fun x y => if x.1 = y.1 then ∏ i, A i (x.2 i) (y.2 i) else 0

lemma prod_apply (A : s.Ops R) (x y : s.idx) :
    s.prod A x y = if x.1 = y.1 then ∏ i, A i (x.2 i) (y.2 i) else 0 := rfl

/-- Space of rows selected by age. -/
def row (A : s.Ops R) (U : Set (ι → ℝ)) : Submodule R (s.idx → R) :=
  Submodule.span R ((s.prod A) '' {x | s.ages x ∈ U})

lemma prod_one : s.prod (R := R) (fun _ => 1) = 1 := by
  ext ⟨a, u⟩ ⟨b, v⟩
  simp [prod_apply, Matrix.one_apply, Finset.prod_ite_zero, funext_iff, ite_and]

variable [DecidableEq ι]

lemma prod_mul (A B : s.Ops R) :
    s.prod (fun i => A i * B i) = s.prod A * s.prod B := by
  ext ⟨a, u⟩ ⟨b, v⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem a (by simp)]
  · by_cases h : a = b
    · simp only [prod_apply, h, ↓reduceIte, Matrix.mul_apply]
      rw [Fintype.prod_sum]
      simp only [Finset.prod_mul_distrib]
    · simp [prod_apply, h]
  intro c _ hc
  simp [prod_apply, Ne.symm hc]

lemma prod_mul_prod_inv {A : s.Ops R} (h : ∀ i, IsUnit (A i)) :
    s.prod A * s.prod (fun i => (A i)⁻¹) = 1 := by
  rw [← prod_mul]
  have H (i) := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (h i))
  simp only [H, prod_one]

lemma prod_isUnit {A : s.Ops R} (h : ∀ i, IsUnit (A i)) : IsUnit (s.prod A) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact Matrix.isUnit_det_of_right_inverse (s.prod_mul_prod_inv h)

lemma inv_prod {A : s.Ops R} (h : ∀ i, IsUnit (A i)) :
    (s.prod A)⁻¹ = s.prod (fun i => (A i)⁻¹) :=
  Matrix.inv_eq_right_inv (s.prod_mul_prod_inv h)

end Slot

end OAI.NumberTheory.BSD.RADCOM.Jet
