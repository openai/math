module
public import OAI.NumberTheory.RankCircuits.Place
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Scored bases at a finite place -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Graph.Song

open OAI.NumberTheory.RankCircuits
open scoped Classical

variable {K R : Type} [Field K] [Fintype R] [DecidableEq R]

/-- Non-archimedean log-price. -/
structure Cost (K : Type) [Field K] where
  v : FinPlace K
  h : ℝ
  pos : 0 < h

namespace Cost

variable (C : Cost K)

def val (x : K) : ℝ := Real.log ‖C.v.2 x‖ / C.h

def Pay (x : K) (b : ℝ) : Prop := x ≠ 0 → C.val x ≤ b

@[simp] lemma val_zero : C.val 0 = 0 := by simp [val]
@[simp] lemma val_one : C.val 1 = 0 := by simp [val]
@[simp] lemma val_neg (x : K) : C.val (-x) = C.val x := by simp [val]
lemma norm_pos {x : K} (hx : x ≠ 0) : 0 < ‖C.v.2 x‖ := norm_pos_iff.mpr ((map_ne_zero _).mpr hx)
lemma val_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : C.val (x * y) = C.val x + C.val y := by
  rw [val, map_mul, norm_mul, Real.log_mul (C.norm_pos hx).ne' (C.norm_pos hy).ne', add_div]; rfl
lemma val_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : C.val (x / y) = C.val x - C.val y := by
  rw [val, map_div₀, norm_div, Real.log_div (C.norm_pos hx).ne' (C.norm_pos hy).ne', sub_div]; rfl

@[simp] lemma pay_zero (a : ℝ) : C.Pay 0 a := fun h => (h rfl).elim
@[simp] lemma pay_one {a : ℝ} : C.Pay 1 a ↔ 0 ≤ a := by simp [Pay]

variable {C} {x y : K} {a b : ℝ}
lemma Pay.mono (h : C.Pay x a) (hab : a ≤ b) : C.Pay x b := fun ne => (h ne).trans hab
lemma Pay.neg (h : C.Pay x a) : C.Pay (-x) a := by simpa [Pay] using h
lemma Pay.mul (h : C.Pay x a) (g : C.Pay y b) : C.Pay (x * y) (a + b) := by
  intro ne
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp ne
  rw [C.val_mul hx hy]
  exact add_le_add (h hx) (g hy)
lemma pay_iff : C.Pay x a ↔ ‖C.v.2 x‖ ≤ Real.exp (a * C.h) := by
  by_cases hx : x = 0
  · simp [hx, (Real.exp_pos _).le]
  · simp [Pay, val, hx, div_le_iff₀ C.pos, Real.log_le_iff_le_exp (C.norm_pos hx)]

lemma Pay.add (h : C.Pay x a) (g : C.Pay y a) : C.Pay (x + y) a := by
  rw [pay_iff] at *
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h g)

lemma pay_sum {I : Type*} {x : I → K} (s : Finset I) (h : ∀ i, C.Pay (x i) a) :
    C.Pay (∑ i ∈ s, x i) a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi]; exact (h _).add ih
lemma pay_prod {I : Type*} {x : I → K} {a : I → ℝ} (s : Finset I)
    (h : ∀ i, C.Pay (x i) (a i)) : C.Pay (∏ i ∈ s, x i) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi]; exact (h _).mul ih

variable (C)

/-- Weighted integral coefficients (a target, b source). -/
def Bound (a b : R → ℝ) (M : Matrix R R K) : Prop :=
  ∀ i j, C.Pay (M i j) (a i - b j)

omit [Fintype R] in
lemma bound_one {a b : R → ℝ} : C.Bound a b 1 ↔ ∀ i, b i ≤ a i := by
  constructor
  · exact fun h i => by simpa using h i i
  · intro h i j
    by_cases e : i = j <;> simp [Matrix.one_apply, e, h]

variable {C} {a b c : R → ℝ} {M N : Matrix R R K}

omit [DecidableEq R] in
lemma Bound.mul (h : C.Bound a b M) (g : C.Bound b c N) : C.Bound a c (M * N) := by
  intro i k
  rw [Matrix.mul_apply]
  exact pay_sum _ fun j => ((h i j).mul (g j k)).mono (by linarith)

lemma Bound.det (h : C.Bound a b M) :
    C.Pay M.det (∑ i, a i - ∑ i, b i) := by
  rw [Matrix.det_apply]
  apply pay_sum
  intro σ
  have h' := pay_prod Finset.univ fun i => h (σ i) i
  rw [Finset.sum_sub_distrib, Equiv.sum_comp] at h'
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e
  · simpa [e] using h'
  · simpa [e] using h'.neg

end Cost

/-- Scored column basis. -/
structure Flat (K R : Type) [Field K] [Fintype R] [DecidableEq R] where
  mat : Matrix R R K
  det : mat.det ≠ 0
  wt : R → ℝ

namespace Flat
variable (x y z : Flat K R)

def inv := x.mat⁻¹
lemma unit : IsUnit x.mat.det := isUnit_iff_ne_zero.mpr x.det
@[simp] lemma mul_inv : x.mat * x.inv = 1 := Matrix.mul_nonsing_inv _ x.unit
@[simp] lemma inv_mul : x.inv * x.mat = 1 := Matrix.nonsing_inv_mul _ x.unit

/-- Columns y in coordinates x. -/
def trans := x.inv * y.mat
@[simp] lemma mul_trans : x.mat * x.trans y = y.mat := by simp [trans, ← mul_assoc]
@[simp] lemma trans_self : x.trans x = 1 := inv_mul x
@[simp] lemma trans_mul : x.trans y * y.trans z = x.trans z := by
  rw [trans, mul_assoc, mul_trans, trans]

abbrev set (b : R → ℝ) : Flat K R := {x with wt := b}
abbrev shift (r : ℝ) : Flat K R := x.set (fun i => x.wt i + r)

abbrev std (K R : Type) [Field K] [Fintype R] [DecidableEq R] (r : ℝ) : Flat K R where
  mat := 1
  det := by simp
  wt _ := r

@[simp] lemma trans_std (r) : x.trans (std K R r) = x.inv := by simp [trans]
@[simp] lemma std_trans (r) : (std K R r).trans x = x.mat := by simp [trans, inv]

end Flat

namespace Cost

variable (C : Cost K)

/-- x scored columns fit in y's lattice. -/
def Fits (x y : Flat K R) : Prop := C.Bound y.wt x.wt (y.trans x)

def Same (x y : Flat K R) : Prop := C.Fits x y ∧ C.Fits y x

def vol (x : Flat K R) : ℝ := C.val x.mat.det + ∑ i, x.wt i

lemma fits_of_eq {x y : Flat K R} (h : x.mat = y.mat) : C.Fits x y ↔ ∀ i, x.wt i ≤ y.wt i := by
  rw [Fits, Flat.trans, h, Flat.inv_mul, bound_one]

lemma Fits.refl (x : Flat K R) : C.Fits x x := (C.fits_of_eq rfl).mpr fun _ => le_rfl
lemma Same.refl (x : Flat K R) : C.Same x x := ⟨.refl _ _, .refl _ _⟩

variable {C} {x y z : Flat K R}

lemma Fits.trans (h : C.Fits x y) (g : C.Fits y z) : C.Fits x z := by
  simpa [Fits] using Bound.mul g h

lemma Fits.shift (h : C.Fits x y) (r : ℝ) : C.Fits (x.shift r) (y.shift r) :=
  fun i j => (h i j).mono (by change _ ≤ y.wt i + r - (x.wt j + r); linarith)

lemma Same.symm (h : C.Same x y) : C.Same y x := ⟨h.2,h.1⟩
lemma Same.trans (h : C.Same x y) (g : C.Same y z) : C.Same x z :=
  ⟨h.1.trans g.1, g.2.trans h.2⟩

lemma Fits.vol (h : C.Fits x y) : C.vol x ≤ C.vol y := by
  have e := congrArg Matrix.det (y.mul_trans x)
  rw [Matrix.det_mul] at e
  have ne := (mul_ne_zero_iff.mp (e.symm ▸ x.det)).2
  rw [Cost.vol, Cost.vol, ← e, C.val_mul y.det ne]
  linarith [Bound.det h ne]

lemma Same.vol (h : C.Same x y) : C.vol x = C.vol y := le_antisymm h.1.vol h.2.vol

lemma Fits.of_eq (h : x.mat = y.mat) (g : ∀ i, x.wt i ≤ y.wt i) : C.Fits x y :=
  (C.fits_of_eq h).mpr g

structure Lub (C : Cost K) (x y z : Flat K R) : Prop where
  left : C.Fits x z
  right : C.Fits y z
  least {w} : C.Fits x w → C.Fits y w → C.Fits z w

lemma lub_of_same {b : R → ℝ} (hx : C.Same x z) (hy : C.Same y (z.set b)) :
    C.Lub x y (z.set (fun i => max (z.wt i) (b i))) where
  left := hx.1.trans (.of_eq rfl fun _ => le_max_left ..)
  right := hy.1.trans (.of_eq rfl fun _ => le_max_right ..)
  least h g i j := by
    rcases le_total (z.wt j) (b j) with e|e
    · exact (hy.2.trans g i j).mono (by simp [max_eq_right e])
    · exact (hx.2.trans h i j).mono (by simp [max_eq_left e])

end Cost

/-! Volume of a join via a column basis. -/

namespace Selection

variable (x y : Flat K R)

def mat (f : R → Bool × R) : Matrix R R K :=
  Matrix.of fun i j => (if (f j).1 then y else x).mat i (f j).2

def wt (f : R → Bool × R) (j : R) : ℝ :=
  (if (f j).1 then y else x).wt (f j).2

abbrev Good (f : R → Bool × R) := (mat x y f).det ≠ 0

abbrev left (R : Type) : R → Bool × R := fun i => (false,i)

lemma good_left : Good x y (left R) := x.det

variable {x y} {f : R → Bool × R}

abbrev flat (h : Good x y f) : Flat K R := ⟨mat x y f, h, wt x y f⟩

lemma fits {C : Cost K} {z : Flat K R} (hx : C.Fits x z) (hy : C.Fits y z) (h : Good x y f) :
    C.Fits (flat h) z := by
  intro i j
  have he : z.trans (flat h) i j = z.trans (if (f j).1 then y else x) i (f j).2 := rfl
  rw [he]
  change C.Pay _ (_ - (if (f j).1 then y else x).wt _)
  split
  · exact hy _ _
  · exact hx _ _

variable (x y)

lemma mat_update (i : R) (b : Bool × R) :
    mat x y (Function.update f i b) =
      (mat x y f).updateCol i ((if b.1 then y else x).mat.col b.2) := by
  ext a j
  by_cases h : j = i <;> simp [h, mat]

lemma wt_update (i : R) (b : Bool × R) :
    ∑ j, wt x y (Function.update f i b) j =
      (if b.1 then y else x).wt b.2 - wt x y f i + ∑ j, wt x y f j := by
  rw [← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp [wt]
  · intro j _ h; simp [wt,h]
  · simp

variable {x y}

lemma det_update (h : Good x y f) (i : R) (b : Bool × R) :
    (mat x y (Function.update f i b)).det =
      (flat h).trans (if b.1 then y else x) i b.2 * (mat x y f).det := by
  let c := ((flat h).trans (if b.1 then y else x)).col b.2
  rw [mat_update]
  refine Eq.trans ?_ (Matrix.det_updateCol_sum (mat x y f) i c)
  congr 2
  funext k
  simpa [Matrix.mul_apply, c, mul_comm] using
    congrArg (fun M => M k b.2) ((flat h).mul_trans (if b.1 then y else x)).symm

lemma goodNonempty (x y : Flat K R) : Nonempty {f // Good x y f} := ⟨⟨_,good_left x y⟩⟩

lemma exists_lub (C : Cost K) (x y : Flat K R) :
    ∃ f, ∃ (h : Good x y f), C.Lub x y (flat h) := by
  have := goodNonempty x y
  obtain ⟨⟨f,h⟩, top⟩ :=
    Finite.exists_max (fun g : {f // Good x y f} => C.vol (flat g.property))
  have dom (b : Bool) : C.Fits (if b then y else x) (flat h) := by
    intro i j ne
    have g : Good x y (Function.update f i (b,j)) := by
      rw [Good, det_update h]
      exact mul_ne_zero ne h
    have t := top ⟨_,g⟩
    change C.val (mat x y _).det + ∑ j, wt x y _ j ≤
      C.val (mat x y f).det + ∑ j, wt x y f j at t
    rw [det_update h, C.val_mul ne h, wt_update] at t
    change C.val _ ≤ wt x y f i - _
    linarith
  exact ⟨_,h,dom false,dom true,fun hx hy => fits hx hy h⟩

end Selection
end OAI.NumberTheory.BSD.RADCOM.Graph.Song
