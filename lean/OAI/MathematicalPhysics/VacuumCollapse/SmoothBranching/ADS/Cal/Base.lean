module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Ring

/-!
# Local scalar calculus for tensor computations

Common interface for ordinary smooth real germs, and the arc calculus over the zoom
field. We need coordinates (and changes thereof) on the **real** field `F`, but some
dependent variables can have values in its complexification. So, distinguish `Spots F E`
(codomain `E`) from `Streets F` (real geometry). Use assumptions

    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Streets F] [Spots F F] [City F] [Laws F F]

and for another codomain `E` also

    [Field E] [Algebra F E] [Spots F E] [Laws F E]

The optional `Factor F E` law (e.g. `Factor F F`) allows smooth division of a function
vanishing on a coordinate hyperplane.

This is for the local computations only; analytic existence/uniqueness and estimates
necessarily use more specialized tools.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal

set_option autoImplicit false

@[expose] public section

open Filter

/-- Scalar local calculus. -/
class Spots (F E : Type) where
  /-- Smooth near `x`. -/
  nice {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → F) → E) (x : ι → F) : Prop
  /-- Partial derivative (meaningful for `nice f x`). -/
  D {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (f : (ι → F) → E) (x : ι → F) : E

class Streets (F : Type) where
  /-- Neighborhood filter of a point. -/
  hood {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → F) : Filter (ι → F)
  /-- Square root of absolute value. -/
  rt : F → F

export Spots (nice D)
export Streets (hood rt)

section
variable {F E : Type} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev niceV [Spots F E] {α : Type} (f : (ι → F) → (α → E)) (x : ι → F) : Prop :=
  ∀ i, nice (fun y => f y i) x

abbrev niceM [Spots F E] {α β : Type} (f : (ι → F) → Matrix α β E) (x : ι → F) : Prop :=
  ∀ i j, nice (fun y => f y i j) x

end

/-- Domain and real-order laws. -/
class City (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Streets F] [Spots F F] : Prop where
  hood_self {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {p : (ι → F) → Prop} :
    (∀ᶠ y in hood x, p y) → p x
  hood_hood {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {p : (ι → F) → Prop} :
    (∀ᶠ y in hood x, p y) → ∀ᶠ y in hood x, ∀ᶠ z in hood y, p z
  nice_proj {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} (i : ι) :
    nice (fun y => y i) x
  D_proj {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} (i j : ι) :
    D i (fun y => y j) x = if i = j then 1 else 0
  tendsto_hood {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F}
      {κ : Type} [Fintype κ] [DecidableEq κ] {f : (ι → F) → (κ → F)} :
    niceV f x → Tendsto f (hood x) (hood (f x))
  eventually_pos {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F}
      {f : (ι → F) → F} :
    nice f x → 0 < f x → ∀ᶠ y in hood x, 0 < f y
  rt_nonneg (a : F) : 0 ≤ rt a
  rt_sq (a : F) : rt a ^ 2 = |a|
  nice_rt {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {f : (ι → F) → F} :
    nice f x → f x ≠ 0 → nice (fun y => rt (f y)) x

export City (hood_self hood_hood nice_proj D_proj tendsto_hood rt_nonneg rt_sq nice_rt)

/-- Local-calculus laws. -/
class Laws (F E : Type) [Field F] [Field E] [Algebra F E]
    [Streets F] [Spots F F] [Spots F E] : Prop where
  congr {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {f g : (ι → F) → E} :
    nice f x → f =ᶠ[hood x] g → nice g x
  D_congr {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {f g : (ι → F) → E} :
    nice f x → f =ᶠ[hood x] g → ∀ i, D i f x = D i g x
  eventually {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {f : (ι → F) → E} :
    nice f x → ∀ᶠ y in hood x, nice f y
  eventually_ne {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {f : (ι → F) → E} :
    nice f x → f x ≠ 0 → ∀ᶠ y in hood x, f y ≠ 0
  nice_const {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} (a : E) :
    nice (fun _ => a) x
  D_const {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} (i : ι) (a : E) :
    D i (fun _ => a) x = 0
  add {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {f g : (ι → F) → E} :
    nice f x → nice g x → nice (fun y => f y + g y) x
  mul {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {f g : (ι → F) → E} :
    nice f x → nice g x → nice (fun y => f y * g y) x
  D_add {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {f g : (ι → F) → E} :
    nice f x → nice g x → ∀ i, D i (fun y => f y + g y) x = D i f x + D i g x
  D_mul {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {f g : (ι → F) → E} :
    nice f x → nice g x → ∀ i, D i (fun y => f y * g y) x = D i f x * g x + f x * D i g x
  inv {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {f : (ι → F) → E} :
    nice f x → f x ≠ 0 → nice (fun y => (f y)⁻¹) x
  diff {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {f : (ι → F) → E} :
    nice f x → ∀ i, nice (D i f) x
  D_comm {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {f : (ι → F) → E} :
    nice f x → ∀ i j, D i (D j f) x = D j (D i f) x
  comp {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F}
      {κ : Type} [Fintype κ] [DecidableEq κ] {f : (κ → F) → E} {g : (ι → F) → κ → F} :
    nice f (g x) → niceV g x → nice (fun y => f (g y)) x
  D_comp {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F}
      {κ : Type} [Fintype κ] [DecidableEq κ] {f : (κ → F) → E} {g : (ι → F) → κ → F} :
    nice f (g x) → niceV g x →
      ∀ i, D i (fun y => f (g y)) x = ∑ j, D i (fun y => g y j) x • D j f (g x)
  nice_map {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {f : (ι → F) → F} :
    nice f x → nice (fun y => algebraMap F E (f y)) x
  D_map {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {f : (ι → F) → F} :
    nice f x → ∀ i, D i (fun y => algebraMap F E (f y)) x = algebraMap F E (D i f x)

export Laws (D_congr nice_const D_const D_add D_mul D_comm D_comp nice_map D_map)

namespace Spots.nice
export Laws (congr eventually eventually_ne add mul inv diff comp)
export City (eventually_pos)
end Spots.nice

/-- Smooth division by a coordinate when the function vanishes on its local zero set. -/
class Factor (F E : Type) [Field F] [Field E] [Algebra F E]
    [Streets F] [Spots F F] [Spots F E] : Prop where
  factor {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {f : (ι → F) → E} {i : ι} :
    nice f x → x i = 0 → (∀ᶠ y in hood x, y i = 0 → f y = 0) →
    ∃ g, nice g x ∧ (f =ᶠ[hood x] fun y => y i • g y)

section
variable {F E : Type} [Field F] [Field E] [Algebra F E]
  [Streets F] [Spots F F] [Spots F E] [Laws F E]
  {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {f g : (ι → F) → E}

theorem Spots.nice.neg (hf : nice f x) : nice (fun y => -f y) x := by
  simpa only [neg_one_mul] using (nice_const (-1 : E)).mul hf

theorem D_neg (hf : nice f x) (i : ι) :
    D i (fun y => -f y) x = -D i f x := by
  simpa only [neg_one_mul, D_const, zero_mul, zero_add] using D_mul (nice_const (-1 : E)) hf i

theorem Spots.nice.sub (hf : nice f x) (hg : nice g x) : nice (fun y => f y - g y) x := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem D_sub (hf : nice f x) (hg : nice g x) (i : ι) :
    D i (fun y => f y - g y) x = D i f x - D i g x := by
  simp only [sub_eq_add_neg, D_add hf hg.neg, D_neg hg]

theorem D_const_mul (a : E) (hf : nice f x) (i : ι) :
    D i (fun y => a * f y) x = a * D i f x := by
  rw [D_mul (nice_const a) hf, D_const, zero_mul, zero_add]

theorem Spots.nice.pow (hf : nice f x) (n : ℕ) : nice (fun y => f y ^ n) x := by
  induction n with
  | zero => simp only [pow_zero]; exact nice_const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem D_pow (hf : nice f x) (n : ℕ) (i : ι) :
    D i (fun y => f y ^ n) x = n * f x ^ (n - 1) * D i f x := by
  induction n with
  | zero => simp only [pow_zero, D_const, Nat.cast_zero, zero_mul]
  | succ n ih =>
    simp only [pow_succ, D_mul (hf.pow n) hf, ih, Nat.succ_sub_one, Nat.cast_succ]
    cases n <;> simp only [pow_succ, Nat.succ_sub_one, Nat.cast_zero] <;> ring

theorem Spots.nice.div (hf : nice f x) (hg : nice g x) (h : g x ≠ 0) :
    nice (fun y => f y / g y) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

theorem D_div (hf : nice f x) (hg : nice g x) (h : g x ≠ 0) (i : ι) :
    D i (fun y => f y / g y) x =
      (D i f x * g x - f x * D i g x) / g x ^ 2 := by
  have he : f =ᶠ[hood x] fun y => (f y / g y) * g y :=
    (hg.eventually_ne h).mono fun _ hy => (div_mul_cancel₀ _ hy).symm
  rw [D_congr hf he, D_mul (hf.div hg h) hg, eq_div_iff (pow_ne_zero _ h), add_mul,
    mul_right_comm (_ / g x), div_mul_cancel₀ _ h, add_sub_cancel_right, pow_two, mul_assoc]

theorem D_inv (hf : nice f x) (h : f x ≠ 0) (i : ι) :
    D i (fun y => (f y)⁻¹) x = -D i f x / f x ^ 2 := by
  simpa only [one_div, D_const, zero_mul, zero_sub, one_mul] using D_div (nice_const 1) hf h i

theorem Spots.nice.smul {a : (ι → F) → F} (ha : nice a x) (hf : nice f x) :
    nice (fun y => a y • f y) x := by
  simp only [Algebra.smul_def]
  exact (nice_map ha).mul hf

theorem D_smul {a : (ι → F) → F} (ha : nice a x) (hf : nice f x) (i : ι) :
    D i (fun y => a y • f y) x = D i a x • f x + a x • D i f x := by
  simp only [Algebra.smul_def, D_mul (nice_map ha) hf, D_map ha]

variable {α : Type*} {s : Finset α} {f : (ι → F) → α → E}

theorem nice_sum' (h : ∀ i ∈ s, nice (fun y => f y i) x) :
    nice (fun y => ∑ i ∈ s, f y i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact nice_const _
  | @insert a s ha ih =>
    simp only [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert ha]
    exact h.1.add (ih h.2)

theorem D_sum' (h : ∀ i ∈ s, nice (fun y => f y i) x) (j : ι) :
    D j (fun y => ∑ i ∈ s, f y i) x = ∑ i ∈ s, D j (fun y => f y i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, D_const]
  | @insert a s ha ih =>
    simp only [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert ha]
    rw [D_add h.1 (nice_sum' h.2), ih h.2]

theorem nice_sum (h : ∀ i, nice (fun y => f y i) x) :
    nice (fun y => ∑ i ∈ s, f y i) x :=
  nice_sum' fun i _ => h i

theorem D_sum (h : ∀ i, nice (fun y => f y i) x) (j : ι) :
    D j (fun y => ∑ i ∈ s, f y i) x = ∑ i ∈ s, D j (fun y => f y i) x :=
  D_sum' (fun i _ => h i) j

theorem nice_prod' (h : ∀ i ∈ s, nice (fun y => f y i) x) :
    nice (fun y => ∏ i ∈ s, f y i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact nice_const _
  | @insert a s ha ih =>
    simp only [Finset.forall_mem_insert] at h
    simp only [Finset.prod_insert ha]
    exact h.1.mul (ih h.2)

theorem nice_prod (h : ∀ i, nice (fun y => f y i) x) :
    nice (fun y => ∏ i ∈ s, f y i) x :=
  nice_prod' fun i _ => h i

end

section
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Streets F] [Spots F F] [City F]

theorem rt_ne {a : F} (ha : a ≠ 0) : rt a ≠ 0 := fun h =>
  (abs_ne_zero.mpr ha) (by rw [← rt_sq, h, sq, zero_mul])

theorem rt_pos {a : F} (ha : a ≠ 0) : 0 < rt a :=
  (rt_nonneg _).lt_of_ne (rt_ne ha).symm

theorem rt_mul (a b : F) : rt (a * b) = rt a * rt b :=
  (sq_eq_sq₀ (rt_nonneg _) (mul_nonneg (rt_nonneg _) (rt_nonneg _))).mp
    (by rw [mul_pow, rt_sq, rt_sq, rt_sq, abs_mul])

theorem rt_neg (a : F) : rt (-a) = rt a :=
  (sq_eq_sq₀ (rt_nonneg _) (rt_nonneg _)).mp (by rw [rt_sq, rt_sq, abs_neg])

theorem rt_sq_abs (a : F) : rt (a ^ 2) = |a| := by rw [sq, rt_mul, ← sq, rt_sq]

theorem rt_one : rt (1 : F) = 1 := by simpa only [one_pow, abs_one] using rt_sq_abs (1 : F)

variable [Laws F F] {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {f : (ι → F) → F}

theorem Spots.nice.abs (hf : nice f x) (h : f x ≠ 0) : nice (fun y => |f y|) x := by
  simpa only [rt_sq] using (nice_rt hf h).pow 2

theorem D_abs (hf : nice f x) (h : f x ≠ 0) (i : ι) :
    D i (fun y => |f y|) x = |f x| * D i f x / f x := by
  rw [eq_div_iff h]
  rcases lt_or_gt_of_ne h with hneg | hpos
  · have he : (fun y => -f y) =ᶠ[hood x] (fun y => |f y|) :=
      (hf.neg.eventually_pos (neg_pos.mpr hneg)).mono
        fun _ hy => (abs_of_neg (neg_pos.mp hy)).symm
    rw [← D_congr hf.neg he, D_neg hf, abs_of_neg hneg, neg_mul, neg_mul, mul_comm]
  · have he : f =ᶠ[hood x] fun y => |f y| :=
      (hf.eventually_pos hpos).mono fun _ hy => (abs_of_pos hy).symm
    rw [← D_congr hf he, abs_of_pos hpos, mul_comm]

theorem D_rt (hf : nice f x) (h : f x ≠ 0) (i : ι) :
    D i (fun y => rt (f y)) x = rt (f x) * D i f x / (2 * f x) := by
  have q : 2 * rt (f x) * D i (fun y => rt (f y)) x = |f x| * D i f x / f x := by
    simpa only [rt_sq, D_abs hf h, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      using (D_pow (nice_rt hf h) 2 i).symm
  rw [eq_div_iff (mul_ne_zero two_ne_zero h)]
  rw [eq_div_iff h, ← rt_sq, sq, mul_assoc (rt (f x))] at q
  apply mul_left_cancel₀ (rt_ne h)
  rw [← q]
  ring

end

section
variable {F E : Type} [Field F] [Field E] [Algebra F E]
  [Streets F] [Spots F F] [Spots F E] [Laws F E]
  {ι κ α β γ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {x : ι → F}

open Matrix

namespace niceV

variable {f g : (ι → F) → α → E}

theorem const (c : α → E) : niceV (fun _ => c) x :=
  fun _ => nice_const _

theorem congr (hf : niceV f x) (he : f =ᶠ[hood x] g) : niceV g x :=
  fun i => (hf i).congr (he.mono fun _ hy => congrArg (fun m => m i) hy)

theorem eventually [Finite α] (hf : niceV f x) :
    ∀ᶠ y in hood x, niceV f y := by
  simpa only [niceV, eventually_all] using (fun i => (hf i).eventually)

theorem add (hf : niceV f x) (hg : niceV g x) : niceV (fun y => f y + g y) x :=
  fun i => (hf i).add (hg i)

theorem sub (hf : niceV f x) (hg : niceV g x) : niceV (fun y => f y - g y) x :=
  fun i => (hf i).sub (hg i)

theorem neg (hf : niceV f x) : niceV (fun y => -f y) x :=
  fun i => (hf i).neg

theorem smul {a : (ι → F) → E} (hf : niceV f x) (ha : nice a x) :
    niceV (fun y => a y • f y) x :=
  fun i => ha.mul (hf i)

theorem smul_base {a : (ι → F) → F} (hf : niceV f x) (ha : nice a x) :
    niceV (fun y => a y • f y) x :=
  fun i => ha.smul (hf i)

theorem comp {f : (κ → F) → α → E} {g : (ι → F) → κ → F}
    (hf : niceV f (g x)) (hg : niceV g x) : niceV (fun y => f (g y)) x :=
  fun i => (hf i).comp hg

end niceV

namespace niceM

variable {f g : (ι → F) → Matrix α β E}

theorem const (c : Matrix α β E) : niceM (fun _ => c) x :=
  fun _ _ => nice_const _

theorem congr (hf : niceM f x) (he : f =ᶠ[hood x] g) : niceM g x :=
  fun i j => (hf i j).congr (he.mono fun _ hy => congrArg (fun m => m i j) hy)

theorem eventually [Finite α] [Finite β] (hf : niceM f x) :
    ∀ᶠ y in hood x, niceM f y := by
  simpa only [niceM, eventually_all] using (fun i j => (hf i j).eventually)

theorem add (hf : niceM f x) (hg : niceM g x) : niceM (fun y => f y + g y) x :=
  fun i j => (hf i j).add (hg i j)

theorem sub (hf : niceM f x) (hg : niceM g x) : niceM (fun y => f y - g y) x :=
  fun i j => (hf i j).sub (hg i j)

theorem neg (hf : niceM f x) : niceM (fun y => -f y) x :=
  fun i j => (hf i j).neg

theorem smul {a : (ι → F) → E} (hf : niceM f x) (ha : nice a x) :
    niceM (fun y => a y • f y) x :=
  fun i j => ha.mul (hf i j)

theorem smul_base {a : (ι → F) → F} (hf : niceM f x) (ha : nice a x) :
    niceM (fun y => a y • f y) x :=
  fun i j => ha.smul (hf i j)

theorem comp {f : (κ → F) → Matrix α β E} {g : (ι → F) → κ → F}
    (hf : niceM f (g x)) (hg : niceV g x) : niceM (fun y => f (g y)) x :=
  fun i j => (hf i j).comp hg

end niceM

theorem niceV.dot [Fintype α] {f g : (ι → F) → α → E}
    (hf : niceV f x) (hg : niceV g x) : nice (fun y => f y ⬝ᵥ g y) x := by
  simp only [dotProduct]
  exact nice_sum fun i => (hf i).mul (hg i)

variable {f : (ι → F) → Matrix α β E}

omit [Field F] [Field E] [Algebra F E] [Streets F] [Spots F F] [Laws F E] in
theorem niceM.transpose (hf : niceM f x) : niceM (fun y => (f y)ᵀ) x :=
  fun i j => hf j i

theorem niceM.mul [Fintype β] {g : (ι → F) → Matrix β γ E}
    (hf : niceM f x) (hg : niceM g x) : niceM (fun y => f y * g y) x := by
  intro i j
  simp only [Matrix.mul_apply]
  exact nice_sum fun k => (hf i k).mul (hg k j)

theorem niceM.mulVec [Fintype β] {g : (ι → F) → β → E}
    (hf : niceM f x) (hg : niceV g x) : niceV (fun y => f y *ᵥ g y) x := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact nice_sum fun j => (hf i j).mul (hg j)

theorem niceV.vecMul [Fintype α] {g : (ι → F) → α → E}
    (hg : niceV g x) (hf : niceM f x) : niceV (fun y => g y ᵥ* f y) x := by
  intro i
  simp only [Matrix.vecMul, dotProduct]
  exact nice_sum fun j => (hg j).mul (hf j i)

variable {f : (ι → F) → Matrix α α E} [Fintype α] [DecidableEq α]

theorem niceM.det (hf : niceM f x) : nice (fun y => (f y).det) x := by
  simp only [Matrix.det_apply']
  apply nice_sum
  intro σ
  exact (nice_const _).mul (nice_prod fun i => hf (σ i) i)

theorem niceM.adjugate (hf : niceM f x) : niceM (fun y => (f y).adjugate) x := by
  intro i j
  simp only [Matrix.adjugate_apply]
  apply niceM.det
  intro k l
  by_cases h : k = j
  · simp only [Matrix.updateRow_apply, ite_eq_left h]
    exact nice_const _
  · simp only [Matrix.updateRow_apply, ite_eq_right h]
    exact hf k l

theorem niceM.inv (hf : niceM f x) (h : (f x).det ≠ 0) : niceM (fun y => (f y)⁻¹) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact hf.adjugate.smul (hf.det.inv h)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal
