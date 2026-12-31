module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Params
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Width bounds for O-valued signals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

open Real (exp)
namespace Frame

variable {O : Type} [CommRing O]

lemma coord_unit (b : Frame O) (i j) :
    b.coord (b.unit i) j = by classical exact if i=j then 1 else 0 := by
  classical
  simp [unit, Pi.single_apply, eq_comm]

lemma expansion (b : Frame O) (x : O) :
    ∑ i, (b.coord x i) • b.unit i = x := by
  classical
  apply b.coord.injective
  ext j
  simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, coord_unit]
  simp

variable {b : Frame O}

namespace Small

variable {x y : O} {a a' : ℝ}

lemma nonneg (h : b.Small x a) : 0 ≤ a := by
  let i := Classical.arbitrary b.Index
  exact (abs_nonneg _).trans (h i)

lemma mono (h : b.Small x a) (le : a ≤ a') : b.Small x a' :=
  fun i => (h i).trans le

lemma zero (ha : 0 ≤ a) : b.Small 0 a := fun i => by simpa

lemma unit (b : Frame O) (i) : b.Small (b.unit i) 1 := by
  classical
  intro j
  rw [coord_unit]
  split <;> simp

lemma neg (h : b.Small x a) : b.Small (-x) a := fun i => by simpa using h i

lemma add (h : b.Small x a) (h' : b.Small y a') : b.Small (x+y) (a+a') := by
  intro i
  rw [map_add, Pi.add_apply, Int.cast_add]
  exact (abs_add_le ..).trans (add_le_add (h i) (h' i))

lemma sub (h : b.Small x a) (h' : b.Small y a') : b.Small (x-y) (a+a') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

lemma sum {ι : Type*} {s : Finset ι} {f : ι → O} {g : ι → ℝ}
    (h : ∀ j ∈ s, b.Small (f j) (g j)) :
    b.Small (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  intro i
  rw [map_sum, Finset.sum_apply, Int.cast_sum]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j hj => h j hj i)

lemma smul_int (h : b.Small x a) (n : ℤ) :
    b.Small (n • x) (|(n:ℝ)| * a) := by
  intro i
  rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, Int.cast_mul, Int.cast_id, abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

lemma smul_nat (h : b.Small x a) (n : ℕ) :
    b.Small (n • x) (n*a) := by
  simpa only [natCast_zsmul, Int.cast_natCast, Nat.abs_cast] using h.smul_int n

lemma floor (h : b.Small x a) : b.Small x ⌊a⌋₊ := by
  intro i
  rw [← Int.cast_abs]
  have hi := h i
  rw [← Int.cast_abs] at hi
  rw [← Int.natCast_natAbs, Int.cast_natCast] at hi ⊢
  exact_mod_cast Nat.le_floor hi

end Small

def size (b : Frame O) (x : O) : ℝ := ∑ i, |(b.coord x i : ℝ)|

lemma small_size (b : Frame O) (x : O) : b.Small x (b.size x) :=
  fun _ => Finset.single_le_sum (f := fun i => |(b.coord x i : ℝ)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

/-- A fixed scalar covering structure constants etc. -/
def factor (b : Frame O) : ℝ :=
  1 + Fintype.card b.Index + b.size 1 + ∑ i, ∑ j, b.size (b.unit i * b.unit j)

lemma factor_last_nonneg (b : Frame O) : 0 ≤ ∑ i, ∑ j, b.size (b.unit i * b.unit j) :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (b.small_size _).nonneg

lemma one_le_factor (b : Frame O) : 1 ≤ b.factor := by
  unfold factor
  linarith [b.factor_last_nonneg, (b.small_size 1).nonneg]

lemma card_le_factor (b : Frame O) : (Fintype.card b.Index : ℝ) ≤ b.factor := by
  unfold factor
  linarith [b.factor_last_nonneg, (b.small_size 1).nonneg]

lemma small_one (b : Frame O) : b.Small 1 b.factor := by
  refine (b.small_size 1).mono ?_
  unfold factor
  linarith [b.factor_last_nonneg]

lemma Small.mul {x y : O} {a a' : ℝ} (h : b.Small x a) (h' : b.Small y a') :
    b.Small (x*y) (a*a'*b.factor) := by
  have ha := h.nonneg
  have ha' := h'.nonneg
  suffices b.Small (x*y) (a*a' * (∑ i, ∑ j, b.size (b.unit i * b.unit j))) by
    refine this.mono (mul_le_mul_of_nonneg_left ?_ (mul_nonneg ha ha'))
    unfold factor
    linarith [(b.small_size 1).nonneg]
  rw [← b.expansion x, ← b.expansion y, Finset.sum_mul, Finset.mul_sum]
  refine sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine sum fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, mul_assoc a]
  have hu := b.small_size (b.unit i * b.unit j)
  refine ((hu.smul_int _).smul_int _).mono ?_
  have hs := hu.nonneg
  gcongr
  · exact h i
  · exact h' j

namespace Bound
variable {Ω : Type*} {x y : Ω → O} {a a' : ℝ}

lemma mono (h : b.Bound x a) (le : a ≤ a') : b.Bound x a' := fun w => (h w).mono le

lemma floor (h : b.Bound x a) : b.Bound x ⌊a⌋₊ := fun w => (h w).floor

lemma const {x : O} (h : b.Small x a) : b.Bound (fun _ : Ω => x) a := fun _ => h

lemma zero (ha : 0 ≤ a) : b.Bound (0 : Ω → O) a := fun _ => Small.zero ha

lemma eq_zero (h : b.Bound x 0) : x = 0 := by
  ext w
  apply b.coord.injective
  ext i
  have := h w i
  simpa

lemma neg (h : b.Bound x a) : b.Bound (-x) a := fun w => (h w).neg

lemma add (h : b.Bound x a) (h' : b.Bound y a') : b.Bound (x+y) (a+a') :=
  fun w => (h w).add (h' w)

lemma sub (h : b.Bound x a) (h' : b.Bound y a') : b.Bound (x-y) (a+a') :=
  fun w => (h w).sub (h' w)

lemma mul (h : b.Bound x a) (h' : b.Bound y a') : b.Bound (x*y) (a*a'*b.factor) :=
  fun w => (h w).mul (h' w)

lemma smul_nat (h : b.Bound x a) (n : ℕ) : b.Bound (n • x) (n*a) :=
  fun w => (h w).smul_nat n

lemma nat_mul (h : b.Bound x a) (n : ℕ) : b.Bound ((↑n : Ω → O) * x) (n*a) := by
  simpa using h.smul_nat n

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Ω → O} {g : ι → ℝ}
    (h : ∀ j ∈ s, b.Bound (f j) (g j)) :
    b.Bound (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  intro w
  rw [Finset.sum_apply]
  exact Small.sum fun j hj => h j hj w

lemma sum_same {ι : Type*} {s : Finset ι} {f : ι → Ω → O}
    (h : ∀ j ∈ s, b.Bound (f j) a) :
    b.Bound (∑ j ∈ s, f j) (s.card*a) := by
  simpa using sum (g := fun _ => a) h

lemma exp_mono (h : b.Bound x (exp a)) (le : a ≤ a') : b.Bound x (exp a') :=
  h.mono (Real.exp_le_exp.mpr le)

lemma mul_exp {F} (hf : b.factor ≤ exp F) (h : b.Bound x (exp a)) (h' : b.Bound y (exp a')) :
    b.Bound (x*y) (exp (a+a'+F)) := by
  rw [Real.exp_add, Real.exp_add]
  exact (h.mul h').mono (by gcongr)

end Bound
end Frame

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
