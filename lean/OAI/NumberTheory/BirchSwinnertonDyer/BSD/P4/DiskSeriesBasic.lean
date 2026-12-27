module
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The algebra of power series converging on an open disk

One-variable power series over a normed field, required to converge
absolutely on **each smaller radius** (real radii, even when working
with a valued field with discrete value group).

Used in interpolating on the compactification of a covering curve:
the key disk maps will be points of a scheme with values in this algebra.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped PowerSeries

namespace BSD.P4

namespace DiskSeries

variable {K : Type*} [NormedField K]

def Converges (f : K⟦X⟧) (r : ℝ) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 ≤ t → t < r → Summable fun i => ‖f.coeff i‖ * t ^ i

variable {f g : K⟦X⟧} {r s : ℝ}

theorem Converges.mono (hf : Converges f r) (hs : s ≤ r) : Converges f s :=
  fun _ ht hts => hf ht (lt_of_lt_of_le hts hs)

theorem converges_C (a : K) : Converges (PowerSeries.C a) r := by
  intro t ht h
  refine summable_of_ne_finset_zero (s := {0}) ?_
  intro i hi
  simp at hi
  simp [PowerSeries.coeff_C, hi]

theorem converges_X : Converges (PowerSeries.X : K⟦X⟧) r := by
  intro t ht h
  refine summable_of_ne_finset_zero (s := {1}) ?_
  intro i hi
  simp at hi
  simp [PowerSeries.coeff_X, hi]

theorem Converges.add (hf : Converges f r) (hg : Converges g r) :
    Converges (f + g) r := by
  intro t ht h
  refine ((hf ht h).add (hg ht h)).of_nonneg_of_le (by intros; positivity) ?_
  intro i
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le ..) (pow_nonneg ht _)

theorem norm_coeff_mul_mul_pow_le (f g : K⟦X⟧) (hr : 0 ≤ r) (i : ℕ) :
    ‖(f * g).coeff i‖ * r ^ i ≤ ∑ p ∈ Finset.antidiagonal i,
      ‖f.coeff p.1‖ * r ^ p.1 * (‖g.coeff p.2‖ * r ^ p.2) := by
  rw [PowerSeries.coeff_mul]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le ..) (pow_nonneg hr _)).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  rw [norm_mul, ← Finset.mem_antidiagonal.mp hp, pow_add, mul_mul_mul_comm]

theorem Converges.mul (hf : Converges f r) (hg : Converges g r) :
    Converges (f * g) r := by
  intro t ht h
  let F := fun i => ‖f.coeff i‖ * t ^ i
  let G := fun i => ‖g.coeff i‖ * t ^ i
  have hsum : Summable fun p : ℕ × ℕ => F p.1 * G p.2 :=
    Summable.mul_of_nonneg (f := F) (g := G) (hf ht h) (hg ht h)
      (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg ht _))
      (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg ht _))
  exact (summable_sum_mul_antidiagonal_of_summable_mul (f := F) (g := G) hsum).of_nonneg_of_le
    (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg ht _)) (norm_coeff_mul_mul_pow_le f g ht)

def algebra (K : Type*) [NormedField K] (r : ℝ) : Subalgebra K K⟦X⟧ where
  carrier := {f | Converges f r}
  add_mem' := Converges.add
  mul_mem' := Converges.mul
  algebraMap_mem' := by
    rw [PowerSeries.algebraMap_eq]
    exact converges_C

end DiskSeries

def DiskSeries (K : Type*) [NormedField K] (r : ℝ) : Type _ :=
  DiskSeries.algebra K r

namespace DiskSeries

variable {K : Type*} [NormedField K] {r s : ℝ}

instance : CommRing (DiskSeries K r) := inferInstanceAs (CommRing (algebra K r))

instance : Algebra K (DiskSeries K r) := inferInstanceAs (Algebra K (algebra K r))

def val : DiskSeries K r →ₐ[K] K⟦X⟧ := (algebra K r).val

@[simp] theorem val_mk (f : K⟦X⟧) (h : Converges f r) :
    val (⟨f, h⟩ : DiskSeries K r) = f := rfl

theorem converges (f : DiskSeries K r) : Converges f.val r := f.2

@[ext] theorem ext (f g : DiskSeries K r) (h : f.val = g.val) : f = g := Subtype.ext h

theorem val_injective : Function.Injective (val (K := K) (r := r)) := fun _ _ => ext _ _

def X : DiskSeries K r := ⟨PowerSeries.X, converges_X⟩

@[simp] theorem val_X : val (X : DiskSeries K r) = PowerSeries.X := rfl

def res (hs : s ≤ r) : DiskSeries K r →ₐ[K] DiskSeries K s :=
  Subalgebra.inclusion (S := algebra K r) (T := algebra K s) (fun _ h => Converges.mono h hs)

@[simp] theorem val_res (hs : s ≤ r) (f : DiskSeries K r) : (res hs f).val = f.val := rfl

@[simp] theorem res_X (hs : s ≤ r) : res hs (X : DiskSeries K r) = X := rfl

theorem summable_norm (f : DiskSeries K r) {z : K} (hz : ‖z‖ < r) :
    Summable fun i => ‖f.val.coeff i * z ^ i‖ := by
  simpa only [norm_mul, norm_pow] using f.converges (norm_nonneg z) hz

private theorem tsum_C (a z : K) :
    ∑' i, (PowerSeries.C a).coeff i * z ^ i = a := by
  rw [tsum_eq_single 0]
  · simp
  · intro i hi
    simp [PowerSeries.coeff_C, hi]

variable [CompleteSpace K]

theorem summable (f : DiskSeries K r) {z : K} (hz : ‖z‖ < r) :
    Summable fun i => f.val.coeff i * z ^ i := (f.summable_norm hz).of_norm

def eval (z : K) (hz : ‖z‖ < r) : DiskSeries K r →ₐ[K] K where
  toFun f := ∑' i, f.val.coeff i * z ^ i
  map_one' := by
    simpa only [map_one] using tsum_C (1 : K) z
  map_mul' f g := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (f.summable_norm hz) (g.summable_norm hz)]
    apply tsum_congr
    intro i
    rw [map_mul, PowerSeries.coeff_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Finset.mem_antidiagonal.mp hp, pow_add, mul_mul_mul_comm]
  map_zero' := by simp
  map_add' f g := by
    simpa only [map_add, add_mul] using (f.summable hz).tsum_add (g.summable hz)
  commutes' a := by
    rw [AlgHom.commutes, PowerSeries.algebraMap_eq]
    exact tsum_C a z

variable (f : DiskSeries K r)

theorem eval_apply (z : K) (hz : ‖z‖ < r) :
    eval z hz f = ∑' i, f.val.coeff i * z ^ i := rfl

theorem hasSum_eval (z : K) (hz : ‖z‖ < r) :
    HasSum (fun i => f.val.coeff i * z ^ i) (eval z hz f) :=
  (f.summable hz).hasSum

@[simp] theorem eval_X (z : K) (hz : ‖z‖ < r) : eval z hz X = z := by
  rw [eval_apply, tsum_eq_single 1]
  · simp
  · intro i hi
    simp [PowerSeries.coeff_X, hi]

@[simp] theorem eval_at_zero (h : ‖(0:K)‖ < r) :
    eval 0 h f = f.val.constantCoeff := by
  rw [eval_apply, tsum_eq_single 0]
  · simp
  · intro i hi
    simp [hi]

@[simp] theorem eval_res (hs : s ≤ r) (z : K) (hz : ‖z‖ < s) :
    eval z hz (res hs f) = eval z (hz.trans_le hs) f := rfl

end DiskSeries
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
