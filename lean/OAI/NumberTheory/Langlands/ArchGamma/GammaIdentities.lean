module

public import OAI.NumberTheory.Langlands.MerUnits.Gamma
import Mathlib.Tactic.Abel

/-!
# Gamma identities for real planes

Treat the weight of a plane as signed. Its gamma factor is `GP` below; reflection
in the sign will follow from line-pair factorization.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGamma

open MerUnits

/-- Constant i. -/
def i : MerUnits := const (Units.mk0 Complex.I Complex.I_ne_zero)

/-- Shifted real gamma. -/
def R (t : ℂ) := Gammaℝ.translate t

/-- Shifted complex gamma. -/
def C (t : ℂ) := Gammaℂ.translate t

/-- Gamma factor for a real line. -/
def GLine (e : Fin 2) (t : ℂ) :=
  i ^ e.val * (R (-t + e.val)).reflect 1 / R (t + e.val)

/-- Gamma factor for a real plane (extended to signed weights). -/
def GP (k : ℤ) (t : ℂ) :=
  i ^ (k + 1) * (C (-t + k / 2)).reflect 1 / C (t + k / 2)

theorem C_eq (t : ℂ) : C t = R t * R (t + 1) := by simp [C, Gammaℂ_eq, R]

private theorem i_mul_i : i * i = const (-1) := by
  rw [i, ← map_mul]
  congr 1
  apply Units.ext
  simp

private theorem R_relation (p : ℂ) :
    R (p + 2) * (R (-(p + 1))).reflect 1 =
      (i * i) * (R p * (R (-p + 1)).reflect 1) := by
  rw [i_mul_i]
  apply eq_of_eventuallyEq (z := -p)
  filter_upwards [eventuallyEq_mul (R (p + 2)) ((R (-(p + 1))).reflect 1) (-p),
    eventuallyEq_mul (R p) ((R (-p + 1)).reflect 1) (-p), self_mem_nhdsWithin]
    with z hz hz' hne
  have hz0 : z + p ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_left h)
  rw [const_mul_apply, hz, hz']
  simp only [reflect_apply, R, translate_apply, Gammaℝ_apply, Units.val_neg, Units.val_one]
  rw [← add_assoc z, show 1 - z + -(p+1) = -(z+p) by ring,
    show 1 - z + (-p+1) = -(z+p)+2 by ring, Complex.Gammaℝ_add_two hz0,
    Complex.Gammaℝ_add_two (neg_ne_zero.mpr hz0)]
  ring

local macro "ma" : tactic => `(tactic|
  (apply Additive.ofMul.injective
   simp only [ofMul_mul, ofMul_div, ofMul_inv, ofMul_one]
   abel_nf))

theorem GLine_step (e : Fin 2) (p : ℂ) :
    GLine (e+1) (p+1) = GLine e p * (i * C p / C (p+1)) := by
  rw [C_eq, C_eq, show p + 1 + 1 = p + 2 by ring]
  fin_cases e
  · simp [GLine]
    rw [show p + 1 + 1 = p + 2 by ring]
    ma
  · have he : (1 : Fin 2)+1 = 0 := rfl
    have hp := (eq_div_iff_mul_eq').mpr (R_relation p)
    simp [GLine, he]
    rw [hp]
    ma

private theorem GLine_pair (p : ℂ) (f : Fin 2) :
    GLine (f + 1) p * GLine f p = i * (C (-p)).reflect 1 / C p := by
  have h : GLine 1 p * GLine 0 p = i * (C (-p)).reflect 1 / C p := by
    simp [GLine, C_eq]
    ma
  fin_cases f
  · exact h
  · rw [mul_comm]; exact h

/-- Effect of multiplication of a real line character by holomorphic weight k. -/
theorem GLine_translate (k : ℤ) (e f : Fin 2) (p : ℂ)
    (he : ((e.val : ℤ) - f.val - k) % 2 = 0) :
    GLine e (p + k) = GLine f p * (i ^ k * C p / C (p + k)) := by
  induction k using Int.inductionOn' (b := 0) generalizing e with
  | zero =>
    have h : e = f := by omega
    simp [h]
  | succ k _ ih =>
    let g := e + 1
    have hg : g + 1 = e := by dsimp [g]; omega
    have he' : ((g.val : ℤ) - f.val - k) % 2 = 0 := by dsimp [g]; omega
    rw [← hg, Int.cast_add, Int.cast_one, ← add_assoc, GLine_step,
      ih g he', zpow_add, zpow_one]
    ma
  | pred k _ ih =>
    have he' : (((e+1).val : ℤ) - f.val - k) % 2 = 0 := by omega
    have h := GLine_step e (p + ((k-1 : ℤ) : ℂ))
    rw [show p + ((k-1 : ℤ) : ℂ) + 1 = p + k by push_cast; ring, ih (e+1) he'] at h
    rw [(eq_div_iff_mul_eq').mpr h.symm, zpow_sub, zpow_one]
    ma

/-- The key line-pair factorization of a real plane's gamma factor. -/
theorem GP_pair (k : ℤ) (t : ℂ) (e f : Fin 2)
    (he : ((e.val : ℤ) - f.val - k) % 2 = 1) :
    GP k t = GLine e (t + k / 2) * GLine f (t - k / 2) := by
  have he' : ((e.val : ℤ) - (f+1).val - k) % 2 = 0 := by omega
  rw [show t + k / 2 = t - k / 2 + k by ring, GLine_translate _ _ (f+1) _ he',
    mul_right_comm, GLine_pair, GP, zpow_add, zpow_one,
    show t - k / 2 + k = t + k / 2 by ring, neg_sub, ← neg_add_eq_sub]
  ma

@[simp] theorem GP_neg (k : ℤ) (t : ℂ) : GP (-k) t = GP k t := by
  let e : Fin 2 := if k % 2 = 0 then 1 else 0
  have he : ((e.val : ℤ) - k) % 2 = 1 := by dsimp [e]; split <;> omega
  rw [GP_pair (-k) t 0 e (by simp only [Fin.val_zero]; omega),
    GP_pair k t e 0 (by simpa), Int.cast_neg, neg_div, sub_neg_eq_add,
    ← sub_eq_add_neg, mul_comm]

theorem GP_parallelogram (k m : ℤ) (t : ℂ) :
    GP (k + m) t * GP (k - m) t = GP m (t + k/2) * GP m (t - k/2) := by
  rw [← GP_neg (k - m), neg_sub]
  unfold GP
  rw [show m - k + 1 = -k + (m+1) by ring, add_assoc k m (1:ℤ),
    zpow_add i k, zpow_add i (-k), zpow_neg]
  push_cast
  rw [show -t + (k + m) / 2 = -(t - k/2) + m/2 by ring,
    show -t + (m - k) / 2 = -(t + k/2) + m/2 by ring,
    show t + (k + m) / 2 = (t + k/2) + m/2 by ring,
    show t + (m - k) / 2 = (t - k/2) + m/2 by ring]
  ma

end OAI.NumberTheory.Langlands.ArchGamma
