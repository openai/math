module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Puissance
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.CongMat

/-!
# Integer prints

An integer matrix prints a p-adic one if it agrees modulo the indicated
power. We will frequently work with such prints since our finite-level
slots are at best implicitly vectorial over p-adic integers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open BKF

variable {p : ℕ} [Fact p.Prime] {I J K : Type}

/-- 'Z displays the image of W modulo p^m.' -/
def Prints (m : ℕ) (Z : Matrix I J ℤ) (W : Matrix I J ℤ_[p]) : Prop :=
  ∀ i j, digit.trunc p m (W i j) = Z i j

/-- The print with entries the standard representatives. -/
def shot (m : ℕ) (W : Matrix I J ℤ_[p]) : Matrix I J ℤ :=
  Matrix.of fun i j ↦ (digit.trunc p m (W i j)).val

theorem prints_shot (m : ℕ) (W : Matrix I J ℤ_[p]) : Prints m (shot m W) W := by
  intro i j
  simpa only [shot, Matrix.of_apply, Int.cast_natCast] using
    (ZMod.natCast_zmod_val (digit.trunc p m (W i j))).symm

theorem locallyConstant_shot (m : ℕ) [Finite I] [Finite J] :
    IsLocallyConstant (shot m : Matrix I J ℤ_[p] → _) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro W
  have h := fun (i : I) (j : J) =>
    ((digit.locallyConstant_trunc p m).comp_continuous
      (continuous_id.matrix_elem i j)).eventually_eq W
  filter_upwards [Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (h i)] with Z e
  exact Matrix.ext fun i j ↦ congrArg (fun d => (ZMod.val d : ℤ)) (e i j)

namespace Prints

variable {m n : ℕ} {Z U : Matrix I J ℤ} {W : Matrix I J ℤ_[p]}

theorem iff_map : Prints m Z W ↔ W.map (digit.trunc p m) = Z.map (Int.castRingHom _) :=
  Matrix.ext_iff

theorem mono (h : Prints m Z W) (le : n ≤ m) : Prints n Z W := by
  intro i j
  rw [← digit.down_trunc p le, h i j]
  exact map_intCast (digit.downRing p le) _

theorem one [DecidableEq I] : Prints m 1 (1 : Matrix I I ℤ_[p]) := by
  rw [iff_map, mmap_one, mmap_one]

theorem mul [Fintype J] {Y : Matrix J K ℤ} {A}
    (h : Prints m Z W) (k : Prints m Y A) : Prints m (Z * Y) (W * A) := by
  rw [iff_map] at *
  rw [Matrix.map_mul, Matrix.map_mul, h, k]

theorem padic (h : Prints m Z W) :
    CongMat ((p : ℤ_[p]) ^ m) W (Z.map (Int.castRingHom _)) :=
  .of_entry fun i j ↦ by
    rw [← digit.trunc_eq_zero_iff_dvd, map_sub, Matrix.map_apply,
        Int.coe_castRingHom, map_intCast, h i j, sub_self]

theorem agree (h : Prints m Z W) (k : Prints m U W) :
    CongMat ((p : ℤ) ^ m) Z U :=
  .of_entry fun i j ↦ by
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
      ← h i j, ← k i j, sub_self]

end Prints
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
