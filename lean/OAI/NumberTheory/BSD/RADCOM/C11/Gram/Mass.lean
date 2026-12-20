module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Mass
public import OAI.NumberTheory.BSD.RADCOM.HMat.Real
import OAI.NumberTheory.BSD.RADCOM.HMat.Diag

/-!
# Gram matrix recovers integer-channel scores

It is just the mass at the all-ones channel.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Gram

open scoped Quaternion
open QMat hiding mul_smul sq

variable {I : Type} {v : Mass I}

theorem mass_nonneg (h : IsMass v) (u) : 0 ≤ v u :=
  HMat.nonneg_iff.mpr (fun x => h.nonneg x u)

theorem mass_congr (h : IsMass v) (x : QCol I) {u w : Channel I}
    (huw : ∀ i, u i = w i ∨ x i () = 0) :
    (v u).quad x = (v w).quad x :=
  (h.para x).eq_of_sub_null (h.nonneg x)
    (h.transverse x (u-w) (fun i => (huw i).imp (by simp [sub_eq_zero]) id))

private theorem entry_congr (h : IsMass v) {u w : Channel I} {i j}
    (hi : u i = w i) (hj : u j = w j) :
    v u i j = v w i j := by
  classical
  let s : Finset I := {i,j}
  have he : (v u).pull (diagId s) = (v w).pull (diagId s) := by
    apply HMat.eq_of_quad
    intro x
    rw [HMat.pull_quad, HMat.pull_quad]
    apply mass_congr h
    intro k
    by_cases hk : k ∈ s
    · simp [s] at hk
      rcases hk with rfl|rfl
      · exact .inl hi
      · exact .inl hj
    · exact .inr (by simp [diagId_mul_apply, hk])
  have hij := congrArg (fun A : HMat I => A i j) he
  simpa only [HMat.pull_diagId_apply, s, Finset.mem_insert,
    Finset.mem_singleton, true_or, or_true, and_self, ↓reduceIte] using hij

private theorem entry_zero (h : IsMass v) (u : Channel I) (i j) (hj : u j = 0) :
    v u i j = 0 := by
  classical
  have hk : (v u).mat * unitCol j = 0 := by
    rw [← HMat.quad_eq_zero (mass_nonneg h u)]
    apply h.transverse
    intro k
    by_cases he : k = j
    · exact .inl (he ▸ hj)
    · exact .inr (by simp [unitCol_apply, he])
  simpa using congrArg (fun X : QCol I => X i ()) hk

private theorem entry_para (h : IsMass v) (i j) :
    Para (fun u => v u i j) := by
  intro u w
  have he : v (u+w) + v (u-w) = (v u + v w) + (v u + v w) := by
    apply HMat.eq_of_quad
    intro x
    simpa only [two_smul, HMat.add_quad] using h.para x u w
  simpa only [HMat.mat_add, add_apply, two_smul] using
    congrArg (fun A : HMat I => A i j) he

private theorem para_combo {f : Channel I → ℍ} (h : Para f)
    {u w} (hu : f u = 0) (hw : f w = 0) (a b : ℤ) :
    f (a • u + b • w) = ((a:ℝ) * b) • f (u+w) := by
  rw [← plus_two_polar f, ← plus_two_polar f,
    h.zsmul, h.zsmul, hu, hw, h.polar_zsmul_left, h.polar_zsmul_right]
  simp only [smul_zero, zero_add]
  rw [mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul,
    smul_comm (2:ℝ) a, smul_comm (2:ℝ) b]

private theorem entry_int (h : IsMass v) (t : I → ℤ) (i j) :
    v (Channel.ofInt t) i j = ((t i : ℝ) * t j) • v 1 i j := by
  classical
  by_cases hij : i = j
  · subst j
    have hc : Channel.ofInt t i = ((t i) • (1 : Channel I)) i := by simp
    rw [entry_congr h hc hc, ← sq]
    exact (entry_para h i i).zsmul _ _
  let u : Channel I := fun k => if k = i then 1 else 0
  have he := para_combo (entry_para h i j)
    (entry_zero h u i j (by simp [u, Ne.symm hij]))
    (show v (1-u) i j = 0 from by
      rw [← HMat.star_apply, entry_zero h _ j i (by simp [u]), star_zero])
    (t i) (t j)
  rw [add_sub_cancel] at he
  rw [← he]
  exact entry_congr h (by simp [u]) (by simp [u, Ne.symm hij])


variable [Fintype I]

theorem mass_int (h : IsMass v) (t : I → ℤ) :
    v (Channel.ofInt t) = (v 1).pull (diag (fun i => (t i : ℍ))) := by
  apply HMat.ext_apply
  intro i j
  rw [entry_int h, HMat.mat_pull, mul_diag_apply, adj_diag, diag_mul_apply,
    star_intCast, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul,
    zsmul_eq_mul, zsmul_eq_mul, Int.cast_commute (t j) _, _root_.mul_assoc]

open Energy

theorem mass_int_quad (h : IsMass v) (t : I → ℤ) (x : QCol I) :
    (v (Channel.ofInt t)).quad x =
      (HMat.real ((v 1).pull (diag (fun i => x i ())))).ev (fun i => t i) (fun i => t i) := by
  rw [HMat.ev_real_self, mass_int h, HMat.pull_quad, HMat.pull_quad]
  congr 1
  ext i ⟨⟩ : 1
  rw [diag_mul_apply, diag_mul_apply]
  simp
  exact Int.cast_commute _ _

end OAI.NumberTheory.BSD.RADCOM.C11.Gram
