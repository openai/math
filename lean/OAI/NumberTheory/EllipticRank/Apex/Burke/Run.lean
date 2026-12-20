module

import Mathlib.Algebra.BigOperators.Fin
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Turn

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke

variable {I X : Type} {m : ℕ}

/-- Scan: first k transitions. -/
def run (f : Fin m → X → X) (x : X) (k : Fin (m+1)) : X :=
  Fin.induction x f k

@[simp] theorem run_zero (f : Fin m → X → X) (x) : run f x 0 = x := rfl

theorem run_succ (f : Fin m → X → X) (x) (k : Fin m) :
    run f x k.succ = f k (run f x k.castSucc) := by simp [run]

theorem stable_run [Fintype I] {A : I → ℝ} {f : Fin m → State I → State I}
    (h : ∀ k, Stable A (f k)) (i : Fin (m+1)) :
    Stable A (fun z => run f z i) := by
  induction i using Fin.induction with
  | zero => exact Stable.id _
  | succ k ih =>
    simp_rw [run_succ]
    exact (h k).comp ih

variable {f : Fin m → State I → State I} {i : I}

theorem run_same (z) {a b : Fin (m+1)} (le : a ≤ b)
    (keep : ∀ k, a ≤ k.castSucc → k.succ ≤ b → ∀ z, f k z i = z i) :
    run f z b i = run f z a i := by
  induction b using Fin.induction with
  | zero => rw [le.antisymm (Fin.zero_le _)]
  | succ k ih =>
    rcases le.eq_or_lt with rfl | h
    · rfl
    have le' : a ≤ k.castSucc := Nat.lt_succ_iff.mp h
    rw [run_succ, keep k le' le_rfl]
    exact ih le' fun j a b => keep j a (b.trans (Nat.le_succ _))

theorem run_before (z) (k : Fin m)
    (keep : ∀ j, k ≠ j → ∀ z, f j z i = z i) :
    run f z k.castSucc i = z i :=
  run_same z (Fin.zero_le _) (fun j _ h => keep j (show j < k from h).ne')

theorem run_after (z) (k : Fin m)
    (keep : ∀ j, k ≠ j → ∀ z, f j z i = z i) :
    run f z (Fin.last m) i = run f z k.succ i :=
  run_same z (Fin.le_last _) (fun j h _ => keep j (show k < j from h).ne)

theorem run_fixed (z) (keep : ∀ j z, f j z i = z i) (k : Fin (m+1)) :
    run f z k i = z i :=
  run_same z (Fin.zero_le _) (fun j _ _ => keep j)

theorem tel (F : Fin (m+1) → ℤ) (d : Fin m → ℤ)
    (h : ∀ k : Fin m, F k.succ = F k.castSucc + d k) :
    F (Fin.last m) = F 0 + ∑ k, d k := by
  have e := (Fin.sum_univ_castSucc F).symm.trans (Fin.sum_univ_succ F)
  simp_rw [h,Finset.sum_add_distrib] at e
  omega

end Burke
end OAI.NumberTheory.EllipticRank.Apex
