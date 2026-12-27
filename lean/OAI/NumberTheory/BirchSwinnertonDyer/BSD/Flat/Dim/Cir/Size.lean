module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cir.Certified
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Int.Cast.Lemmas

/-! Size and integrality of Sim tensors. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cir

variable {Ω α L : Type} [AddMonoid L] [Masks L] [Fintype L] {c : ℕ} [View α]

lemma abs_sign (s : Sheet Ω L) (ω : Ω) : |s.sign ω| = 1 := by
  unfold Sheet.sign
  rw [Finset.abs_prod]
  refine Finset.prod_eq_one fun t _ => ?_
  unfold Gate3.eval
  rw [Finset.abs_prod]
  refine Finset.prod_eq_one fun l hl => ?_
  rw [abs_eq (by decide)]
  exact ((s.gate t).small ..).resolve_left (Finset.prod_ne_zero_iff.mp (s.actual t ω) l hl)

lemma Frame.abs [Fintype Ω] {r : Ω → L → α} {v}
    (F : Frame c r v) (ω : Ω) : |v ω| = 1 := by
  obtain ⟨_,s,_,rfl,_⟩ := F
  exact abs_sign s.sheet ω

open scoped Classical

variable {x : (L → α) → ℚ}

lemma integral (h : Sim c x) (a : L → α) : ∃ z : ℤ, x a = z := by
  obtain ⟨W,_,r,v,F,rfl⟩ := sim_frame.mp h
  have hz (ω) : ∃ z : ℤ, v ω = z := by
    rcases (abs_eq (by decide)).mp (F.abs ω) with e|e
    · exact ⟨1,by simp [e]⟩
    · exact ⟨-1,by simp [e]⟩
  choose z e using hz
  exact ⟨∑ ω, if r ω = a then z ω else 0, by simp [mass, e]⟩

open Fintype

lemma abs_le (h : Sim c x) (a : L → α) : |x a| ≤ 2^(c * card L) := by
  obtain ⟨W,_,r,v,F,rfl⟩ := sim_frame.mp h
  unfold mass
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 1) (fun ω _ => ?_)).trans ?_
  · split <;> simp [F.abs]
  · simpa using (Nat.cast_le (α := ℚ)).mpr F.1

lemma easy_abs {z : α → ℚ} (h : Easy c z) (a : α) : |z a| ≤ 2^c := by
  simpa using abs_le (easy_iff.mp h) (fun _ => a)

lemma sum_abs_le {z : α → ℚ} [Fintype α] (h : Easy c z) :
    ∑ a, |z a| ≤ 2^c := by
  obtain ⟨W,_,r,v,F,rfl⟩ := easy_frame.mp h
  unfold mass
  refine (Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs ..)).trans ?_
  rw [Finset.sum_comm]
  have e (ω : W) :
      ∑ a, |if r ω = a then v ω else 0| = 1 := by
    rw [Finset.sum_eq_single (r ω)] <;> simp +contextual [Frame.abs F, Eq.comm]
  simpa [e] using (Nat.cast_le (α := ℚ)).mpr F.1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cir
