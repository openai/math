module

public import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Whisper
public import OAI.NumberTheory.RankCircuits.Frost.Ceiling

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

namespace Scenery

open DeskTheory
open Real

variable (z : Scenery)

/-- Targets for mortality. -/
structure Reach {I : Type} [Fintype I] (s : I → Stamp) (x : ℝ) : Prop where
  card : (Nat.card I : ℝ) ≤ z.N
  thickness i : (s i).t ≤ z.N
  apart : Pairwise fun i j => (s i).b ≤ (s j).a ∨ (s j).b ≤ (s i).a
  length : x ≤ ∑ i, (s i).t * (s i).ell

lemma reach_one {s : Stamp} (t : s.t ≤ z.N) :
    z.Reach (fun _ : Unit => s) (s.t * s.ell) := by
  refine ⟨?_,fun _ => t,fun _ _ h => (h rfl).elim,by simp⟩
  simpa using (show (1:ℝ) ≤ z.N from le_trans (by norm_num) z.dial.N_large)

variable {z} {I : Type} [Fintype I] {s : I → Stamp} {x : ℝ}
open scoped Classical

abbrev cores (z : Scenery) (s : I → Stamp) := fun i : {i // z.Rings (s i)} => z.core _ i.2

lemma Reach.breadth (r : z.Reach s x) :
    DeskTheory.breadth (Frost.profiles (K := z.K) (z.cores s) z.n) ≤
      z.N * ((z.n : ℝ)*z.N+1) := by
  apply (Frost.breadth_le_profiles (K := z.K) (z.cores s) z.n (fun i => r.thickness i.1)).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ Subtype.val_injective)).trans r.card

lemma Reach.separate (r : z.Reach s x) :
    Separate (Frost.profiles (K := z.K) (z.cores s) z.n) := by
  refine Frost.sep_profiles _ _ (fun i j h => ?_)
  have a := Band.subset_iff.mp (z.core_le i.2).1
  have b := Band.subset_iff.mp (z.core_le j.2).1
  rcases r.apart (show i.1 ≠ j.1 from fun e => h (Subtype.ext e)) with u|u
  · exact .inl (a.2.trans (u.trans b.1))
  · exact .inr (b.2.trans (u.trans a.1))

lemma Reach.total (r : z.Reach s x) :
    z.n * (x - z.N * (z.N * (2*z.trim))) ≤
      ell (Frost.profiles (K := z.K) (z.cores s) z.n) := by
  apply le_trans _ (Frost.target_profiles ..)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have l : (∑ _i : I, (z.N : ℝ) * (2*z.trim)) ≤ z.N * (z.N * (2*z.trim)) := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
    have := z.trim_nn
    exact mul_le_mul_of_nonneg_right r.card (by positivity)
  refine (sub_le_sub r.length l).trans ?_
  rw [← Finset.sum_sub_distrib,
    ← Fintype.sum_subtype_add_sum_subtype (fun i => z.Rings (s i))]
  apply add_nonpos_tail
  · apply Finset.sum_le_sum
    intro i _
    change _ ≤ (s i).t * (z.core _ i.2).ell
    rw [core_ell,mul_sub]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (r.thickness i) (mul_nonneg (by norm_num) z.trim_nn)) _
  · exact Finset.sum_nonpos (fun i _ => sub_nonpos.mpr
      (mul_le_mul (r.thickness i) (le_of_not_gt i.2) (s i).ell_pos.le (by positivity)))
where
  add_nonpos_tail {a b c : ℝ} (h : a ≤ c) (k : b ≤ 0) : a + b ≤ c := by linarith

end Scenery

end OAI.NumberTheory.EllipticRank.Casting
