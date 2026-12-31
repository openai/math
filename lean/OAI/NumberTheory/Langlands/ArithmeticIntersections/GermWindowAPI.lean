module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermDepth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-! Depth projections at a return germ. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal
open scoped Ac

/-- Depth projection API. -/
class GermWindowAPI : Prop extends GermRankAPI where
  project_top {R : Arith} {P : PrimePlaces R} (γ : ReturnGerm P) (A : R.Bundle)
    {b c : ℝ} (h : c ≤ b) : γ.project A b c ⊤ = ⊤
  project_self {R : Arith} {P : PrimePlaces R} (γ : ReturnGerm P) (A : R.Bundle)
    (b : ℝ) (X : γ.Cut A b) : γ.project A b b X = X
  project_project {R : Arith} {P : PrimePlaces R} (γ : ReturnGerm P) (A : R.Bundle)
    {b c d : ℝ} (hd : d ≤ c) (hc : c ≤ b) (X : γ.Cut A b) :
    γ.project A c d (γ.project A b c X) = γ.project A b d X

namespace ReturnGerm

export GermWindowAPI (project_top project_self project_project)

variable [GermWindowAPI] {R : Arith} {P : PrimePlaces R} (γ : ReturnGerm P) (A : R.Bundle) {b c d : ℝ}

lemma project_inflate (h : c ≤ b) (X : γ.Cut A c) :
    γ.project A b c (γ.inflate A b c X) = X :=
  (γ.project_gc A b c).l_u_eq (γ.project_top A h) X

lemma inflate_self (b : ℝ) (X : γ.Cut A b) : γ.inflate A b b X = X :=
  (γ.project_self ..).symm.trans (γ.project_inflate A le_rfl X)

lemma inflate_inflate (hd : d ≤ c) (hc : c ≤ b) (X : γ.Cut A d) :
    γ.inflate A b c (γ.inflate A c d X) = γ.inflate A b d X := by
  apply eq_of_forall_le_iff
  intro Y
  rw [← (γ.project_gc A b c).galois, ← (γ.project_gc A c d).galois,
    γ.project_project A hd hc, (γ.project_gc A b d).galois]

lemma inflate_sup (h : c ≤ b) (X Y : γ.Cut A c) :
    γ.inflate A b c (X ⊔ Y) = γ.inflate A b c X ⊔ γ.inflate A b c Y :=
  (γ.project_gc A b c).u_sup (γ.project_top A h) ..

lemma gap_inflate (h : c ≤ b) (X Y : γ.Cut A c) :
    gap (γ.inflate A b c X) (γ.inflate A b c Y) = gap X Y :=
  (γ.project_gc A b c).gap_u (γ.project_top A h) ..

lemma dist_inflate (h : c ≤ b) (X Y : γ.Cut A c) :
    dist (γ.inflate A b c X) (γ.inflate A b c Y) = dist X Y :=
  (γ.project_gc A b c).rdist_u (γ.project_top A h) ..

lemma rk_inflate (h : c ≤ b) (X : γ.Cut A c) :
    rk (γ.inflate A b c X) = rk X + (max b 0 - max c 0) * A.rank := by
  rw [(γ.project_gc A b c).rk_u (γ.project_top A h), γ.rk_top A b, γ.rk_top A c, sub_mul]

lemma mark_of_ge (h : b ≤ c) : γ.mark A b c = ⊥ := by
  rw [mark, min_eq_left h, inflate_self]

lemma rk_mark (b c : ℝ) :
    rk (γ.mark A b c) = (max b 0 - max (min b c) 0) * A.rank := by
  rw [mark, γ.rk_inflate A (min_le_left ..), γ.rk_bot A _, zero_add]

lemma mark_anti (b : ℝ) : Antitone (γ.mark A b) := by
  intro c d h
  rw [mark, mark, ← γ.inflate_inflate A (min_le_min_left b h) (min_le_left ..)]
  exact (γ.project_gc A _ _).galois.monotone_u bot_le

lemma mark_of_nonpos (b : ℝ) (h : c ≤ 0) : γ.mark A b c = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  rw [γ.rk_top A b, γ.rk_mark, max_eq_right ((min_le_right ..).trans h), sub_zero]

lemma inflate_mark (h : c ≤ b) (d : ℝ) :
    γ.inflate A b c (γ.mark A c d) = γ.mark A b (min c d) := by
  rw [mark, γ.inflate_inflate A (min_le_left ..) h, γ.mark_of_le A ((min_le_left ..).trans h)]

lemma project_mark (h : c ≤ b) (d : ℝ) :
    γ.project A b c (γ.mark A b d) = γ.mark A c d := by
  rcases le_total c d with h' | h'
  · rw [γ.mark_of_ge A h', eq_bot_iff, (γ.project_gc A b c).galois, ← γ.mark_of_le A h]
    exact γ.mark_anti A b h'
  · simpa only [γ.inflate_mark A h, min_eq_right h'] using
      γ.project_inflate A h (γ.mark A c d)

lemma dist_inflate_project (h : c ≤ b) (X : γ.Cut A b) :
    dist X (γ.inflate A b c (γ.project A b c X)) ≤ rk (γ.mark A b c) := by
  change rdist X _ ≤ _
  rw [γ.inflate_project A h, rdist_of_le le_sup_left, sup_comm, ← gap_eq, gap]
  exact sub_le_self _ ((γ.depthValid A b).rk_nonneg _)

lemma le_inflate_project (X : γ.Cut A b) (c : ℝ) :
    X ≤ γ.inflate A b c (γ.project A b c X) :=
  (γ.project_gc A b c).galois.le_u_l X

lemma dist_mark_le (b c d : ℝ) :
    dist (γ.mark A b c) (γ.mark A b d) ≤ |c - d| * A.rank := by
  wlog h : d ≤ c generalizing c d
  · rw [dist_comm, abs_sub_comm]
    exact this d c (le_of_not_ge h)
  change rdist _ _ ≤ _
  rw [rdist_of_le (γ.mark_anti A b h), rk_mark, rk_mark, ← sub_mul, sub_sub_sub_cancel_left]
  apply mul_le_mul_of_nonneg_right _ (R.rank_nonneg _)
  apply (le_abs_self _).trans
  apply (abs_max_sub_max_le_abs ..).trans
  apply (abs_min_sub_min_le_max ..).trans
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

lemma rk_mark_le (h : c ≤ b) :
    rk (γ.mark A b c) ≤ (b - c) * A.rank := by
  rw [rk_mark, min_eq_right h]
  refine mul_le_mul_of_nonneg_right ?_ (R.rank_nonneg _)
  exact (max_sub_max_le_max ..).trans (max_le le_rfl ((sub_self _).le.trans (sub_nonneg.mpr h)))

end ReturnGerm

end OAI.NumberTheory.Langlands.ArithmeticIntersections
