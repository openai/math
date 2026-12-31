module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermRankAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnWindow

/-!
# Germ cuts at depth

Projection and inflation, and `mark` (projection kernel) as primitives.
See also the window and specialization APIs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal
open scoped Ac

variable {R : Arith} {P : PrimePlaces R}

lemma depthLo_anti (p : Nat.Primes) : Antitone (depthLo p) :=
  fun _ _ h => neg_le_neg (mul_le_mul_of_nonneg_right h (deltaPrime_positive p).le)

lemma depthLo_nonpos (p : Nat.Primes) {b : ℝ} (h : 0 ≤ b) : depthLo p b ≤ 0 := by
  simpa only [depthLo, zero_mul, neg_zero] using depthLo_anti p h

lemma depth_width (p : Nat.Primes) (b : ℝ) :
    Arith.width (depthLo p b) 0 = max b 0 * deltaPrime p := by
  rw [Arith.width, depthLo, zero_sub, neg_neg,
    max_mul_of_nonneg _ _ (deltaPrime_positive p).le, zero_mul]

lemma PPoint.scaledLen_depth (q : PPoint P) (A : R.Bundle) (b : ℝ) :
    q.scaledLen (P.reduceDepth q.1 b A.obj) = max b 0 * A.rank := by
  rw [scaledLen, PrimePlaces.reduceDepth, PrimePlaces.reduce, Arith.Place.Eval.len_reduce,
    depth_width, mul_right_comm, mul_div_cancel_right₀ _ (deltaPrime_positive q.1).ne']
  exact congrArg _ (R.rank_iso A.iso)

namespace ReturnGerm

open Combinatorics.Langlands

variable (γ : ReturnGerm P) (A : R.Bundle) (b c : ℝ)

/-- Pull from smaller depth. -/
def inflate : γ.Cut A c → γ.Cut A b :=
  γ.pull fun i => P.projDepth i.2.1 b c A.obj

/-- Marker at depth `c` inside depth `b`, i.e. prefix omitting the last `c` units.
Top for negative `c`; bottom for `c ≥ b`. -/
def mark : γ.Cut A b :=
  γ.inflate A b (min b c) ⊥

lemma depthValid : γ.Valid (P.depthFam b A.obj) where
  isLocal := Eventually.of_forall fun _ => Arith.Place.isLocal_reduce ..
  bounded := ⟨_, Eventually.of_forall fun i => (i.2.scaledLen_depth A b).le⟩

variable [GermRankAPI]

lemma rk_bot : rk (⊥ : γ.Cut A b) = 0 :=
  (γ.depthValid A b).rk_bot

lemma rk_top : rk (⊤ : γ.Cut A b) = max b 0 * A.rank :=
  tendsto_nhds_unique (γ.depthValid A b).tendsto_rk_top
    (tendsto_const_nhds.congr fun _ => (PPoint.scaledLen_depth ..).symm)

lemma project_gc : GapConnection (γ.project A b c) (γ.inflate A b c) :=
  (γ.depthValid A b).gc (γ.depthValid A c) _

lemma project_cutOf (U : ∀ i, Sb (P.depthFam b A.obj i)) :
    γ.project A b c (γ.cutOf U) =
      γ.cutOf fun i => (P.projDepth i.2.1 b c A.obj).push (U i) :=
  (γ.depthValid A b).push_cutOf (γ.depthValid A c) ..

lemma inflate_cutOf (U : ∀ i, Sb (P.depthFam c A.obj i)) :
    γ.inflate A b c (γ.cutOf U) =
      γ.cutOf fun i => (P.projDepth i.2.1 b c A.obj).pull (U i) :=
  (γ.depthValid A b).pull_cutOf (γ.depthValid A c) ..

lemma mark_cutOf :
    γ.mark A b c = γ.cutOf fun i => (P.projDepth i.2.1 b (min b c) A.obj).ker := by
  rw [mark, ← cutOf_bot, inflate_cutOf]
  simp only [Mor.pull_bot]

lemma directed_eq (X Y : ℝ → A.Cut) :
    γ.directed A b X Y = gap (γ.bar A b X) (γ.bar A b Y) :=
  (γ.depthValid A b).lim_gap ..

lemma distance_eq (X Y : ℝ → A.Cut) :
    γ.distance A b X Y = dist (γ.bar A b X) (γ.bar A b Y) :=
  congrArg₂ (· + ·) (γ.directed_eq ..) (γ.directed_eq ..)

lemma projects_iff (X Y Z : ℝ → A.Cut) :
    γ.Projects A b c X Y Z ↔
      γ.project A b c (γ.bar A b X ⊓ γ.bar A b Y) ≤ γ.bar A c Z := by
  simp only [bar, specialize, ← cutOf_inf, project_cutOf]
  rw [← gap_eq_zero, ← (γ.depthValid A c).lim_gap]
  rfl

variable {b c}

lemma subsingleton_cut (hb : b ≤ 0) : Subsingleton (γ.Cut A b) := by
  have h : (⊥ : γ.Cut A b) = ⊤ := by
    refine eq_of_le_of_rk_ge bot_le ?_
    rw [γ.rk_top A b, max_eq_right hb, zero_mul, γ.rk_bot A b]
  exact subsingleton_of_bot_eq_top h

omit [GermRankAPI] in
lemma mark_of_le (h : c ≤ b) : γ.mark A b c = γ.inflate A b c ⊥ := by
  rw [mark, min_eq_right h]

lemma inflate_project (h : c ≤ b) (X : γ.Cut A b) :
    γ.inflate A b c (γ.project A b c X) = X ⊔ γ.mark A b c := by
  rw [γ.mark_of_le A h]
  exact (γ.project_gc A b c).u_l X

end ReturnGerm

end OAI.NumberTheory.Langlands.ArithmeticIntersections
