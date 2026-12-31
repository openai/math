module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Trial.Decay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Interpolation

/-!
# One-gap comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp

open Filter Topology

variable {n : ℕ}

namespace Trial

variable (t : Trial n)

/-- Scalar reading on two spectral slots. -/
def read (B : t.Form) (a : t.X.Spec) (b : t.Y.Spec) :=
  B (t.X.part a) (t.Y.part b)

open Classical

lemma low (B : t.Form) (H) :
    B t.X.z (t.Y.piece t.P H) =
      ∑ a, ∑ b, if b.weight t.P = H then t.read B a b else 0 := by
  rw [← t.X.sum_part, map_sum B, LinearMap.sum_apply]
  simp [Space.piece, Space.pool, ← Finset.sum_filter, read]

lemma high_read (B : t.Form) (A) :
    B (t.X.piece t.Q A) t.Y.z =
      ∑ a, ∑ b, if a.weight t.Q = A then t.read B a b else 0 := by
  rw [Space.piece, map_sum B, LinearMap.sum_apply, ← t.Y.sum_part,
    Space.pool, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a.weight t.Q = A <;> simp [h, read]

lemma suffix_bound {A H : Weight n} {c : ℝ} (peak : t.Peak A H c) (feasible : t.Feasible)
    (j : Fin n) :
    suffixSum H j ≤ suffixSum A j := by
  by_contra! lt
  let k := tailLag j
  have pick (p : Pulse) (h : t.Station (ray k p)) : ∃ B, t.Meets B [ray k p] :=
    feasible _ (by simpa)
  choose! B hB using pick
  let B' p := t.adv (B p) (ray k p)
  have small : ∀ᶠ p in t.rhythm, t.Small (B' p) :=
    (t.ray_tail j).mono fun p hp => (hB p hp).bounds _ (by simp)
  have vanishes : Tendsto (fun p => B p t.X.z (t.Y.piece t.P (-H))) t.rhythm (𝓝 0) := by
    simp_rw [low]
    refine vanish_sum _ (fun a _ => vanish_sum _ (fun b _ => ?_))
    by_cases h : b.weight t.P = -H
    · simp only [ite_eq_left h]
      have good : 0 < work (-k) (t.weightSum a b) := by
        rw [work_neg, weightSum, h, tail_work, suffix_add, suffix_neg]
        linarith [peak.upper a j]
      refine (t.decay (t.X.part a) (t.Y.part b) good tendsto_id B' small).congr ?_
      intro p
      dsimp only [id, B', read]
      rw [← adv_add, ray_neg, add_neg_cancel, adv_zero]
    · simp [h]
  have tiny := vanishes.norm.eventually (gt_mem_nhds (by simpa using peak.pos))
  obtain ⟨p, hp, h⟩ := ((t.ray_tail j).and tiny).exists
  change ‖B p t.X.z (t.Y.piece t.P (-H))‖ < c at h
  rw [(hB p hp).row] at h
  exact h.not_ge peak.large

end Trial

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp
