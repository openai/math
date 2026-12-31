module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Replica
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Stature
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Tokens

/-!
# Histories of replicas
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

namespace Snapshot

variable {c : LocalScene p N} {B J L' : Type} {τ : J → ℝ} [Finite L] [Finite L'] [Fintype J]

variable {x : Snapshot c B τ L} {z : Snapshot c B τ L'} {n : ℕ}

omit [Fintype J] in
lemma Replica.revenue (h : Replica x n z) : Revenue c x.cash z.cash := by
  induction h with
  | single => exact .single
  | pull f _ ih => exact ih.pull f
  | rename e _ ih => exact ih
  | blend _ _ _ ih ik => exact ih.multiply ik

lemma Replica.histories (h : Replica x n z) (a : B) :
    ∃ see : Fin n → z.Token → x.Token,
      (∀ j v t u, (z.tag a).fmt.eqAt v t u → (x.tag a).fmt.eqAt v (see j t) (see j u)) ∧
      ∀ b t, (z.tag b).score t = ∑ j, (x.tag b).score (see j t) := by
  induction h with
  | single => exact ⟨fun _ => id, fun _ _ _ _ => id, fun _ _ => by simp⟩
  | pull _ _ ih => exact ih
  | rename _ _ ih => exact ih
  | @blend n m M _ y z _ _ _ ih ik =>
    obtain ⟨f,hf,sf⟩ := ih
    obtain ⟨g,hg,sg⟩ := ik
    refine ⟨Fin.addCases (fun i t => f i (y.split z t).1) (fun i t => g i (y.split z t).2),
      ?_, ?_⟩
    · intro i v t u h
      rw [split_eqAt] at h
      refine Fin.addCases ?_ ?_ i
      · intro i
        simp only [Fin.addCases_left]
        exact hf i v _ _ h.1
      · intro i
        simp only [Fin.addCases_right]
        exact hg i v _ _ h.2
    · intro b t
      rw [split_score, sf, sg, Fin.sum_univ_add]
      simp
end Snapshot

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
