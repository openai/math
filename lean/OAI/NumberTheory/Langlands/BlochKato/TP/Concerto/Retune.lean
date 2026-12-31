module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Tail
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Utility

/-! Changing stream weights. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Concerto

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {w : ℕ → ℝ≥0} (C : Concerto E w)

abbrev retune (v : ℕ → ℝ≥0) (hp : ∀ k, 0 < v k) : Concerto E v :=
  { C with w_pos := hp }

variable {S : Finset ℕ} {t : C.Test}
variable {v : ℕ → ℝ≥0} {hp : ∀ k, 0 < v k}
variable {z : C.Score}

theorem solution_retune_of {a : ℝ≥0} (h : ∀ k, w k ≤ v k * a)
    (hz : C.Solution S t z) : (C.retune v hp).Solution S t z := by
  refine ⟨?_,hz.2⟩
  intro c hc
  obtain ⟨r,g⟩ := hz.1 c hc
  refine ⟨a*r,E.payMono g fun m hm x => ⟨fun k => ?_,(hm x).2⟩⟩
  change _ ∈ (C.voice x k).ball (v k * (a*r))
  rw [← mul_assoc]
  exact (C.voice x k).mono (mul_le_mul_left (h k) r) ((hm x).1 k)

end Concerto

end OAI.NumberTheory.Langlands.BlochKato.TP
