module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Defs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone.Diagonal

/-! Completeness in cost or in ball radii. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ACloud

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable (A : ACloud E X)

/-- Along a sequence, if errors cost arbitrarily little into any
positive ball (Cauchy), take a limit. This version preserves any
tail cost bound, including exact ball bounds (cost zero).
-/
theorem complete (x : ℕ → A.tame)
    (h : ∀ r, 0 < r → ∀ c, 0 < c →
      ∃ i, ∀ᶠ n in atTop, A.fee ((x n:X) - x i) r ≤ c) :
    ∃ y : A.tame, ∀ (i : ℕ) (r c),
      (∀ᶠ n in atTop, A.fee ((x n:X) - x i) r ≤ c) →
        A.fee ((y:X) - x i) r ≤ c := by
  have S : E.Stone (ℕ → X) := .pi fun _ => A.stone
  obtain ⟨y,w⟩ := S.diagonalCost A.stone (fun n => (x n:X)) (fun n => (x n:X))
  have cost (i : ℕ) (r c) (t : ∀ᶠ n in atTop, A.fee ((x n:X) - x i) r ≤ c) :
      A.fee (y - x i) r ≤ c := by
    have e : E.Equivar (fun p : (ℕ → X) × X => p.2 - p.1 i) :=
      fun _ _ => (smul_sub ..).symm
    specialize w _ ((S.prod A.stone).preimage A.stone e (A.compact r)) c
    simp only [mem_preimage,e _ _] at w
    exact w t
  refine ⟨⟨y,?_⟩,cost⟩
  intro c hc
  obtain ⟨i,j⟩ := h 1 zero_lt_one _ (ENNReal.half_pos hc.ne')
  obtain ⟨r,s⟩ := (x i).property _ (ENNReal.half_pos hc.ne')
  refine ⟨1+r,?_⟩
  rw [← sub_add_cancel y (x i:X)]
  exact (A.fee_add ..).trans ((add_le_add (cost _ _ _ j) s).trans (ENNReal.add_halves _).le)

theorem ball_complete (x : ℕ → A.tame)
    (h : ∀ r, 0 < r → ∃ i, ∀ᶠ n in atTop, (x n:X) - x i ∈ A.ball r) :
    ∃ y : A.tame, ∀ i r,
      (∀ᶠ n in atTop, (x n:X) - x i ∈ A.ball r) → (y:X) - x i ∈ A.ball r := by
  obtain ⟨y,w⟩ := A.complete x (fun r hr _ _ => by
    obtain ⟨i,j⟩ := h r hr
    exact ⟨i,j.mono (fun _ hj => (A.fee_free hj).le.trans zero_le)⟩)
  exact ⟨y,fun i r t => A.fee_zero_iff.mp
    (nonpos_iff_eq_zero.mp (w i r 0 (t.mono fun _ ht => (A.fee_free ht).le)))⟩

end ACloud

end OAI.NumberTheory.Langlands.BlochKato.TP
