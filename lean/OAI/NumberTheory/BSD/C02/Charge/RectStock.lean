module

public import OAI.NumberTheory.BSD.C02.Model.BoxFacts

/-!
# Existence of branch complementary factors

Convenience wrappers combining the discrete rectangle theory with prism
existence, here without need for compatibility between different number
fields (so using exactly an existing formalization for existence).
-/

public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open RankCircuits

/-- The existing single-field result needed here. -/
class LegacyPrism : Prop where
  api : PrismAPI

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem exists_branchPacket [LegacyPrism] (v : FinEmb K p) (j : ℤ) :
    ∃ P : RingPrism p, Nonempty (BranchPacket P v) ∧ j ≤ P.J := by
  let := LegacyPrism.api
  obtain ⟨Q,_⟩ := PrismAPI.fine v j 1 one_pos
  let P : RingPrism p := { Q with J := j, residue := Q.q_gt }
  exact ⟨P, ⟨{ Q with }⟩, le_rfl⟩

theorem exists_branchRect [LegacyPrism] [BoxFacts] (v : FinEmb K p) (j : ℤ)
    (m : ℕ) (h : ℝ) :
    ∃ (P : RingPrism p) (B : BranchPacket P v) (hj : j ≤ P.J)
      (k N : ℕ) (c : P.T K),
      B.RectComp (⟨j,hj⟩,1) m k c N ∧ h ≤ N * P.μ := by
  obtain ⟨P, ⟨B⟩, hj⟩ := exists_branchPacket v j
  obtain ⟨N,hN⟩ := exists_nat_gt (h / P.μ)
  obtain ⟨k,c,hc⟩ := B.exists_rectComp_any (⟨j,hj⟩,1) m N
  exact ⟨P,B,hj,k,N,c,hc,(div_le_iff₀ P.μ_pos).mp hN.le⟩

theorem exists_branchRect_self [LegacyPrism] [BoxFacts] (v : FinEmb K p) (j : ℤ)
    (m : ℕ) :
    ∃ (P : RingPrism p) (B : BranchPacket P v) (hj : j ≤ P.J)
      (N : ℕ) (c : P.T K),
      B.RectComp (⟨j,hj⟩,1) m m c N ∧
      N * P.μ = (p.val : ℝ)^(-j) * Real.log p.val := by
  obtain ⟨P, ⟨B⟩, hj⟩ := exists_branchPacket v j
  obtain ⟨c,hc⟩ := B.exists_rectComp (i := (⟨j,hj⟩,1)) (m := m) (N := P.e ⟨j,hj⟩)
    le_rfl (by simp)
  exact ⟨P,B,hj,_,c,hc,P.e_mul _⟩

end OAI.NumberTheory.BSD.C02
