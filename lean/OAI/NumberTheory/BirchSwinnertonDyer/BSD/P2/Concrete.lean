module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Status
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls

/-!
# Concrete instance of the numerical RR interfaces
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

instance : RREnergy Seam where
  rrEnergy s := s.energy
  nonneg _ := Profile.energy_nonneg _
  eq_zero := Seam.energy_eq_zero
  rev_eq _ := Profile.energy_transpose _

lemma Seam.rrEnergy_eq (s : Seam) : rrEnergy s = s.energy := rfl

/-- Edges from a child to its parent are required to have support bounded
in positive time. -/
instance : ParentEdges Seam where
  toParent s := ∃ T, ∀ z, s z ≠ 0 → z.t ≤ T

lemma Seam.toParent_iff (s : Seam) : toParent s ↔ ∃ T, ∀ z, s z ≠ 0 → z.t ≤ T := .rfl

lemma Profile.Compact.toParent {s : Seam} (h : s.Compact) : toParent s :=
  let ⟨_, h⟩ := h
  ⟨_, fun z hz => (le_abs_self _).trans (h z hz)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
