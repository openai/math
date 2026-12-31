module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Dust
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.StageBase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.GraftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.StripClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Stamp

/-!
# K treasury

Splitting for any selection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Literal

variable {lens : Unit} [Observer lens]

open Thin Desk Filter NumberField
open scoped Topology
open Real (log exp)

set_option autoImplicit false

variable [VerticalSystem] [SaveAPI] {V : Venue} {P : File V → Prop}

namespace Selection
variable (s : Selection P)
include s

lemma start (F) (h : P F) : Funded F :=
  funding Set.univ _ (.special _ (s F h))

theorem funds (F) (h : Generated P F) : Funded F :=
  h.funded s.start

theorem phi_le (F) (g : Generated P F) : F.phi ≤ F.cap := by
  obtain ⟨w⟩ := s.funds F g _ F.A.realizes_pick
  rw [w.phi]
  exact Ordinary.potential_le w.badge

/-- Trivial zero packet at every target specification. -/
theorem zero_packet {r : Leaf} (hn : 0 < r.N)
    {l : Law P} {h} (k : l.Feasible h) :
    ∃ x : Packet V P l.rigid r, x.n = 1 ∧ x.e = 0 ∧ h x.u = 0 := by
  obtain ⟨x,n,e,c⟩ := Dust.exists_packet hn P l.rigid
  exact ⟨x,n,e,le_antisymm
    ((k.le_phi _ x.legal).trans ((s.phi_le _ x.legal).trans_eq c))
    (k.nonneg _)⟩

theorem strip : StripLaw V P := by
  have : Kit V := kit
  apply stripLaw
  intro F h
  obtain ⟨_,u,rfl⟩ := s _ h
  cases u <;> exact ⟨Frame.total_seq _,Gem.separates _⟩

theorem budget : BudgetPrinciple P := Literal.budget s.strip

end Selection

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
