module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge

/-!
# Total bundle and arrow operations

Convenience for defining outputs of a limiting process *ahead* of furnishing
integrability hypotheses. Once supplied, `toTotal` witnesses the canonical
relationship.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  (p : Passage U R S) (A B : ∀ i, (R i).Bundle)

open Classical

/-- Canonical bundle limit as a total operation. -/
def total : S.Bundle :=
  if u : UI U A then p.lim u else 0

theorem total_of (u : UI U A) : p.total A = p.lim u := dite_eq_left u

/-- Bridge to the total limit. -/
def toTotal {A : ∀ i, (R i).Bundle} (u : UI U A) :
    Bridge p A (p.total A) :=
  (p.total_of A u).symm ▸ p.bridge u

def totalMor (f : ∀ i, Mor (A i).obj (B i).obj) : Mor (p.total A).obj (p.total B).obj :=
  if h : UI U A ∧ UI U B then
    (p.toTotal h.1).mor (p.toTotal h.2) f else 0

theorem totalMor_of (u : UI U A) (v : UI U B) (f) :
    p.totalMor A B f = (p.toTotal u).mor (p.toTotal v) f := dite_eq_left ⟨u, v⟩

/-- Cut under the canonical total limit; returns a limit if there is one. -/
def totalCut (c : ∀ i, (A i).Cut) : (p.total A).Cut :=
  if h : ∃ X, ∃ u : UI U A, (p.toTotal u).Cut c X then h.choose else ⊥

theorem totalCut_spec (u : UI U A) {c} (h : ∃ X, (p.toTotal u).Cut c X) :
    (p.toTotal u).Cut c (p.totalCut A c) := by
  have hh : ∃ X, ∃ u' : UI U A, (p.toTotal u').Cut c X := by
    obtain ⟨X, h⟩ := h
    exact ⟨X, u, h⟩
  rw [totalCut, dite_eq_left hh]
  obtain ⟨_, h'⟩ := hh.choose_spec
  exact h'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage
