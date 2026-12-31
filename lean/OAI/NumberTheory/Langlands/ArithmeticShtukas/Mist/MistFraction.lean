module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bulk
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Finite

/-!
# Fractions in absolute air

Absolute air is directly finite: every mono or epi endomorphism
is invertible (`Icarus.Finite`). Thus we can recover
a ratio from a graph condition.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mist

open LatticeModifications
open scoped Ac

/-- All endomorphism rings satisfy a strong direct finiteness. -/
def Steady (C : Ac) [Abel C] : Prop :=
  ∀ {X : C} (f : Mor X X), (f.Monic ∨ f.Epic) → f.IsIso

section
variable {I : Type} {U : UFrame I} {C : I → Ac.{0}}
    [∀ i, Abel (C i)] [∀ i, Measured (C i)] (b : Bulk U C)

variable [Serre.Available.{0}]

theorem steady : Steady b.plan.cat := by
  intro X g h
  exact Icarus.end_iso b X g h

end

variable {C : Ac.{0}} [Abel C] {X Y Z : C}

/-- Denominator equation for an operator `f`. -/
structure Ticket (f : Mor X Y) (p : Mor X X) (q : Mor X Y) : Prop where
  iso : p.IsIso
  seq : p ≫ₐ f = q

/-- Range agreement with a graph buys a ticket.
Here `a,b` are pairs, with `l,r` as projections. -/
theorem Steady.ticket (h : Steady C)
    {f q : Mor X Y} {p : Mor X X} {a b : Mor X Z}
    {l : Mor Z X} {r : Mor Z Y}
    (al : a ≫ₐ l = aid X) (ar : a ≫ₐ r = f)
    (bl : b ≫ₐ l = p) (br : b ≫ₐ r = q)
    (same : a.range = b.range) :
    Ticket f p q := by
  constructor
  · apply h
    right
    rw [Mor.epic_iff_range, ← bl, Mor.range_seq, ← same, ← Mor.range_seq, al, Mor.range_aid]
  · have ha : a.Monic := by
      apply Mor.Monic.of_seq (g := l)
      rw [al]
      exact (IsoA.refl _).hom_monic
    obtain ⟨k,hk⟩ := ha.exists_lift b same.ge
    rw [← bl, ← br, ← hk, Mor.seq_assoc k a l, al, Mor.seq_aid, ← ar, Mor.seq_assoc]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mist
