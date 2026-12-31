module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value

/-!
# Annual tender for PIT receipts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open Filter LatticeModifications
open scoped Ac

open PIT Supply

/-- Bench, gear and eye. -/
structure Tender where
  B : Bench
  R : Graded B.N Grade
  H : Heart
  e : B.Eye H

namespace Tender

variable (t : Tender)

abbrev m : Machine Unit where
  bench _ := t.B
  R _ := t.R

abbrev lamp : Lamps t.m := fun _ =>
  { H := t.H, eye := t.e, τ := ⟨fun _ => 0,fun _ => by simp⟩, factor := 1, pos := one_pos }

abbrev pp := Pkt t.B.N Grade
abbrev slip := Slip t.m ()
abbrev Cut (p : t.pp) := Sb (t.e.eval (t.m.wire () p))

abbrev Row (A : Tokens) := Sb (t.e.eval (t.R.v (deg A)))
abbrev Label := ∀ A, t.Row A
abbrev fare (a : t.Label) : Plate t.lamp := fun _ => a

def Due (a : t.Label) (p : t.pp) (c : t.Cut p) : Prop :=
  ∃ u : p.idx → t.slip, (∀ i, (u i).Valid (word (p.term i))) ∧
    c = (t.fare a).packet () p u

variable {I : Type} {M : Machine I} (l : Lamps M) (i : I)

abbrev annual : Tender := ⟨M.bench i,M.R i,(l i).H,(l i).eye⟩

lemma due_iff (P : Plate l) (p : (annual l i).pp) (c) :
    (annual l i).Due (P i) p c ↔
      ∃ u : p.idx → Slip M i, (∀ j, (u j).Valid (word (p.term j))) ∧ c = P.packet i p u := by
  constructor <;> rintro ⟨u,m,rfl⟩ <;>
    exact ⟨fun j => ⟨(u j).root,(u j).rest,(u j).fee⟩,
      fun j => ⟨(m j).principal,(m j).rest,(m j).mint⟩, rfl⟩

end Tender
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
