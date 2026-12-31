module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.PhaseProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Density

/-!
# Slot kernel transport inputs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith

namespace TapeMap

variable {R S : Arith} [Ambient R] [Ambient S]
variable {P : PrimePlaces R} {Q : PrimePlaces S} {L} {t : Tape P L} {u : Tape Q L}
variable {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [T2Space G]
variable {l : t.Label G} {l' : u.Label G}

omit [SecondCountableTopology G] [T2Space G] in
theorem Change.slots {m : AddMap R S} {r} (x : Change m r t u)
    (c : x.Cells l l') (ht : t.Valid) (hu : u.Valid) (hl : l.Valid) (hk : l'.Valid) :
    x.Slots l l' := by
  intro B w f
  apply c.slotK_eq ((hl.candidate_iff ht ..).mpr le_rfl) (fun _ => (hk.candidate_iff hu ..).mp)
  have top : rk (⊤ : (u.S B w).Cut) = r * rk (⊤ : (t.S B w).Cut) := by
    rw [← hl.cell_univ, ← hk.cell_univ, c _ _ _ .univ]
    exact x.slot_rank ..
  have h := (hl.slot_laws ht B w).rank f
  have k := (hk.slot_laws hu B w).rank f
  rw [top, x.mult, mul_assoc, ← h, mul_sub] at k
  exact sub_right_injective k

theorem slotInput : SlotInput where
  slots x := x.slots
  visible h := fun B y _ hs => h.separation.visible_cell h.label h.tape B y hs

end TapeMap

end OAI.NumberTheory.Langlands.ArithmeticIntersections
