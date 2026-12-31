module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendFinal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBasic

/-!
# Identification of printing beams on the layout

Downstream of checking the whole layout. `Fifth.Send.Printers` provides
`printers : Usually Printers`. The class also records room bounds for
placement.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth
open Fifth.Send

class Printers [Epoch] : Prop where
  final_mem : Ev (∀ i ∈ fibres, finalGate i ∈ layout)
  prints_iff : Ev (∀ p b, board.Prints p b ↔
    ∃ i ∈ fibres, p = i.port ∧ b = i.sender)
  print_label : Ev (∀ p, board.Printing p → optic.label p = quartet.out)
  print_room : Ev (∀ p, board.Printing p →
    ∀ q, board.HasPort q → p.gate = q.gate →
      (optic.label q).freq ∈ Set.Icc (1/2) 2 ∧
      (p ≠ q → 1/10 ≤ len ((optic.label q).dir - quartet.out.dir)))

export Printers (final_mem prints_iff print_label print_room)

variable [Epoch] [Printers]

theorem final_onBoard {i : ℋ Fibre} (h : Ev (i ∈ fibres)) : OnBoard (finalGate i) := by
  evt [h, final_mem] with hi hm
  exact hm i hi

theorem fibre_prints {i : ℋ Fibre} (h : Ev (i ∈ fibres)) :
    Ev (board.Prints i.port i.sender) := by
  evt [h, prints_iff] with hi hp
  exact (hp _ _).mpr ⟨i, hi, rfl, rfl⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
