module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Approved
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Workshop.Prize
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Enact
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Large
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ConfigExist

/-! Realizing late dates for every tower lets us initiate the theorem. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Workshop

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete

variable [Zenith]
open HalfDay

theorem earning (w : Workshop)
    [Wall.Reservoir.wellspring.full.NeBot]
    (available : Ubiquitous)
    (h : Approved {t | w.WorksAt t.g t.W.T}) :
    w.Initiated := by
  obtain ⟨P,hP,h⟩ := h
  refine initiate configsExist ?_
  intro B _ T _ F _ _
  refine ((validBig_common F).and (hP F)).mono fun g ⟨_,u⟩ => ?_
  exact enact (fun g _ _ T _ => P g → w.WorksAt g T) available h g B T u

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Workshop
