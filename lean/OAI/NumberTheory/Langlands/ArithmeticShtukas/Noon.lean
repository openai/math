module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Workshop.Earning
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Reservoir
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Olympus.Spine
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Exists

/-! Initialization principle -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications _root_.Filter HalfDay
open scoped AG.Concrete Concrete

variable [Zenith]

public theorem ubiquitous : Ubiquitous := by
  intro F _ _ g _ P consume
  refine Olympus.withRemarkable g (P := @P) ?_
  intro W _
  obtain ⟨h,rfl⟩ := Hanger.available W
  exact consume h

public theorem noon (w : Workshop)
    (h : Approved {t | w.WorksAt t.g t.W.T}) :
    w.Initiated := by
  have := Wall.Reservoir.wellspring_neBot
  exact @Workshop.earning _ w _ ubiquitous h

end OAI.NumberTheory.Langlands.ArithmeticShtukas
