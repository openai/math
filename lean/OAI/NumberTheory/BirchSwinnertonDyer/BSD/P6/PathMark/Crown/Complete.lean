module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Language
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Stroke
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Signal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Bell.Clapper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Reply

/-!
# Critical diagrams from the algebra model
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown
open Plate Paint CategoryTheory

public theorem filled (F : Type) [Field F] [CharZero F]
    {r : ℕ} {m : ℤ} (hl : 2 ≤ m) (hu : m ≤ r) : Filled F r m := by
  obtain ⟨S, hs⟩ := exists_carillon F
  obtain ⟨L, hp⟩ := has_lacuna S.A r S.tip
  exact filled_of (Bell.sharp F) hs hp hl hu

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown
