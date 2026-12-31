module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.GlassLaw.Glass
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Pecunia
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Shelter

/-!
# Keeper from matched scans
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
open LatticeModifications PIT Emission
open Galley


set_option backward.isDefEq.lazyProjDelta false

theorem keeperLaw [DayLaw] [CastLaw] [CanvasLaw] [Test.OperatorLaw]
    [Bear.PressLaw] [InkLaw] [GlassLaw] :
    KeeperLaw where
  issue W v Ω b h := by
    obtain ⟨a₀, o₀⟩ := h.abundantBoth Ω
    have m := GlassLaw.shines W v Ω b h a₀ o₀
    obtain ⟨k, x⟩ := a₀.shelter m.1
    obtain ⟨l, y⟩ := o₀.shelter m.overcast
    obtain ⟨ds, dk⟩ := x.keeper a₀.stores
    obtain ⟨es, el⟩ := y.keeper o₀.stores
    exact ⟨_, _, dk, el, m.visa o₀ x.toLoaded y.toLoaded⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
