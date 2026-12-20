module

public import OAI.NumberTheory.BSD.C05.Grid.Raise.API
public import OAI.NumberTheory.BSD.C05.Grid.Calls.API
public import OAI.NumberTheory.BSD.C05.Initial.Casting
public import OAI.NumberTheory.BSD.C05.Frame.Shadow.Output
import OAI.NumberTheory.BSD.C05.Grid.Raise.Chain

/-!
# From frames through call realization

Casting gives starters with Art meeting the frame inputs;
the frame theorem produces shadows of their PP lattices on a subsequence.
Realize their numerical profiles exactly, yielding the diagrams required
for selection.
-/

namespace OAI.NumberTheory.BSD.C05
set_option autoImplicit false

public theorem raiseAPI [Calls.API] [Initial.Casting] [ShiftFromFrame] : RaiseAPI where
  output rich M W tri := by
    obtain ⟨t, ht⟩ := Initial.Casting.start rich W tri
    obtain ⟨β, K, hβ, hK, hs⟩ := ShiftFromFrame.output (fun n => (t n).framed) ht
    refine ⟨β, K, hβ, hK, ?_⟩
    intro b _ Y hp B e ι _ _
    obtain ⟨φ, _, σ, h⟩ := hs ι
    exact h.hasDiagrams fun n => (t (φ n)).art.realize_shadow hp e (σ n)

end OAI.NumberTheory.BSD.C05
