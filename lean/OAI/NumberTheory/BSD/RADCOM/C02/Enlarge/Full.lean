module
public import OAI.NumberTheory.HeckeWeil.G.Frame

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Enlarge
open OAI.NumberTheory.HeckeWeil.G

/-- All label permutations allowed as gates. -/
class Full (F : Frame) : Prop where
  realize (A B : F) (f : ∀ ω, F.L A ω ≃ F.L B ω) :
    ∃ g : A ⟶ᵍ B, ∀ ω, F.eval g ω = f ω

end OAI.NumberTheory.BSD.RADCOM.Enlarge
