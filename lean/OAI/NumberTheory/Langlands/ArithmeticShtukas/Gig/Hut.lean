module
public import OAI.NumberTheory.Langlands.LatticeModifications.AtriumDepot
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Plate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Hut

/-!
# The actual hut

Use actual exposures when available (same choice as the Crest rig).
Presentation at just a polish; higher warranty instead required
to obtain performance laws.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Stereo Choreo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}]

def hut (W : Palace S) {p : Nat.Primes} {e : (W.B.prime p).Eval}
    (l : S.Scope p) (pol : (W.act p e).Polished) : Hut W.shop (W.o p e) l where
  x := ((W.act p e).issuer pol).tailor
  win := ((W.act p e).plate pol W.shop l).win
  ask := ((W.act p e).plate pol W.shop l).ask
  still _ _ _ _ := @Classical.epsilon _ ⟨⟨fun _ => ⊤⟩⟩ Sight.Film.Exposed

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
