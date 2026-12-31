module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Exit
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.TailProof
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.CompactProof
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.DeckProof
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.CoatProof

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

public theorem spec : Spec :=
  assemble deckSpec coatSpec compactSpec tailSpec

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer
