module

public import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
public import OAI.MathematicalPhysics.NewtonianGravity.Fiber
public import OAI.MathematicalPhysics.NewtonianGravity.LevelBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Small
public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Pos.Lifetime
public import OAI.MathematicalPhysics.NewtonianGravity.Volume
public import OAI.MathematicalPhysics.NewtonianGravity.JacobiBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dichotomy
public import OAI.MathematicalPhysics.NewtonianGravity.Volumes
public import OAI.MathematicalPhysics.NewtonianGravity.MainBasic
public import OAI.MathematicalPhysics.NewtonianGravity.RecedesOps
public import OAI.MathematicalPhysics.NewtonianGravity.One.Turing
public import OAI.MathematicalPhysics.NewtonianGravity.One.Results
public import OAI.MathematicalPhysics.NewtonianGravity.One.Exclusions
public import OAI.MathematicalPhysics.NewtonianGravity.One.Dilation
public import OAI.MathematicalPhysics.NewtonianGravity.One.Volume.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Specs
public import OAI.MathematicalPhysics.NewtonianGravity.One.Miss.Both
import OAI.MathematicalPhysics.NewtonianGravity.Three
import OAI.MathematicalPhysics.NewtonianGravity.One.Assembly
import OAI.MathematicalPhysics.NewtonianGravity.One.Volume.Palette
import OAI.MathematicalPhysics.NewtonianGravity.One.Miss.Bilateral
import OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Main

/-!
# Paper I: thresholds

* `OAI.MathematicalPhysics.NewtonianGravity.One.thresholds` (Theorem 1.1)
* `OAI.MathematicalPhysics.NewtonianGravity.One.support` (Theorem A)
* `OAI.MathematicalPhysics.NewtonianGravity.One.realization` (Theorem B)
-/

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.One

/-! ### Construction -/

theorem construction : Volume.Construction :=
  Assembly.construction Three.encounter Three.crossingAPI

theorem paletteBlocks : Rates.PaletteBlocks :=
  Volume.paletteBlocks construction

theorem bilateral : Miss.Bilateral :=
  Miss.bilateral construction

/-! ### Final results -/

theorem strongRealization : StrongRealization :=
  strongRealization_of endsVolume (Rates.anomalousStrong paletteBlocks)

theorem realization : Realization :=
  StrongRealization.realization strongRealization

theorem support : Support :=
  support_of endsVolume exclusions realization

theorem thresholds : Thresholds :=
  thresholds_of endsVolume exclusions realization

theorem twoLifetimes : TwoLifetimes :=
  Realization.twoLifetimes realization

end OAI.MathematicalPhysics.NewtonianGravity.One
