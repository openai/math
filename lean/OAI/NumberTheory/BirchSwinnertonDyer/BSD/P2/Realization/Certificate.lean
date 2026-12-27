module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectQuick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Presentation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Arch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Box

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Support and efficiency certificates
-/

namespace BSD.P2.Realization

open Box

variable (R : Realization)

theorem quick : R.rep.Quick R.plot := by
  exact R.quick_impl

theorem supported [R.World] : R.rep.Supported R.palette := by
  exact R.supported_impl

theorem cert [R.World] : R.rep.Cert R.plot R.palette :=
  { supported := R.supported
    quick := R.quick }

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
