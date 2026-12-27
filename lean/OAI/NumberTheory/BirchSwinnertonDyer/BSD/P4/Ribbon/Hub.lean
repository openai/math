module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WireData
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HubImpl

/-!
# Rectangular band gauge

The hub is a strict gauge for the band cell when the star has no
leaves. This is part of the construction of strict band gauges for
general smooth stars via critical activation.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
open Log

variable (X : Ribbon) (C : Context)

/-- Hub gauge, appropriate when the star has no leaves. -/
noncomputable def hub (v k l) : Gauge (((X.wireData C).cellB v k l).raw C (X.axes C)) := by
  exact HubChoice.gauge X C v k l

@[expose, instance_reducible] def hubDress (v : Place ℚ) (k l : ℝ) : Dress C :=
  ⟨_,_,X.hub C v k l⟩

variable {X C}

theorem Valid.hub (hx : X.Valid C) (he : X.leaves = ∅) (v k l) :
    (X.hubDress C v k l).Valid := by
  exact HubChoice.valid hx he ..

theorem Valid.hub_scalar (hx : X.Valid C) (he : X.leaves = ∅) (hs : X.coeff = 1) (v k l) :
    (X.hub C v k l).raw = C.specs.obj (X.frameRect C v k l) := by
  exact HubChoice.raw hx he hs ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
