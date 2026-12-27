module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Hub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Mirror

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.GaugeAccessor

/-!
# Pane gauges

On a pane the band gauges are by definition the hubs. This
characterization is available even prior to proving the critical
activation theorem (it will feed into the tiny leaf argument, via
the rectangular band rank).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

variable {C : Context} {X : Ribbon}

lemma pane_basis (C : Context) (hp : X.pane = X) (v k l) :
    X.basisB C v k l = X.hub C v k l := by
  exact (X.basisB_def ..).trans (Choice.band_pane X C hp v k l)

lemma Valid.pane_dress (hx : X.Valid C) (hp : X.pane = X) (v k l) :
    (X.wire C).dressB v k l = X.hubDress C v k l := by
  unfold TreeWire.dressB hubDress
  rw [Gauge.mask_eq _ hx.wire, ← pane_basis C hp]
  rfl

lemma Valid.pane_B (hx : X.Valid C) (hp : X.pane = X) (v k l) :
    ((X.wide C).band v).B k l = (X.hub C v k l).raw := by
  rw [wide_B, hx.pane_dress hp]; rfl

lemma Valid.pane_scalar (hx : X.Valid C) (hp : X.pane = X) (hs : X.coeff = 1) (v k l) :
    ((X.wide C).band v).B k l = C.specs.obj (X.frameRect C v k l) :=
  (hx.pane_B hp ..).trans (hx.hub_scalar (by rw [← hp,leaves_pane]) hs ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
