module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.AuroraDisk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FullSeries

/-!
## Integral disk parameter and frames
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

open Real
variable (P : Pencil) (v : AbsPlace)

/-- Good reduction package at a place. -/
structure Sound : Prop where
  full : P.IsFull
  metric : P.MetricLaws v
  prod : P.ProdLaw v
  disks (x : P.Point) : Nonempty (P.Disk v x)

variable {P v} {x : P.Point}

def Sound.disk (h : P.Sound v) (x : P.Point) : P.Disk v x := (h.disks x).some

lemma Sound.nonarch (h : P.Sound v) : ¬ v.IsArch := h.metric.nonarch

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
