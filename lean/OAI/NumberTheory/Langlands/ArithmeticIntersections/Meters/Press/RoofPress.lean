module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.CloudBill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press

/-!
# Raw-system roofs
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]


namespace Press

variable [HaveSys] {d : Press B}

@[implicit_reducible] def Foyer.roof (g : d.Foyer) (p) : d.c.Roof p g.R where
  k := g.k
  res := g.res
  scans := g.scans
  voice := g.voice

@[implicit_reducible] def Ready.roof (h : d.Ready) (n) (p) : d.c.Roof p (d.L n) where
  k := d.k n
  res := h.results n
  scans := h.scans n
  voice := h.voice n

end Press
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
