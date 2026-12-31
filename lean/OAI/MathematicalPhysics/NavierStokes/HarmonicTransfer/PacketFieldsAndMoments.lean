module

public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoordinatesAcrossLayer
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket

/-!
# Packet fields and moments on vertical slabs

Notation for adding geometric variables to packet fields:
`a` → `a.ySlab` → `a.qSlab`.
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

public meta section

/-- Cache the typeclasses for discs. We align the class arguments as they would be
synthesized from a local instance of `NormedAddCommGroup`. Use like
`fast_stage Scene` in the namespace for your scoped instances.
Like `fast_instances`, only reducible aliases (for data). -/
scoped macro "fast_stage " E:term:max : command => `(
  fast_pair 𝓡 $E
  scoped instance (priority := high) :
    @IsUltrametricDist $E
      (@PseudoMetricSpace.toDist _
        (@SeminormedAddCommGroup.toPseudoMetricSpace _
          NormedAddCommGroup.toSeminormedAddCommGroup)) := inferInstance)

end

@[expose] public noncomputable section

variable [Scale]
variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Choice of cap radius for the local strip variable `q`. In particular,
common domains are used even when comparing stages with different losses
in transverse derivatives. -/
class CellCap (a : Tile X) where
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ qBand.margin

-- Let the emission specialization reduce to the original band.
attribute [reducible] CellCap.radius

abbrev Tile.qBand (a : Tile X) [CellCap a] : Band :=
  qBandMk (CellCap.radius a) CellCap.radius_pos CellCap.radius_le

abbrev Tile.ySlab (a : Tile X) := a.prod yBand.tile
abbrev Tile.qSlab (a : Tile X) [CellCap a] := a.ySlab.prod a.qBand.tile

/-- Packets on bands `y` (continuum or virtual-cell index), as well as
the phase/time/axial variables. -/
abbrev Tile.Ypk (a : Tile X) := Packet a.ySlab

/-- Particle packets: as `Tile.Ypk`, also with a strip coordinate `q`. -/
abbrev Tile.Qpkt (a : Tile X) [CellCap a] := Packet a.qSlab

@[reducible]
instance : CellCap slab where
  radius := yBand.radius
  radius_pos := qBand.radius_pos
  radius_le := qBand.radius_le

abbrev ySlab := slab.ySlab
abbrev qSlab := slab.qSlab
abbrev Ypk := slab.Ypk
abbrev Qpkt := slab.Qpkt

/-- Density, axial flux, and pressure increment (in reduced convention)
over a strip (or collection of strips).

These are *per unit label y*, i.e. multiply by eta to get the actual
contribution of one cell. -/
abbrev Mom := Ypk × Ypk × Ypk

abbrev Mom.n (m : Mom) := m.1
abbrev Mom.j (m : Mom) := m.2.1
abbrev Mom.g (m : Mom) := m.2.2

namespace FastPack

fast_stage Mom

end FastPack

end
end HarmonicTransfer

end OAI.MathematicalPhysics.NavierStokes
