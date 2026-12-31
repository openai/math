module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.RedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.CellAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.TemplateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Engine
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.RedProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Handoff
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.TemplateProof

/-!
# Edge providers

Imports the proofs of this folder's interfaces; `GeometryAPI` uses
`AP.PhysicalAPI`.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Main

set_option autoImplicit false

open Pulse Pulse.Edge

scoped instance : EngineAPI := engines
scoped instance : RedAPI := reds
scoped instance : CellAPI := cells
scoped instance : TankAPI := tanks
scoped instance [AP.PhysicalAPI] : GeometryAPI := geometries
scoped instance : TemplateAPI := templates

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Main
