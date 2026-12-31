module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor.Oven
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealSession

/-!
# Readouts at a leading pilot

Basic formulas shared with the compact transactions (F D5), and in
reading payments on earlier rays (F D8).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

namespace Elastic.Taylor.Oven.Patch

variable [Zoom] (b : Patch)

/-- Connection. -/
def gamma (x : Pnt) :=
  EE.christ (b.bg x)⁻¹ (fun i => b.der 0 i b.bg x)

/-- Connection variation at a label. -/
def bend (p : Freq) (h : Wave) (x : Pnt) :=
  EE.linChrist (b.bg x)⁻¹ (fun i => b.der 0 i b.bg x)
    (h x) (fun i => b.der p i h x)

/-- Divergence of a contravariant density at a label. -/
def div (p : Freq) (F : Wave) (x : Pnt) : SW.Vec KC :=
  EE.divDen (b.gamma x) (F x) (fun i => b.der p i F x)

/-- Connection variation contracted with a density. Here `p` is the momentum of `h`. -/
def bendOn (p : Freq) (h : Wave) (F : SW.Mat KC) (x : Pnt) : SW.Vec KC :=
  fun k => ∑ i, ∑ j, b.bend p h x k i j * F i j

end Elastic.Taylor.Oven.Patch

open Place

namespace Session

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {a : Atlas b} (s : Session a) (n : Node b.page)

/-- Signed leading frequency of the parent in the common packet frame. -/
def scribe : K :=
  n.prev?.elim 0 (fun u => a.freq u.1.node * a.weight s.cell u.1 s.parent)

/-- Multiply a payment by this scalar to normalize the leading density pair,
in the conventions of `EE`, to the product of a leg factor and the tree amplitude. -/
def normer : K := -(2 * s.scribe n) / a.freq n ^ 3

end Session

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
