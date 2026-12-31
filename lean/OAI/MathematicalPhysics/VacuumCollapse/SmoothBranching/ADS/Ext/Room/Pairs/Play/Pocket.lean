module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Core

/-!
Disjointness and stability of the oriented polar pockets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Play

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Cal Polaris
open scoped Matrix

structure Safe [Zoom] {P : Pier} (V : Vega P) : Prop where
  unique {x b b'} : x ∈ cap P b → x ∈ cap P b' → b = b'
  tip {x y} : x ∈ tip P → y ∈ P.box P.T x → y ∈ tip P
  win {x y b} : x ∈ V.win b → y ∈ P.box P.T x → y ∈ V.win b
  orient {x b} : x ∈ cap P b → 2 ≤ |x 3|

class SafeTheory : Prop where
  safe [Zoom] {P : Pier} {V : Vega P} {r : Rates} {g : Layer} :
    Climate P r g → V.Good g r.w r.model → Safe V

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Play
