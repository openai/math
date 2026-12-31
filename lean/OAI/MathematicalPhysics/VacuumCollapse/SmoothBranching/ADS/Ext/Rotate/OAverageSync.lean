module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Match
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageSolver

/-!
# Interface for optical solver symmetry on a single axis

The stack statement of `B.Rotate.Match` will be deduced from this.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate

set_option autoImplicit false

public section

open ZoomCalc Avg

class PhaseTheory : Prop where
  sync [Zoom] {σ i : Type} [Finite σ] [Finite i]
    {U U' : Device i} {H H' : Series σ (OP i)}
    {S Ω w ε B Q} {S' Ω' w' ε' B' Q'} {φ Y c flip π D} :
    U.Session S Ω w ε B Q H →
    U'.Session S' Ω' w' ε' B' Q' H' →
    Coverage π D S S' →
    PhaseDomain φ Y c Ω Ω' →
    DeviceMatch φ Y c flip Ω Ω' B B' U U' →
    InSync π D (WaveMatch φ Y c (Mirror flip) 2) H H' →
    AxisSync φ Y c flip π D U U' H H' ∧
      InSync π D (PhaseMatch φ Y c 2) (U.turn H) (U'.turn H')

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate
