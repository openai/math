module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.RRoomScreen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Morn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Screen

/-!
# Basin behind a candidate crown

Wrapper for use in opening the exterior.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option genSizeOf false
set_option genInjectivity false

open Ultra ZoomCalc Room

def skirt [Request] [Design] [Block] (H : KV 3 → K) (l a : ℝ) : Set (KV 4) :=
  zone H (K.real l) (K.real a * T.sZ * mon (s 268))

class CarapaceTheory : Prop where
  carapace [Request] [Design] [Forecast] [Block] {Hr : Hy (V 3 → ℝ)} {H : KV 3 → K}
      {l₁ l₂ a₁ a₂ : ℝ} :
    Harbor.CrownHeight Hr H →
    2.61 ≤ l₁ → l₁ < l₂ → l₂ ≤ 2.8 → a₁ < a₂ →
    ∃ W : Hy (Set (V 4)),
      Ev (Ell.Basin h Station.clearance W (terminus W)) ∧
      skirt H l₂ a₁ ⊆ kernel W ∧ hull W ⊆ skirt H l₁ a₂

export CarapaceTheory (carapace)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals
