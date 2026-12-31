module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.WireAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumTuned

/-!
# Through itinerary existence

See Cj, Vd.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Stab Param

variable [Cal.Device] [Annual] [Drum] [Built] [Badges] [Ribbons]
  [Bench] [Stock] [Scope]

class TrekAPI : Prop where
  menu [Scale] :
    ∃ F : Hy (Finset ℝ), Std YY F ∧ Ev (∀ x ∈ F, 0 < x ∧ x < cal.P) ∧
      ∀ {τ : Hy Trial} {s t : Hy ℝ} {f : Hy Track},
        Alive s → Travels g₀ s t f → Here s τ →
          ∃ w : Hy Trek, Trek.Ready F cal.P (Ch.metric (linT (factory τ.req))) s t f w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
