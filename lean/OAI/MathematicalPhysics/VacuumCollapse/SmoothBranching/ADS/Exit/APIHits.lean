module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APICalibration

/-!
# Additional calibration interfaces

* The exact part of the kickoff for calibrated curves:
  when the sleeve is active along a segment through c, we can
  identify the position in that chart. At a still end we can also
  match jets.
* Another frame identity used to read angular derivatives in
  the exit chart.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter
open scoped Topology

class HitsAPI : Prop where
  pos {l : Sleeve} {f k c} : l.Active f k c → 32 ≤ k →
    (f.cal l).pos c = l.map (l.atScri c)
  hits {l : Sleeve} {f k c} : l.Lit f k c → 32 ≤ k → ∀ᶠ c' in 𝓝 c, l.Hits f c'
  lit_open {l : Sleeve} {f k c} : l.Lit f k c → ∀ᶠ c' in 𝓝 c, l.Lit f k c'

open Cartan Ultra

def Lace.zeta (a : Lace) (f : Rig) (c : V 4) (i : Fin 3) : ℝ :=
  pair (D (a.A f) (a.L f) c i.succ) (a.N f c)

/-- Error in the angular N formula. -/
def Lace.angularN (a : Lace) (f : Rig) (c : V 4) (i : Fin 3) : V 6 :=
  D (a.A f) (a.N f) c i.succ -
    ((∑ j, (screen (sp c) i j - a.P f c i j) • a.E f c j) - a.zeta f c i • a.I f c)

class AngularAPI : Prop where
  angular {m k ρ z} {f : Hy Rig} {δ} {c : Hy (V 4)} :
    Blend m k ρ z f → m.Pad k ρ δ → m.Arc δ c →
    ∀ i : Fin 3, ‖(f.cal m.sl).angularN f c i‖ ≺[z.large] 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
