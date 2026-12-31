module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelPort
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.NewsPowerAPI

/-!
# Charge from news

Integrate the aspect transport equations to read off the spatial-end
charge: the shear leaves half the memory; C retains double-divergence
of this terminal shear and one quarter the hard-flux integral, and M
retains (negative) curl-divergence of terminal shear. The limits are
strong in angular jets; `Tint` also controls other slots and rates on
the relevant scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open News Ultra
open scoped Matrix Matrix.Norms.Elementwise

def terminalShear (f : News) (n : V 3) : Mat 3 3 := (1/2 : ℝ) • News.memory f n

def bill (f : News) : Charge where
  C n := dd (terminalShear f) n + 2 * News.energy f n
  M n := - curlQ (divQ (terminalShear f)) n

class MeterAPI : Prop where
  tint {f : News} (hf : G.HasDecay f) : Tint f (bill f)
  close {f₀ : News} {f : Hy News} (hf₀ : G.HasDecay f₀) (h : Almost f₀ f) {n : Hy (V 3)}
    (hn : Ev (n ∈ sky)) : (bill f).C n - (bill f₀).C n ≺ 1
  match_bill {f₀ f : News} {δ m : ℝ} {o : Rose} (hf₀ : G.HasDecay f₀) (hf : G.HasDecay f)
    (h : Power.Match f₀ (fun n => 1/2 * (bill f₀).C n) δ f) (hs : (bill f₀).Static o m) :
    (bill f).Static o m

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt
