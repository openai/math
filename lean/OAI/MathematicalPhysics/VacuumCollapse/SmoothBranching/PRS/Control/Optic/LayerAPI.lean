module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Blade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Proper

/-!
# Layer extraction contract

Source readings from the exterior. Compare `Optic.Blade` (raw
definitions), `Optic.Face` (sources in the zoom games) and
`Optic.Portrait` (solver using the sources).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Cyl Ultra Stab.Laser Stab.Laser.GlobalK
open Games

/-- Source regularity, compatibility with the overlap reader, and evaluation.
No need to know how the histories were constructed; in particular we can
transfer from source accuracy to rate estimates after rebasing. -/
structure LayerFacts (w : Theater) (r : Ask) (bg : Hist Film) (u : Hist (Duo Film)) : Prop where
  style (n : ℕ) :
    ∀ ℓ : ℝ, Style w r n (source w r n bg u ℓ)
  poly (n : ℕ) :
    ∃ D : ℕ, Ev (P1 D (source w r n bg u))
  odd {n : ℕ} :
    Odd n →
    Ev (∀ ℓ i, (source w r n bg u ℓ i).1 = 0 ∧
      (source w r n bg u ℓ i).2.1 = 0)
  legible {n : ℕ} {T : ℝ} :
    Accuracy w r n n bg u →
    Games.Range Way.L T →
    ∀ ℓ : ℝ, Legible w r T (source w r n bg u ℓ) (screen w r T n bg u ℓ)
  rate {n : ℕ} :
    Accuracy w r n n bg u →
    DelRate w r n (bg w.scale.a) (u w.scale.a)

class LayerAPI : Prop where
  facts {w : Theater} {r : Ask} {d : Hy Gain} {Γ : Hy WaveFn}
      {bg : Hist Film} {u : Hist (Duo Film)} :
    Proper w r d → Form w r Γ bg u → LayerFacts w r bg u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic
