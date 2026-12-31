module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Plateau.Plateau
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.PrismAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPrismField

/-!
# Evaluating a history

A shift of order n costs the n-th power of the laser parameter, with a
gain up to the next even order on slow fields and on the even part of an
oscillatory field. The evaluation bounds have Plateau status, so can be
retained at diagonalization.

We use `hop` (exterior is open) for one detail only: obtaining the gain
on jets from the vanishing of the even part.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Ultra Stab.Laser Stab.Laser.GlobalK

local notation "G" => Bool → ℝ

class EvalAPI : Prop where
  eval {w : Theater} {r : Ask} {n : ℕ} {u : Hist (Duo Film)}
      (hu : Shift w r n u) (hop : Ev (IsOpen w.site.exterior)) :
    ShiftFilm w r n (u w.scale.a)
  level {w : Theater} {r : Ask} {Γ : Hy WaveFn}
      {bg : Hist Film} {u : Hist (Duo Film)}
      (hu : Form w r Γ bg u) (hop : Ev (IsOpen w.site.exterior)) :
    Level w r Γ (u w.scale.a)
  eval_subst {w : Theater} {r : Ask} {n : ℕ} {u : Hist (Duo Film)}
      (hu : Shift w r n u) {a' : Hy ℝ} (ha : w.scale.a - a' ≺[w.scale.poly] 1)
      (k : ℕ) (hop : Ev (IsOpen w.site.exterior)) :
    ShiftFilm w r k (u w.scale.a - u a')
  weave {w : Theater} {g : Grid G} {x : Hy (G → ℝ → Film)}
      (hr : Ev (g.Reps x)) (hx : ∀ i, Shift w .run 1 (twice (x (g.node i))))
      {d e : Hy G} (hd : ‖d‖ ≲ 1) (he : ‖e‖ ≲ 1)
      (de : ‖d - e‖ ≺[w.scale.poly] 1) (k : ℕ) (hop : Ev (IsOpen w.site.exterior)) :
    ShiftFilm w .run k (fun _ => x d w.scale.a - x e w.scale.a)
  plateau_shiftFilm (w : Theater) (r : Ask) (n : ℕ) :
    Plateau (ShiftFilm w r n)
  plateau_level (w : Theater) (r : Ask) :
    Plateau (fun p : Hy (WaveFn × Duo Film) => Level w r p.1 p.2)

namespace Shift
export EvalAPI (eval eval_subst)
end Shift
namespace Form
export EvalAPI (level)
end Form
export EvalAPI (weave plateau_shiftFilm plateau_level)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic
