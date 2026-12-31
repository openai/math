module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryRecentre

/-!
# Marking the remote initial slice

ADj2–ADl. In evolving from the center we reach a terminal slice,
which becomes the initial slice after reversal. Here is the marker
on a piece and the persistence contract for pasting. On pasting,
if there is a terminal slice in the new piece, one obtains a terminal
slice disjoint from the original entry.

`Terminal` uses the **final** marking and orientation. The data
at this marker will have the exact charges and the needed behavior
in a comparison tube.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

def Terminal {M : Mfd 4} (W : Wall M) (K : Set M) (d : IData) : Prop :=
  ∃ σ, W.Span σ ∧ MapsTo σ disk K ∧ (∀ θ : sph 2, W.mark (σ θ.1) = (0, θ)) ∧ W.data σ = d

class TerminalAPI : Prop where
  copy {M N : Mfd 4} {W : Wall M} {K : Set M} {d : IData} {X : Wall N} {L : Set N} {f} :
    Terminal W K d → W.Copy X ∞ K f → MapsTo f K L → Terminal X L d
  paste {P Q R : Piece} {D f g a b β z d} :
    P.Paste Q R ∞ D f g a b →
    IsWarp β z →
    Terminal (Q.W.reverse.remark β) Q.K d →
    Terminal (R.W.reverse.remark β) (R.K \ R.E) d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct
