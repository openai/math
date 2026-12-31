module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APITackle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APICassette

/-!
# Loading the exterior data

Two versions of lifting for the edits (ADS cap/tube):

* `warm`: an asymptotically flat precursor, modified on a still
  smaller scale (boost).
* `load`: physical exterior and a K-comparison. The former needn't
  itself make sense all the way to scri; we blend to a model compact
  end, at reciprocal distances smaller than every power. A negligible
  error suffices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed

set_option autoImplicit false

public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix Ultra CEFE
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

class LadingAPI [Request] [Design] [Scene] : Prop where
  warm {D : Deck} {b : Pattern} {boost : Hy Chamber.Field} :
    D.Good → Pattern.Basic D b → Wake b.U b.rect →
    Windup b.U b.rect h peelPower boost →
    Warm D b boost
  load {D : Deck} {b : Pattern} {ρ : ℝ}
      {k : Hy Chamber.KCore} {actual station : Hy Chamber.Field} {W : Hy (V 4 → T4 4)} :
    D.Good → Pattern.Basic D b → Wake b.U b.rect →
    0 < ρ → D.ε ≤ ρ / 1000 →
    Chamber.Exact D.δ actual →
    Chamber.KGood D.δ ρ k →
    Chamber.StationGood ρ k station W →
    Chamber.Long ρ station actual →
    Chamber.Limited D.δ k actual →
    Mild D k actual →
    ∃ K A : Hy (V 4 → Raw), Laden D b k actual station K A

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed
