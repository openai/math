module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.PufferOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.StampReads

/-!
# Realizing the regular pump by smooth representatives

Once a detuned regular pump solves the vacuum equation with empty drive,
we can take representatives solving up to negligible errors. This includes
smooth extendibility of the error tensor through the reflecting boundary,
and an exact cubic factor in the boundary expansion. See ADS (regular
pump).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

open Ultra ZoomCalc Wave Wave.Lab
open scoped Matrix.Norms.Elementwise

class RealizeTheory : Prop where
  realize [Request] [Design] [Block] [Loom] {σ : Speed} {g : LabTen}
      (speed : High 0 σ)
      (fit : FitG σ 0 g)
      (clean : Clean σ.ν g)
      (vac : ∀ θ x, x ∈ shell 0 1 → res σ.ν g θ x = 0)
      (reg : RegularZ (c 150) (Function.uncurry g) (Set.univ ×ˢ shell 0 1))
      (rad : radial g (1 - mon (c 150)))
      (wall : drive σ g = 0)
      {d0 : Hy ℝ} {ω : Hy (V 3)}
      (hd : Reads σ.d0 d0)
      (ho : Reads σ.Ω ω) :
    RegularZ (c 156) (stamp σ.ν g 0) Stamp.band ∧
    ∃ G : Hy (V 4 → Mat 4 4),
      ModelsOn (stamp σ.ν g 0) G Stamp.band ∧
      TameZ G Stamp.band ∧
      Ev (Puffer.Gloss d0 ω G) ∧ Puffer.Euler G

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
