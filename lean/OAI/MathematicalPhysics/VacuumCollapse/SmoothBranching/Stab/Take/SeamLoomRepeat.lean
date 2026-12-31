module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamUpper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Repeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Take.TakeAPI

/-!
# Seam repetition

A compatible period repeat (or silent retune) on a ready take
gives the `Reprise` needed in the seam continuation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Take

set_option autoImplicit false

@[expose] public section

class LoomRepeat [Tracks] [Cusp.Engine] : Prop where
  rep {θ : Turf} {τ : Take θ} {m : ℕ} :
    0 < m → τ.Basic → τ.Ready → (τ.rep m).Basic → (τ.rep m).Ready →
      τ.Reprise (τ.rep m) m
  retune {θ : Turf} {τ : Take θ} {d : He.Damp} :
    τ.k = 0 → τ.Basic → τ.Ready → (τ.retune d).Basic → (τ.retune d).Ready →
      τ.Reprise (τ.retune d) 1

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Take
