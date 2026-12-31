module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamUpper
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Repeat
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.TakeAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take

/-!
# Seam repetition

A compatible period repeat (or silent retune) on a ready take
gives the `Reprise` needed in the seam continuation.
-/

set_option autoImplicit false

@[expose] public section

open SmoothBranching SmoothBranching.Stab

class LoomRepeat [Tracks] [Cusp.Engine] : Prop where
  rep {θ : Turf} {τ : Take θ} {m : ℕ} :
    0 < m → τ.Basic → τ.Ready → (τ.rep m).Basic → (τ.rep m).Ready →
      τ.Reprise (τ.rep m) m
  retune {θ : Turf} {τ : Take θ} {d : He.Damp} :
    τ.k = 0 → τ.Basic → τ.Ready → (τ.retune d).Basic → (τ.retune d).Ready →
      τ.Reprise (τ.retune d) 1

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take
