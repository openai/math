module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolMono
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirrorOK

/-!
# Reflection of monochromatic symbols

The finite fiber matrices are unitary, so the principal symbol of
a doubly reflected operator uses the natural adjoint on the right.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open RM Matrix Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix
open Ultra

class MonoMirrorAPI : Prop where
  principal [HPeriod] {I J : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Swap I] [Swap J]
    {R : Reflection → COp I I} {S : Reflection → COp J J}
    {d M} (hd : MirrorAction d M R) {e N} (he : MirrorAction e N S) (r : Reflection)
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)} {a : Hy (FSym I J)}
    (ht : Principal b A m T a) (hh : Ev (FrameHomog m a)) :
    Principal b A m (S r ⊚ (T ⊚ R r))
      (fun p ζ => N r p.2 * a (r.map p) (Reflection.rot4 p.2 *ᵥ ζ) * (M r p.2)ᴴ)
  equivariant {I J : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Swap I] [Swap J]
    {R : Reflection → COp I I} {S : Reflection → COp J J}
    {m : ℝ} {T : PerOp I J} {a : ASym I J} (ht : Mono m T a)
    {d M} (hd : MirrorAction d M R) {e N} (he : MirrorAction e N S)
    (hb : ∀ [Period], cbarMat T = T) (hr : ∀ [Period] r, T ⊚ R r = S r ⊚ T) :
    EquivariantSym M N (fun q _ => a q 1)

namespace MirrorAction
export MonoMirrorAPI (principal)
end MirrorAction

namespace Mono
export MonoMirrorAPI (equivariant)
end Mono

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
