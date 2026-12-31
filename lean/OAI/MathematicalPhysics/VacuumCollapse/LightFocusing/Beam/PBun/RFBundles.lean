module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferDefs

/-!
# Isometric embedding into a trivial bundle

Use when presenting lower variables. There is such an embedding
which respects overlaps (in the buffer region).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.PBun

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped Extensions.Matrix
open SmoothBranching.Micro Pack
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

abbrev Rows (Y : Mfd 3) [Pack Y] (I : Type) := Option (Disk Y) × I

variable {Y : Mfd 3} [Pack Y] {I : Type} [Fintype I]

structure Embed (F : PBun Y I) (A : V 3 → Matrix (Rows Y I) I ℝ) : Prop where
  cd : ContDiff ℝ ∞ A
  per : TPer A
  iso [DecidableEq I] (x) : (A x)ᵀ * A x = 1
  cross {i j x} : Overlap i j 0.7 x →
    A (move i j x) = A x * F.mat i j x

def embed (F : PBun Y I) : V 3 → Matrix (Rows Y I) I ℝ :=
  Classical.epsilon F.Embed

class EmbedAPI : Prop where
  embed_spec {Y : Mfd 3} [Pack Y] {I : Type} [Fintype I] (F : PBun Y I) : F.Embed F.embed

export EmbedAPI (embed_spec)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.PBun
