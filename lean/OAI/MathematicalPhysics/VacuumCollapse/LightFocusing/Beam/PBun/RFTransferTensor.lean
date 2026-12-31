module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Tensor transition law
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.PBun

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped Extensions.Matrix
open Set SmoothBranching.Micro SmoothBranching.Ultra Pack
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {Y : Mfd 3} [Pack Y]

open scoped Kronecker

open SmoothBranching.Extensions

variable {I J : Type} [Fintype I] [Fintype J] (F : PBun Y I) (G : PBun Y J)

def tensor : PBun Y (I × J) where
  mat i j x := F.mat i j x ⊗ₖ G.mat i j x
  cd i j := contDiff_matrix.mpr fun a b =>
    ((F.cd i j).matrix_elem a.1 b.1).mul ((G.cd i j).matrix_elem a.2 b.2)
  per i j := by
    intro x k
    dsimp only
    rw [F.per i j, G.per i j]
  self h := by
    classical
    rw [F.self h, G.self h, Matrix.one_kronecker_one]
    congr!
  swap h h' := by
    rw [← F.swap h h', ← G.swap h h']
    rfl
  chain h hj hk := by
    rw [← Matrix.mul_kronecker_mul, F.chain h hj hk, G.chain h hj hk]

lemma tensor_cmat (i j : Disk Y) (x) :
    (F.tensor G).cmat i j x = F.cmat i j x ⊗ₖ G.cmat i j x := by
  ext ⟨a,b⟩ ⟨c,d⟩
  exact Complex.ofReal_mul _ _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.PBun
