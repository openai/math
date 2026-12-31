module

public import OAI.MathematicalPhysics.VacuumCollapse.VIJointInsertDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch.CommonPatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESobolevBridge

/-!
Annular gluing interface for §21. If local data converge to a global
base on a disk, insert a slightly smaller disk, paying for the insertion
in a (possibly very large) annulus where the base has a witness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Insert

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching
open scoped Extensions.Matrix

open Filter Set SmoothBranching.PDE
open scoped ContDiff Topology SmoothBranching.FastInstances
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

class GlueAPI : Prop where
  zip {w : Data} {c : V 3} {a b R : ℝ}
    (ha : 0 < a) (hab : a < b) (haR : a < R)
    (hw : w.SmoothVac) (wit : Witness w (shell c a b))
    {I : Type} {l : Filter I} {v : I → Data}
    (hv : ∀ᶠ i in l, SmoothVacOn {x | rad (x - c) < R} (v i))
    (ht : TendsCOn ∞ l v w {x | rad (x - c) < R}) :
    ∃ z : I → Data, TendsCOn ∞ l z w univ ∧
      ∀ᶠ i in l, (z i).SmoothVac ∧
        EqOn (z i) (v i) {x | rad (x - c) < a} ∧
        EqOn (z i) w {x | b < rad (x - c)}

theorem eventually_donor {B : Ball} (n : ℕ) {ε : ℝ} (he : 0 < ε)
    {I : Type} {l : Filter I} {v : I → Data}
    (hv : ∀ᶠ i in l, SmoothVacOn B.outer (v i))
    (ht : TendsCOn ∞ l v Data.euclidean (shell B.c B.r (4 * B.r))) :
    ∀ᶠ i in l, Donor B n ε (v i) := by
  have hs := ht.shrinks_cBall_sub (k := n) (WithTop.coe_le_coe.mpr le_top) (compact_shell ..)
  filter_upwards [hv, hs _ he] with i hi hb
  exact ⟨hi, hb.restrict fun x hx => ⟨hx.1.le, hx.2.le⟩⟩

theorem Witness.congr {w v : Data} {D : Set (V 3)}
    (h : Witness w D) (he : EqOn w v D) : Witness v D := by
  obtain ⟨_, o, n, s, h⟩ := h
  exact ⟨_, o, n, s, fun y hy => h y (hy.congr o (he.mono s).symm)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Insert
