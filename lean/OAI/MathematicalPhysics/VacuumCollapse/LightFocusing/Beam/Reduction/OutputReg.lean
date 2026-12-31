module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Output
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.TurnMaxwell
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Output regularity and covariance
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.PolyFamily SmoothBranching.VRing

open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave

lemma lin_tors (m) : IsLinearMap ℝ (tors m) := by poly_fam
lemma lin_hread (m) : IsLinearMap ℝ (hread m) := by poly_fam
lemma lin_hout (m) : IsLinearMap ℝ (hout m) := by poly_fam

lemma hout_mixed [MaxwellAPI] {m : Mat 4 4} (hm : TimeFrame m) (x) :
    hout m (x,0) = (x,0) := by
  rw [hout, hread, EA_hWedge hm]
  congr 1
  vring

section
variable {n : ℕ∞ω} {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {x : B} {m : B → Mat 4 4}

lemma cd_tors {f : B → In₀} (cm : ContDiffAt ℝ n m x) (cf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y => tors (m y) (f y)) x := by
  poly_fam <;> assumption

lemma cd_hread [FeedbackAPI] (hm : TimeFrame (m x)) (cm : ContDiffAt ℝ n m x)
    {h : B → Tri HP} (ch : ContDiffAt ℝ n h x) :
    ContDiffAt ℝ n (fun y => hread (m y) (h y)) x :=
  ((FeedbackAPI.cd_EA _ _ hm).comp₂ cm ch).prodMk (contDiffAt_pi.mp ch _)

lemma cd_hout [FeedbackAPI] (hm : TimeFrame (m x)) (cm : ContDiffAt ℝ n m x)
    {r : B → Two LorAlg} (cr : ContDiffAt ℝ n r x) :
    ContDiffAt ℝ n (fun y => hout (m y) (r y)) x :=
  cd_hread hm cm (by poly_fam <;> assumption)

end

namespace IsTurn
variable {R : Mat 3 3} (h : IsTurn R)
include h

lemma rotate_tors (m x) :
    rotate R (tors m x) = tors (rotate R m) (rotate R x) := by
  rw [tors, map_add, h.rotate_w11 (by poly_fam) h.rotate_act, rotate_colegs]
  rfl

lemma rotate_sqSpin (a b) :
    rotate R (sqSpin a b) = sqSpin (rotate R a) (rotate R b) := by
  rw [sqSpin, map_smul, h.rotate_w11 (by poly_fam) h.rotate_br]
  rfl

lemma rotate_hread (m y) :
    rotate R (hread m y) = hread (rotate R m) (rotate R y) := by
  rw [hread, rotate_prod, h.rotate_EA, ← rotate_four_zero]
  rfl

lemma rotate_hout (m r) :
    rotate R (hout m r) = hout (rotate R m) (rotate R r) := by
  rw [hout, h.rotate_hread, h.rotate_hWedge, rotate_colegs]
  rfl

end IsTurn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
