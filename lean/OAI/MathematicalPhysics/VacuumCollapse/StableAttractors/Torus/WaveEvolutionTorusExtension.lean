module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusField
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRHGeom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding -- internal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

-- internal

/-!
# From Euclidean-domain fields to torus fields

For integer Sobolev fields above the continuity threshold. Extend off the
domain in Euclidean space, then cut off and periodize. A single extension works
at every such regularity.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open Set

variable {d : ℕ}

/-- Universal periodic extension of fields on domains in the ball of radius `0 < R < π`. -/
def hExtendR {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (R : ℝ) (s : Set (X d)) (L : ℝ) (f : X d → E) : X d → E := /-impl-/
  if hr : R ∈ Ioo 0 Real.pi then
    let χ : ContDiffBump (0 : X d) := ⟨R, Real.pi, hr.1, hr.2⟩
    roll (⇑χ • hExt s L f)
  else 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Universal periodic extension of fields on domains in the unit ball. -/
def hExtend (s : Set (X d)) (L : ℝ) (f : X d → E) : X d → E :=
  hExtendR 1 s L f

variable (E)

theorem hExtendR_bound (L : ℝ) {n : ℕ} (hn : d < 2*n) {R : ℝ} (hR : R ∈ Ioo 0 Real.pi) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Set (X d)), HGeom s L → s ⊆ Metric.closedBall 0 R →
      ∀ f : X d → E, HOn n f s →
        EqOn (hExtendR R s L f) f s ∧ Bd n (hExtendR R s L f) (C * hNorm n f s) := /-impl-/ by
  let χ : ContDiffBump (0 : X d) := ⟨R, Real.pi, hR.1, hR.2⟩
  obtain ⟨_, hC, h⟩ := roll_cutoff_bound E (χ.contDiff (n := n)) χ.hasCompactSupport
    (s := univ) (by simp)
  refine ⟨_, mul_nonneg hC (hExtCost_nonneg E d n L), fun s hs sub f hf => ?_⟩
  rw [hExtendR, dite_eq_left hR, mul_assoc]
  have b := h (hf.mem.extend_high hs hn)
  refine ⟨fun x hx => ?_, b.1, b.2.trans (mul_le_mul_of_nonneg_left (hf.mem.norm_extend hs) hC)⟩
  exact (roll_cutoff_eq χ.support_eq.subset _ (χ.one_of_mem_closedBall (sub hx))).trans
    (hf.eq_extend hs hn hx)

theorem hExtend_bound (L : ℝ) {n : ℕ} (hn : d < 2*n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Set (X d)), HGeom s L → s ⊆ Metric.closedBall 0 1 →
      ∀ f : X d → E, HOn n f s →
        EqOn (hExtend s L f) f s ∧ Bd n (hExtend s L f) (C * hNorm n f s) := /-impl-/
  hExtendR_bound E L hn (R := 1) ⟨one_pos, one_lt_two.trans_le Real.two_le_pi⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
