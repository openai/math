module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.ReductionEval
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.ReductionOverlap
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.Fixed
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionPower

/-!
# Regularity and covariance of auxiliary-frame symbols
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave SmoothBranching.Micro SmoothBranching.Stat.Rf Reduction
variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y)

namespace Auxiliary

variable {Z : Type} {g : Mat 4 4 → V 3 → Z}

lemma eval_per (g : Mat 4 4 → V 3 → Z) (t η) : TPer (fun x => a.eval g t (x,η)) := by
  intro x k
  simp only [eval, a.m_per t x k, a.ξ_per x k]

lemma eval_tail (g : Mat 4 4 → V 3 → Z) {t} (ht : 2 < |t|) (z) :
    a.eval g t z = a.eval g 3 z := by
  rw [eval, a.m_tail ht]
  rfl

section
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hc : ∀ {m : Mat 4 4} {ξ : V 3}, Adapt m → ξ ≠ 0 →
      ContDiffAt ℝ ∞ (Function.uncurry g) (m,ξ))

include hc

lemma homGood_eval {p : ℝ}
    (hs : ∀ {m : Mat 4 4} {ξ : V 3}, Adapt m → ξ ≠ 0 →
      ∀ {s : ℝ}, 0 < s → g m (s • ξ) = s ^ p • g m ξ) :
    HomGood p (a.eval g) := by
  refine RF.homGood_of_fixed (fun _ hz =>
      a.eval_cd _ (hc (a.m_adapt _) (a.ξ_ne _ hz)))
    (fun _ _ _ => a.eval_per g _ _) ?_ 2
    (fun _ _ h k z _ => (a.eval_tail g h z).trans (a.eval_tail g k z).symm)
  intro t x η h s hpos
  simp only [eval, a.ξ_smul, hs (a.m_adapt _) (a.ξ_ne _ h) hpos]
end

end Auxiliary

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E] [Turns E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Axis G] [Turns G]
    {g : Mat 4 4 → V 3 → MatC E G}

lemma Auxiliary.synced_eval [Body E] [Body G]
    (ht : ∀ {m : Mat 4 4} {ξ : V 3}, Adapt m → ξ ≠ 0 →
      ∀ {R : Mat 3 3}, IsTurn R →
      mtx (rotate R) * g m ξ = g (rotate R m) (rotate R ξ) * mtx (rotate R))
    {r} (hr : r ≤ 1) (t) :
    Synced r (a.bundle E) (a.bundle G) (a.eval g t) := by
  intro i j z h hz
  have h := h.mono hr
  rw [cmat_bundle, cmat_bundle, eval,
    ht (a.m_adapt _) (a.ξ_ne _ (jumpP_ne i j hz)) (a.rot_overlap h),
    a.ξ_overlap h, jumpP_fst, a.m_coh t h]
  rfl

namespace Reduction.WellGauged

variable (hg : WellGauged g)
include hg

lemma homGood : HomGood 0 (a.eval g) :=
  a.homGood_eval hg.cd (fun hm hξ _ hs => by rw [hg.scale hm hξ hs, Real.rpow_zero, one_smul])

lemma conj (t x η) (h : η ≠ 0) :
    (a.eval g t (x,-η)).map (starRingEnd ℂ) = a.eval g t (x,η) := by
  simp only [Auxiliary.eval, a.ξ_neg, hg.neg (a.m_adapt _) (a.ξ_ne _ h)]
  ext
  simp

lemma synced [Body E] [Body G] {r} (hr : r ≤ 1) (t) :
    Synced r (a.bundle E) (a.bundle G) (a.eval g t) := a.synced_eval hg.turn hr t

end Reduction.WellGauged

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
