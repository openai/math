module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CovDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Frames -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone

-- internal

/-!
# Scaled comoving metric estimates

Exact change-of-variables properties; then symbol estimates under
the shell hypotheses. Include an actual inverse estimate, not
only invertibility of the leading form (in subpower gauge,
small positive powers may not signal infinitesimal errors at all).
See `Frames` for implementation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false
open scoped Accelerate

public section

noncomputable section

open Cyl

-- begin internal

open Frames

-- end internal

section

variable (b : Rates) (τc : ℝ) (g : GField) (x : X 4)

/-- Inverse comoving metric scaled in the dual frame. -/
@[expose] def scaledInv : Mat 4 :=
  let d := depth b τc (x 0)
  fun i j => d * (pullMetric (com focus b τc) g x).inv i j /
    (sVec b d i * sVec b d j)

theorem scaledInv_eq :
    scaledInv b τc g x = (scaledCov b τc g x).inv := /-impl-/ by
  rw [scaledCov_eq, inv_cov (depth_pos ..)]
  funext i j
  rw [con_com]
  simp only [scaledInv, pullMetric, Mat.inv_pull, jac_inv_com]

theorem scaledCov_det :
    (scaledCov b τc g x).det = (g (com focus b τc x)).det := /-impl-/ by
  rw [scaledCov_eq]
  exact det_cov (depth_pos ..) _ _

theorem scaledCov_wing :
    wing (scaledCov b τc g x) = wing (g (com focus b τc x)) := /-impl-/ by
  rw [scaledCov_eq]
  exact wing_cov (depth_pos ..) _ _

theorem scaledCov_zz :
    scaledCov b τc g x 1 1 = depth b τc (x 0) * g (com focus b τc x) 1 1 := /-impl-/ by
  rw [scaledCov_eq]
  exact cov_zz (depth_pos ..) _ _

theorem scaledCov_zy (i : Fin 2) :
    scaledCov b τc g x 1 i.succ.succ =
      depth b τc (x 0) ^ (0.5 : ℝ) * g (com focus b τc x) 1 i.succ.succ := /-impl-/ by
  rw [scaledCov_eq]
  exact cov_zy (depth_pos ..) _ _ i

end

namespace Shell

variable {n : ℕ} {T : Shell n} (hT : T.Ok)
variable {g g₀ h h₀ : ℋ (X n → GField)} {s : ℋ ℝ}

/-- Model signs, ordinary strictness. -/
theorem Main.cov_good (hg : T.Main g₀) :
    let m : ℋ (Mat 4) := leadingCov (g₀ T.p) (T.x 0)
    Ev (m.Symm ∧ m 0 1 < 0 ∧ (wing m).PosDef) ∧
      ordinary.Dom m 1 ∧ ordinary.Dom (1 : ℋ ℝ) (m 0 1) ∧
      ordinary.Dom (wing m).inv 1 := /-impl-/ by
  dsimp only [leadingCov]
  have tz (m : Mat 4) : covModel m 0 1 = m 0 1 := rfl
  simp only [wing_model, tz]
  obtain ⟨a, cv, ht⟩ := hg.limit
  have ent : Cv (g₀ T.p T.root 0 1) (a 0 1) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp cv 0) 1
  have wc : Cv (wing (g₀ T.p T.root)) (wing a) :=
    tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr fun _ =>
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp cv _) _
  refine ⟨?_, (cv.post (model_reg a).continuousAt).dom, ?_,
    (wc.post (Mat.continuousAt_inv (wing_posDef ht.temporal).det)).dom⟩
  · evt [hg.axial] with h
    exact ⟨model_symm h.temporal.isMetric.symm, tz_neg h.temporal h.zero, wing_posDef h.temporal⟩
  · exact ent.lower_dom (tz_neg ht.temporal ht.zero).ne

theorem Main.cov (hg : T.Main g₀) :
    T.TimeSym (fun p => leadingCov (g₀ p)) 1 := /-impl-/
  hg.base.time.model.single false

theorem Pair.cov {l : ℕ} (hp : T.Pair l g g₀ h h₀ s) :
    T.TimeSym (fun p => leadingCov (g₀ p) - leadingCov (h₀ p)) s := /-impl-/ by
  simpa only [mul_one] using! hp.toMatch.base.time.model.diff

include hT

/-- Approximation by leading metric, gaining in the shell class. -/
theorem Input.cov_error (hg : T.Input 0 g g₀) :
    T.FieldSym (T.scmErr g g₀) T.gain := /-impl-/ by
  simpa only [cov_eq hT] using! (hg.toMatch.cov_error hT).single false

theorem Pair.cov_error (hg : T.Pair 0 g g₀ h h₀ s) :
    T.FieldSym (T.scmErr g g₀ - T.scmErr h h₀) (s * T.gain) := /-impl-/ by
  simpa only [cov_eq hT] using! (hg.toMatch.cov_error hT).diff

theorem Pass.scm (hg : T.Pass 0 g) : T.FieldSym (T.scm g) 1 := /-impl-/ by
  simpa only [cov_eq hT] using! (hg.check.cov hT).single false

theorem Compare.scm (hg : T.Compare 0 g h s) :
    T.FieldSym (T.scm g - T.scm h) s := /-impl-/ by
  simpa only [cov_eq hT, mul_one] using! (hg.check.cov hT).diff

/-- Gain in each block omitted by the leading model
(even when there is no regular model on file). -/
theorem Pass.scm_slot (hg : T.Pass 0 g) {i j : Fin 4}
    (hz : ∀ m, covModel m i j = 0) :
    T.FieldSym (fun p x => T.scm g p x i j) T.gain := /-impl-/ by
  simpa only [cov_eq hT] using! (hg.check.cov_slot hT hz).single false

theorem Compare.scm_slot (hg : T.Compare 0 g h s) {i j : Fin 4}
    (hz : ∀ m, covModel m i j = 0) :
    T.FieldSym (fun p x => (T.scm g p x - T.scm h p x) i j) (s * T.gain) := /-impl-/ by
  simpa only [cov_eq hT] using! (hg.check.cov_slot hT hz).diff

/-- Stronger t-angle bound. -/
theorem Pass.scm_ty (hg : T.Pass 0 g) (i : Fin 2) :
    T.FieldSym (fun p x => T.scm g p x 0 i.succ.succ) (T.d ^ (0.5 : ℝ)) := /-impl-/ by
  simpa only [cov_eq hT] using! (hg.check.cov_ty hT i).single false

theorem Compare.scm_ty (hg : T.Compare 0 g h s) (i : Fin 2) :
    T.FieldSym (fun p x => (T.scm g p x - T.scm h p x) 0 i.succ.succ)
      (s * T.d ^ (0.5 : ℝ)) := /-impl-/ by
  simpa only [cov_eq hT] using! (hg.check.cov_ty hT i).diff

theorem Pass.inv (hg : T.Pass 0 g) :
    T.FieldSym (fun p => scaledInv T.b T.τc (g p)) 1 := /-impl-/ by
  have e [Cur] (g : GField) : scaledInv T.b T.τc g = fun x => (scaledCov T.b T.τc g x).inv :=
    funext (scaledInv_eq _ _ _)
  simp only [e]
  simpa only [cov_eq hT] using! (hg.check.inv hT).single false

theorem Input.inv_error (hg : T.Input 0 g g₀) :
    T.FieldSym (fun p x => scaledInv T.b T.τc (g p) x -
      (leadingCov (g₀ p) (x 0)).inv) T.gain := /-impl-/ by
  simp only [scaledInv_eq]
  simpa only [cov_eq hT] using! hg.toMatch.inv_error hT false

theorem Pass.inv_tt (hg : T.Pass 0 g) :
    T.FieldSym (fun p x => scaledInv T.b T.τc (g p) x 0 0) T.d := /-impl-/ by
  simp only [scaledInv_eq]
  simpa only [cov_eq hT] using! (hg.check.inv_tt hT).single false

theorem Pass.inv_ty (hg : T.Pass 0 g) (i : Fin 2) :
    T.FieldSym (fun p x => scaledInv T.b T.τc (g p) x 0 i.succ.succ)
      (T.d ^ (0.5 : ℝ)) := /-impl-/ by
  simp only [scaledInv_eq]
  simpa only [cov_eq hT] using! (hg.check.inv_ty hT i).single false

end Shell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
