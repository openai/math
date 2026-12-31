module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Linearization tools on direction space

Use the full phase space as ambient coordinates, without restricting
the derivatives to the sphere of momenta: `dir` retracts to the unit
momenta, and the derivative is the tangent projection there. `ddflow`
here refers to the derivative of `dflow` (direction flow), **not** a
second derivative. Its composition law includes the same projection.
`Cyl.dflowVar` denotes the joint variation w.r.t. (start time, end time,
initial point) used in horizon persistence.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Extensions

open _root_.Filter Topology

variable {n : ℕ} {z : Phase n}

lemma ne_of_freq_eq (hz : freq z = 1) : z.2 ≠ 0 := /-impl-/
  freq_pos.mp (hz.symm ▸ zero_lt_one)

lemma dir_dir (z : Phase n) : dir (dir z) = dir z := /-impl-/
  Prod.ext rfl (ang_ang z.2)

lemma diff_dir (hz : z.2 ≠ 0) : DifferentiableAt ℝ dir z := /-impl-/
  ((dir_reg hz).lower le_top).diff1

lemma fderiv_dir_ang (hz : z.2 ≠ 0) (v : Phase n) :
    fderiv ℝ dir z v = (v.1, fderiv ℝ ang z.2 v.2) := /-impl-/ by
  have hs := (differentiableAt_ang hz).hasFDerivAt.comp z hasFDerivAt_snd
  exact (hasFDerivAt_fst.prodMk hs).fderiv_apply v

lemma fderiv_dir_fst (hz : z.2 ≠ 0) (v : Phase n) :
    (fderiv ℝ dir z v).1 = v.1 := /-impl-/ by
  rw [fderiv_dir_ang hz]

lemma fderiv_dir_tangent (hz : z.2 ≠ 0) (v : Phase n) :
    (dir z).2 ⬝ᵥ (fderiv ℝ dir z v).2 = 0 := /-impl-/ by
  rw [fderiv_dir_ang hz]
  exact shell_fderiv_tan (differentiableAt_ang hz)
    ((eventually_ne_nhds hz).mono fun _ hy => ang_mem hy) v.2

lemma fderiv_dir_of_tangent (hz : freq z = 1) {v : Phase n} (hv : z.2 ⬝ᵥ v.2 = 0) :
    fderiv ℝ dir z v = v := /-impl-/ by
  have h : z.2 ∈ shell n := hz
  rw [fderiv_dir_ang (ne_of_freq_eq hz), fderiv_ang_of_mem h, tanPart_of_dot hv]

lemma fderiv_dir_dir (hz : z.2 ≠ 0) (v : Phase n) :
    fderiv ℝ dir (dir z) (fderiv ℝ dir z v) = fderiv ℝ dir z v := /-impl-/
  fderiv_dir_of_tangent (freq_dir hz) (fderiv_dir_tangent hz v)

namespace Flows

variable {G : X (n+1) → Mat (n+1)} {t u r : ℝ} (h : Flows G 0 t u z)
include h

lemma ne_start : z.2 ≠ 0 := /-impl-/
  Ray.freq_pos.mp h.freq_start

lemma ne_flow : (flow G 0 t u z).2 ≠ 0 := /-impl-/
  Ray.freq_pos.mp h.freq_pos

lemma ne_dflow : (dflow G t u z).2 ≠ 0 := /-impl-/
  ne_of_freq_eq h.freq_dflow

lemma eventually_fixed : ∀ᶠ q in 𝓝 z, Flows G 0 t u q := /-impl-/ by
  have hc : ContinuousAt (fun q => (t, u, q)) z := by fun_prop
  exact hc.eventually h.eventually

lemma diff_dflow : DifferentiableAt ℝ (dflow G t u) z := /-impl-/
  h.dreg.right.right.diff1

lemma ddflow (v : Phase n) :
    fderiv ℝ (dflow G t u) z v =
      fderiv ℝ dir (flow G 0 t u z) (fderiv ℝ (flow G 0 t u) z v) := /-impl-/
  fderiv_chain (diff_dir h.ne_flow) h.differentiableAt v

lemma ddflow_tangent (v : Phase n) :
    (dflow G t u z).2 ⬝ᵥ (fderiv ℝ (dflow G t u) z v).2 = 0 := /-impl-/ by
  rw [h.ddflow]
  exact fderiv_dir_tangent h.ne_flow _

lemma ddflow_dir (v : Phase n) :
    fderiv ℝ (dflow G t u) (dir z) (fderiv ℝ dir z v) =
      fderiv ℝ (dflow G t u) z v := /-impl-/ by
  have he : (fun q => dflow G t u (dir q)) =ᶠ[𝓝 z] dflow G t u :=
    h.eventually_fixed.mono fun _ h => h.dflow_dir
  rw [← fderiv_chain h.to_dir.diff_dflow (diff_dir h.ne_start), he.fderiv_eq]

lemma ddflow_trans (hr : Flows G 0 u r (dflow G t u z)) (v : Phase n) :
    fderiv ℝ (dflow G u r) (dflow G t u z) (fderiv ℝ (dflow G t u) z v) =
      fderiv ℝ (dflow G t r) z v := /-impl-/ by
  have he : (fun q => dflow G u r (dflow G t u q)) =ᶠ[𝓝 z] dflow G t r := by
    filter_upwards [h.eventually_fixed,
      h.diff_dflow.continuousAt.eventually hr.eventually_fixed]
      with q h hr using h.dflow_trans hr
  rw [← fderiv_chain hr.diff_dflow h.diff_dflow, he.fderiv_eq]

lemma ddflow_symm (v : Phase n) :
    fderiv ℝ (dflow G u t) (dflow G t u z) (fderiv ℝ (dflow G t u) z v) =
      fderiv ℝ dir z v := /-impl-/ by
  rw [h.ddflow_trans h.dsymm, show dflow G t t = dir from funext fun _ => dflow_self]

end Flows

namespace Flows

open Cyl

variable {g : GField} {z : Phase 3} {t u : ℝ} (h : Flows g 0 t u z)
include h

lemma dflowVar_fixed (v : Phase 3) :
    dflowVar g t u z 0 0 v = fderiv ℝ (dflow g t u) z v := /-impl-/
  ((fderiv_right h.dreg.right.diff1 v).trans
    (fderiv_right h.dreg.diff1 (0, v))).symm

lemma dflowVar_tangent (δt δu : ℝ) (v : Phase 3) :
    (dflow g t u z).2 ⬝ᵥ (dflowVar g t u z δt δu v).2 = 0 := /-impl-/ by
  have hm := shell_fderiv_tan h.dreg.diff1.snd
    (h.eventually.mono fun _ h => h.freq_dflow) (δt, δu, v)
  rw [fderiv.snd h.dreg.diff1] at hm
  exact hm

lemma dflowVar_dir (δt δu : ℝ) (v : Phase 3) :
    dflowVar g t u (dir z) δt δu (fderiv ℝ dir z v) =
      dflowVar g t u z δt δu v := /-impl-/ by
  let F (q : ℝ × ℝ × Phase 3) := dflow g q.1 q.2.1 q.2.2
  have he : (fun q => F (q.1, q.2.1, dir q.2.2)) =ᶠ[𝓝 (t, u, z)] F :=
    h.eventually.mono fun _ h => h.dflow_dir
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := (t, u, z))
  have hd := (diff_dir h.ne_start).hasFDerivAt.comp (t, u, z) hs.snd
  have hn := hasFDerivAt_fst.prodMk (hs.fst.prodMk hd)
  have hc := h.to_dir.dreg.diff1.hasFDerivAt.comp (t, u, z) hn
  exact ((hc.congr_of_eventuallyEq he.symm).fderiv_apply (δt, δu, v)).symm

end Flows

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray
