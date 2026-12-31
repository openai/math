module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.LinearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.API

/-!
# Basic regularity for linearized Kerr fields

All statements are in compact coordinates; even at null infinity
the connection, curvature and variations of the stationary family
are smooth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix
open Set Filter
open scoped ContDiff Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

open SmoothBranching

open SmoothBranching.CEFE

variable {p z z' : V 4}

private lemma rate_joint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : V 4 × V 4 → E} (h : ContDiffAt ℝ ∞ G (p, z)) :
    ContDiffAt ℝ ∞ (fun x : V 4 × V 4 => fderiv ℝ (fun q => G (q, x.1)) x.2) (z, p) := by
  have h' := h.comp ((z, p), p) (f := fun w => (w.2, w.1.1))
    (contDiffAt_snd.prodMk contDiffAt_fst.fst)
  exact ContDiffAt.fderiv (f := fun x q => G (q, x.1))
    (x₀ := (z,p)) (g := Prod.snd) (m := ∞) h' contDiffAt_snd (by simp)

private lemma rate_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : V 4 × V 4 → E} (h : ContDiffAt ℝ ∞ G (0, z)) :
    ContDiffAt ℝ ∞ (fun z => fderiv ℝ (fun q => G (q, z)) 0) z :=
  (rate_joint h).comp z (f := fun z => (z, 0)) (contDiffAt_id.prodMk contDiffAt_const)

public section
open scoped SmoothBranching.PolyFamily

lemma small_zero : ‖(0 : V 4)‖ < 1 / 100 := by rw [norm_zero]; norm_num

lemma contDiffAt_K (hz : x z ∈ band) : ContDiffAt ℝ ∞ K z :=
  (cd_kconn (det_raw small_zero hz)).comp z (contDiffAt_raw small_zero hz)

lemma K_eq_of_sp_eq (h : sp z = sp z') : K z = K z' := by
  rw [K, K, raw_eq_of_sp_eq _ h]

lemma K_act [CartanAPI] [Solution] (hz : x z ∈ band) (i : Fin 4) (v : TAlg) :
    (K z i v).act (I z) =
      ((raw 0 z).A i).act (v.act (I z)) + v.act (pd i I z) := by
  simpa only [K, raw_I] using CartanAPI.kconn_act (rawVac small_zero hz) i v

lemma contDiffAt_raw_A_joint (hp : ‖p‖ < 1 / 100) (hz : x z ∈ band) :
    ContDiffAt ℝ ∞ (fun x : V 4 × V 4 => (raw x.1 x.2).A) (p, z) := by
  poly_fam [Model.raw]
  exact contDiffAt_raw_joint hp hz

lemma contDiffAt_weyl_joint (hp : ‖p‖ < 1 / 100) (hz : x z ∈ band) :
    ContDiffAt ℝ ∞ (fun x : V 4 × V 4 => weyl (raw x.1 x.2)) (p, z) := by
  poly_fam [Model.raw]
  · exact contDiffAt_raw_joint hp hz
  · exact det_raw hp hz

@[expose] def rateA (z p : V 4) : V 4 →L[ℝ] Frm TAlg :=
  fderiv ℝ (fun p => (raw p z).A) p

lemma rateA_zero (z : V 4) : rateA z 0 = derA z := rfl

lemma contDiffAt_rateA_joint (hp : ‖p‖ < 1 / 100) (hz : x z ∈ band) :
    ContDiffAt ℝ ∞ (Function.uncurry rateA) (z, p) :=
  rate_joint (contDiffAt_raw_A_joint hp hz)

lemma rateA_eq_of_sp_eq (h : sp z = sp z') : rateA z = rateA z' := by
  funext p
  simp only [rateA, raw_eq_of_sp_eq _ h]

lemma contDiffAt_derA (hz : x z ∈ band) :
    ContDiffAt ℝ ∞ derA z :=
  rate_slice (contDiffAt_raw_A_joint small_zero hz)

lemma derA_eq_of_sp_eq (h : sp z = sp z') : derA z = derA z' :=
  congrFun (rateA_eq_of_sp_eq h) 0

lemma contDiffAt_derW (hz : x z ∈ band) :
    ContDiffAt ℝ ∞ derW z :=
  rate_slice (contDiffAt_weyl_joint small_zero hz)

lemma derW_eq_of_sp_eq (h : sp z = sp z') : derW z = derW z' := by
  simp only [derW, raw_eq_of_sp_eq _ h]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model
