module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Dia.CommonEmptyGeoDiamondAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryMaps

/-!
# Conformally flat atlas on the cylinder

For wall records (ADn1). Use empty AdS Poincaré diamonds after a time shift.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record

set_option autoImplicit false

noncomputable section

section

open Set
open scoped ContDiff Matrix

variable {q : cyl}

def pack : V 3 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => packQ v 0
      map_add' := fun _ _ => by rw [← packQ_add, add_zero]
      map_smul' := fun _ _ => by rw [RingHom.id_apply, ← packQ_smul, mul_zero] }

lemma pull_pack (x : V 3) :
    pull ESU.eta (jac (flat 3) (flat 4) pack x) = eta 3 := by
  have : ESU.eta = eta 4 := by
    unfold ESU.eta eta
    congr 1
    funext i
    fin_cases i <;> rfl
  refine bil_ext fun v w => ?_
  rw [bil_pull, jac_flat_mulVec, jac_flat_mulVec, pack.fderiv, this, bil_eta, bil_eta]
  rw [dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  change -(v 0 * w 0) + (v 1 * w 1 + v 2 * w 2 + 0 * 0) = _
  rw [zero_mul, add_zero]
  rfl

open Dia
variable [Dia.API]

lemma flat_wall (hq : wallScale q ≠ 0) :
    cylMetric q = wallScale q ^ 2 • pull (eta 3) (jac cyl (flat 3) wallMap q) := by
  have ha : CdAt cyl (flat 3) 1 wallMap q :=
    ((cmAt_wallMap hq).cdAt (flat 3)).of_le (by decide)
  have hb : CdAt (flat 3) (flat 4) 1 pack (wallMap q) :=
    cdAt_flat_iff.mpr pack.contDiff.contDiffAt
  have hd : CdAt (flat 4) (flat 4) 1 dcoord (cylMap q) :=
    cdAt_flat_iff.mpr ((contDiffAt_dcoord hq).of_le (by decide))
  have e : pack ∘ wallMap = dcoord ∘ cylMap := (funext dcoord_cylMap).symm
  have ort : pull ESU.eta (dlor (cylMap q)) = bg (cylMap q) := dlor_orth hq
  rw [← pull_pack (wallMap q), ← pull_mul, ← jac_comp q hb ha, e, jac_comp q hd cd_cylMap.cdAt,
    pull_mul, ← jacmat_eq_jac, jac_dcoord hq, pull_smul, ort, smul_pull, ← wallScale, inv_pow,
    smul_inv_smul₀ (pow_ne_zero 2 hq)]
  rfl

omit [Dia.API] in
lemma shift_nonzero (q : cyl) : ∃ t : ℝ, wallScale (cylShift t q) ≠ 0 := by
  by_contra! h
  have a := h (-q.1)
  have b := h (-q.1 + Real.pi)
  simp [wallScale, dscale, cylMap, cylShift, ← add_assoc] at a b
  rw [show tx Real.pi q.2.1 3 = tx 0 q.2.1 3 from rfl] at b
  linarith

public theorem atlas_api : AtlasAPI where
  atlas q := by
    obtain ⟨t, ht⟩ := shift_nonzero q
    let s := wallScale ∘ cylShift t
    let f := wallMap ∘ cylShift t
    have cs := (cm_wallScale.cd line).comp (cd_cylShift (k := ∞) t)
    have hn := (cs q).continuousAt.eventually_ne ht
    have eq (p) (hp : s p ≠ 0) :
        cylMetric p = s p ^ 2 • pull (eta 3) (jac cyl (flat 3) f p) := by
      have e := (isWarp_cylShift t).conformal p
      rw [one_pow, one_smul, Mfd.pullback, flat_wall hp, smul_pull, ← pull_mul,
        ← jac_comp p (((cmAt_wallMap hp).cdAt (flat 3)).of_le (by decide)) (cd_cylShift t p)] at e
      exact e.symm
    have hd : (jac cyl (flat 3) f q).det ≠ 0 := by
      intro he
      apply (sliced_cylMetric q).det_ne
      rw [eq q ht, Matrix.det_smul, det_pull, he]
      simp
    obtain ⟨e, he, hq, hs, hc⟩ := exists_chart_of_det (k := ∞) (by decide)
      (hn.mono fun _ hp => ((cmAt_wallMap hp).cdAt (flat 3)).comp _ (cd_cylShift t _)) hd hn
    have j (x) (hx : x ∈ e.target) :
        jac cyl (flat 3) f (e.symm x) * jac (flat 3) cyl e.symm x = 1 := by
      have a := (hc.of_le (by decide)).jac_right_inv (e.map_target hx)
      rw [e.right_inv hx, he] at a
      exact a
    have pos (x) (hx : x ∈ e.target) : 0 < s (e.symm x) ^ 2 :=
      sq_pos_of_ne_zero (hs (e.map_target hx))
    refine ⟨⟨e.target, e.symm, fun x => Real.sqrt (s (e.symm x) ^ 2)⟩,
      ⟨e.open_target, hc.symm_cdOn, ?_, fun x hx => Real.sqrt_pos.2 (pos x hx), ?_, ?_⟩,
      e q, e.map_source hq, e.left_inv hq⟩
    · intro x hx
      exact ((((cdAt_iff_contDiffAt (flat _) line).mp
        ((cs _).comp _ (hc.symm_cdAt hx))).pow 2).sqrt (pos x hx).ne').contDiffWithinAt
    · intro x hx hz
      change (jac (flat _) cyl e.symm x).det = 0 at hz
      have h := congrArg Matrix.det (j x hx)
      rw [Matrix.det_mul, Matrix.det_one, hz, mul_zero] at h
      exact zero_ne_one h
    · intro x hx
      change pull (cylMetric (e.symm x)) (jac (flat 3) cyl e.symm x) =
        Real.sqrt (s (e.symm x)^2) ^ 2 • eta 3
      rw [Real.sq_sqrt (pos x hx).le, eq _ (hs (e.map_target hx)), smul_pull, ← pull_mul,
        j x hx, pull_one]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Record.atlas_api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record
