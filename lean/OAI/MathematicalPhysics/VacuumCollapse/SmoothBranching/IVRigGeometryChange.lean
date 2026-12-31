module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksChartBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Passing rays between paired chambers and Cartesian spacetime

Conformal changes, reversing time if appropriate, for ray transfer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Rig.Geo
open SmoothBranching.Extensions

open _root_.Set _root_.Filter Real
open Cyl hiding face
open Bichar PRS
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

/-- From side-Cartesian to physical Cartesian. -/
def mirror (b : Bool) : Change where
  f := turn b
  w := fun _ => 1
  σ := if b then -1 else 1

/-- From shrinking chamber to physical Cartesian. -/
def send (b : Bool) : Change where
  f := into b
  w := (atlas .i).w
  σ := (mirror b).σ

section
variable {x : V 4} {b : Bool} {g : Fabric}

theorem mirror_metric (b) (g) (hx : x ∈ X) :
    (mirror b).metric (met g) x = met (face b g) x := by
  rw [met_face _ _ hx, Change.metric, Change.frame]
  simp [mirror, Change.jac]

theorem mirror_sign (b) : (mirror b).σ ^ 2 = 1 := by cases b <;> simp [mirror]

theorem mirror_time (b x) : turn b x 0 = (mirror b).σ * x 0 := by
  rw [turn_time]; cases b <;> simp [mirror]

theorem mirror_jac_time (b) (hx : x ∈ X) (v : V 4) :
    (mirror b).σ * (jacmat (turn b) x *ᵥ v) 0 = v 0 := by
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have h := L.hasFDerivAt.comp x (diff_turn b hx).hasFDerivAt
  rw [show L ∘ turn b = fun y => (mirror b).σ * L y from funext (mirror_time _)] at h
  have e : ((fderiv ℝ (turn b) x) v) 0 = (mirror b).σ * v 0 :=
    DFunLike.congr_fun (h.unique (L.hasFDerivAt.const_mul _)) v
  rw [jacmat_mulVec, e, ← mul_assoc, ← sq, mirror_sign, one_mul]

theorem mirror_ready (H : ∀ c, Live (face c g)) (b) (hx : x ∈ X) :
    (mirror b).Ready (met g) x := by
  have hs : Sliced ((mirror b).metric (met g) x) := by
    rw [mirror_metric _ _ hx]
    exact (H b).good _ hx
  refine ⟨H false _ (turn_mem.mpr hx), (contDiffAt_turn b hx).of_le (by decide),
    contDiffAt_const, zero_lt_one, mirror_sign _, hs, ?_⟩
  obtain ⟨v,hv⟩ := hs.good.exists_time
  exact ⟨v,hv, (mirror_jac_time b hx v).symm ▸ ((Cone.ofSlice_time ..).mp hv).2⟩

theorem mirror_at (H : ∀ c, Live (face c g)) (b) (hx : x ∈ X) :
    (mirror b).At (met (face b g)) (met g) x := by
  have h := mirror_ready H b hx
  refine ⟨H b _ hx, h.target, h.cd.of_le (by decide), h.cd_w.of_le (by decide),
    h.pos, h.sign, ?_, ?_⟩
  · exact (isOpen_X.eventually_mem hx).mono fun _ hy => (mirror_metric b g hy).symm
  · unfold Change.Positive
    rw [← mirror_metric _ _ hx]
    exact h.positive

theorem send_metric (b g) : (send b).metric (met g) = gi (face b g) := by
  funext u
  change pull (met g (into b u)) (exp (-(scaleLog .i u)) • jacmat (into b) u) = _
  rw [pull_smul, pull_into, smul_smul, sq, ← exp_add, ← exp_add,
    show _ + -2 * u 0 = (0 : ℝ) from ?_, exp_zero, one_smul]
  simp [scaleLog]
  ring

theorem send_jac_time (b x v) :
    (send b).σ * ((send b).jac x *ᵥ v) 0 = ((atlas .i).jac x *ᵥ v) 0 := by
  change _ * (jacmat (into b) x *ᵥ v) 0 = _
  rw [jac_into, ← Matrix.mulVec_mulVec]
  exact mirror_jac_time b (ofI_ne _) _

theorem send_ready_side (hg : Live g) (hb : Live (face b g)) (hx : x ∈ Cyl.face .i (face b g)) :
    (send b).Ready (met g) x := by
  have h := hb.ready _ hx
  refine ⟨hg _ (into_ne b x), ((contDiff_into b).of_le (by decide)).contDiffAt,
    h.cd_w, h.pos, mirror_sign _, ?_, ?_⟩
  · rw [send_metric]
    exact h.sliced
  · rw [send_metric]
    obtain ⟨v, hv, hv'⟩ := h.positive
    refine ⟨v,hv,?_⟩
    rw [send_jac_time]
    rwa [show (atlas .i).σ = 1 from rfl, one_mul] at hv'

theorem send_ready (H : ∀ c, Live (face c g)) (hx : x ∈ Cyl.face .i (face b g)) :
    (send b).Ready (met g) x :=
  send_ready_side (H false) (H b) hx

theorem send_at_side [ChangeAPI] (hg : Live g) (hb : Live (face b g))
    (hx : x ∈ Cyl.face .i (face b g)) :
    (send b).At (gi (face b g)) (met g) x := by
  rw [← send_metric]
  exact (send_ready_side hg hb hx).toAt

theorem send_at [ChangeAPI] (H : ∀ c, Live (face c g))
    (hx : x ∈ Cyl.face .i (face b g)) :
    (send b).At (gi (face b g)) (met g) x :=
  send_at_side (H false) (H b) hx

end

/-! ## Inner slices: cotangent change in scale-free form -/

/-- Physical clock of a shrinking chamber slice, on the inner chart. -/
def slice (b : Bool) (s : ℝ) : ℝ :=
  (send b).σ * qTime s

/-- Unit-scale spatial identification: chamber → physical, after rescaling the latter. -/
def hinge (b : Bool) (x : V 3) :=
  sp (turn b (tx (-1) x))

/-- Unit-scale spatial identification: physical → chamber. -/
def unhinge (b : Bool) (x : V 3) :=
  sp (turn b (tx (-(send b).σ) x))

open _root_.Matrix

def swing (b : Bool) (e : Phase) : Phase :=
  (hinge b e.1, (send b).σ • ((jacmat (unhinge b) (hinge b e.1))ᵀ *ᵥ e.2))

def unswing (b : Bool) (e : Phase) : Phase :=
  (unhinge b e.1, (send b).σ • ((jacmat (hinge b) (unhinge b e.1))ᵀ *ᵥ e.2))

theorem send_sign (b) : (send b).σ ^ 2 = 1 := mirror_sign _

theorem send_sign_ne (b) : (send b).σ ≠ 0 := by
  intro h; simpa [h] using send_sign b

private theorem cd (b) {t : ℝ} (ht : t ≠ 0) :
    ContDiff ℝ ∞ (fun x => sp (turn b (tx t x))) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hx : tx t x ∈ X := by
    intro h
    exact ht (congrFun h 0)
  exact ((contDiffAt_turn b hx).comp x (contDiffAt_const.tx contDiffAt_id)).sp

theorem cd_hinge (b) : ContDiff ℝ ∞ (hinge b) := cd b (by norm_num)

theorem cd_unhinge (b) : ContDiff ℝ ∞ (unhinge b) := cd b (neg_ne_zero.mpr (send_sign_ne b))

theorem cd_swing (b) : ContDiff ℝ ∞ (swing b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro e
  have h := ((cd_hinge b).comp contDiff_fst).contDiffAt (x := e)
  have d := ((cd_unhinge b).contDiffAt.jacmat (r := ∞) le_rfl).comp e h
  exact h.prodMk ((d.matrix_transpose.matrix_mulVec contDiffAt_snd).const_smul _)

theorem cd_unswing (b) : ContDiff ℝ ∞ (unswing b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro e
  have h := ((cd_unhinge b).comp contDiff_fst).contDiffAt (x := e)
  have d := ((cd_hinge b).contDiffAt.jacmat (r := ∞) le_rfl).comp e h
  exact h.prodMk ((d.matrix_transpose.matrix_mulVec contDiffAt_snd).const_smul _)

theorem tx_hinge (b x) : tx (-(send b).σ) (hinge b x) = turn b (tx (-1) x) := by
  have h : turn b (tx (-1) x) 0 = -(send b).σ := by rw [mirror_time, tx_zero, mul_neg_one]; rfl
  rw [← h]
  exact tx_sp _

theorem unhinge_hinge (b x) : unhinge b (hinge b x) = x := by
  rw [unhinge, tx_hinge, turn_turn, sp_tx]

theorem hinge_unhinge (b x) : hinge b (unhinge b x) = x := by
  rw [hinge, unhinge]
  have h : turn b (tx (-(send b).σ) x) 0 = -1 := by
    rw [mirror_time, tx_zero]
    change (send b).σ * _ = _
    rw [mul_neg, ← sq, send_sign]
  rw [← h, tx_sp, turn_turn, sp_tx]

theorem unswing_swing (b e) : unswing b (swing b e) = e := by
  unfold unswing swing
  rw [unhinge_hinge, mulVec_smul, mulVec_mulVec, ← transpose_mul,
    ← jacmat_comp ((cd_unhinge b).differentiable (by decide) _)
      ((cd_hinge b).differentiable (by decide) _),
    show unhinge b ∘ hinge b = id from funext (unhinge_hinge _),
    jacmat_id, transpose_one, one_mulVec, smul_smul, ← sq, send_sign, one_smul]

theorem swing_unswing (b e) : swing b (unswing b e) = e := by
  unfold swing unswing
  rw [hinge_unhinge, mulVec_smul, mulVec_mulVec, ← transpose_mul,
    ← jacmat_comp ((cd_hinge b).differentiable (by decide) _)
      ((cd_unhinge b).differentiable (by decide) _),
    show hinge b ∘ unhinge b = id from funext (hinge_unhinge _),
    jacmat_id, transpose_one, one_mulVec, smul_smul, ← sq, send_sign, one_smul]

theorem unswing_false : unswing false = id := by
  have h : hinge false = id := funext (sp_tx _)
  have h' : unhinge false = id := funext (sp_tx _)
  funext e
  rw [unswing, h', h, jacmat_id, transpose_one, one_mulVec, show (send false).σ = 1 from rfl,
    one_smul]
  rfl

theorem swing_rescale (b c e) : swing b (rescale c e) = rescale c (swing b e) := by
  unfold swing rescale
  rw [mulVec_smul, smul_comm _ c]

theorem unswing_rescale (b c e) : unswing b (rescale c e) = rescale c (unswing b e) := by
  unfold unswing rescale
  rw [mulVec_smul, smul_comm _ c]

variable {s : ℝ} {x : V 3} {e : Phase} {g : Fabric} {b : Bool}

private theorem map (b) (hx : tx s x ∈ inside) :
    into b (tx s x) = exp (-s) • tx (-(send b).σ) (hinge b x) := by
  rw [into, inside_place hx, tx_zero, sp_tx, qTime, tx_hinge, ← turn_exp_smul, ← tx_smul,
    mul_neg_one]

theorem into_inside (b) (hx : tx s x ∈ inside) :
    into b (tx s x) = tx (slice b s) (exp (-s) • hinge b x) := by
  rw [map b hx, ← tx_smul, slice, qTime, mul_neg, mul_neg, mul_comm]

private theorem jmap (b) (hx : tx s x ∈ inside) :
    (send b).jac (tx s x) * jacmat (tx s) x =
      exp (-s) • (jacmat (tx (-(send b).σ)) (hinge b x) * jacmat (hinge b) x) := by
  have d (t : ℝ) : Differentiable ℝ (tx t : V 3 → V 4) :=
    (contDiff_const.tx contDiff_id).differentiable one_ne_zero
  have h : into b ∘ tx s =ᶠ[𝓝 x]
      exp (-s) • (tx (-(send b).σ) ∘ hinge b) :=
    ((d s x).continuousAt.eventually (inside_open.eventually_mem hx)).mono fun _ hy => map _ hy
  have dh := (cd_hinge b).differentiable (by decide) x
  change jacmat (into b) _ * jacmat (tx s) x = _
  rw [← jacmat_comp ((contDiff_into b).differentiable (by decide) _) (d _ _),
    ← jacmat_comp (d _ _) dh, h.jacmat_eq]
  refine ext_of_mulVec_single fun i => ?_
  rw [smul_mulVec, jacmat_mulVec, jacmat_mulVec, fderiv_const_smul ((d _ _).comp x dh)]
  rfl

private theorem back (b) (hx : tx s x ∈ inside) (h : Met) (p : V 3) :
    (send b).back h (tx s x) (exp s • p) =
      (send b).σ • ((jacmat (hinge b) x)ᵀ *ᵥ p) := by
  rw [Change.back, sp_smul, ← transpose_jacmat_tx_mulVec s x,
    mulVec_mulVec, ← transpose_mul, jmap b hx, transpose_smul, transpose_mul, smul_mulVec,
    ← mulVec_mulVec, transpose_jacmat_tx_mulVec, wav, sp_tx, mulVec_smul, exp_neg,
    inv_smul_smul₀ (exp_pos _).ne']

variable [ChangeAPI]

theorem at_inside (hg : Live g) (hb : Live (face b g)) {x : V 4} (hx : x ∈ inside) :
    (send b).At (gi (face b g)) (met g) x :=
  send_at_side hg hb (hb.good.temporal_i hx)

theorem phase_inside (hg : Live g) (hb : Live (face b g)) (he : tx s e.1 ∈ inside) :
    (send b).phase (gi (face b g)) s e = resize s (swing b e) := by
  apply Prod.ext
  · change sp (into b _) = _
    rw [into_inside b he, sp_tx]; rfl
  · have h := congrArg Prod.snd (unswing_swing b e)
    rw [unswing, show unhinge b (swing b e).1 = e.1 from unhinge_hinge ..] at h
    have k := (back b he (met g) (swing b e).2).trans h
    change (send b).push _ _ _ = exp s • _
    exact (congrArg _ k.symm).trans ((at_inside hg hb he).push_back _)

end Rig.Geo
end

namespace PRS

open Filter
open Cyl hiding face
open scoped Topology

variable {p : V 4} {b : Bool} {g h : Fabric}

lemma face_inj_apply (hp : p ∈ X)
    (he : face b g (turn b p) = face b h (turn b p)) : g p = h p := by
  rw [← face_face b g, ← face_face b h, face_apply _ _ hp, face_apply b (face b h) hp, he]

lemma face_inj_germ (hp : p ∈ X)
    (he : face b g =ᶠ[𝓝 (turn b p)] face b h) : g =ᶠ[𝓝 p] h := by
  filter_upwards [isOpen_X.mem_nhds hp, (contDiffAt_turn b hp).continuousAt.eventually he]
    with _ hx e using face_inj_apply hx e

end PRS

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
