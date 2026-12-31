module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionGeoAPI
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Physical
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.TurnForms
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.ReductionOverlap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.FormPull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanTransformPull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Connection covariance and auxiliary differentiation

Provide the `GeoAPI`. The main step is identifying the auxiliary
differential operator with a geometric exterior derivative
(`Exterior.eval`). We get the background spin clutching by
uniqueness for torsion; we transport curvature and the auxiliary
operators using this clutching.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false

noncomputable section

section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.PolyFamily

open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.CEFE

/-!
## Covariance under changes of coordinates and internal rotations
-/

namespace Reduction
open scoped SmoothBranching.VRing

open _root_.Matrix _root_.Filter

/-- Coordinate change together with internal gauge (spatial rotations).
We transport forms and spin along this clutch. -/
public structure Clutch where
  y : V 4 → V 4
  r : V 4 → Mat 3 3
  y_cd : ContDiff ℝ ∞ y
  r_cd : ContDiff ℝ ∞ r

namespace Clutch

variable (c : Clutch) {z : V 4}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Turns E]

@[expose] public def Ok (z : V 4) : Prop := ∀ᶠ x in 𝓝 z, IsTurn (c.r x)

lemma Ok.turn {c} (h : Ok c z) : IsTurn (c.r z) := by unfold Ok at h; exact h.self_of_nhds

lemma Ok.eventually {c} (h : Ok c z) : ∀ᶠ x in 𝓝 z, Ok c x :=
  eventually_eventually_nhds.mpr h

@[expose] public def p₁ (z : V 4) (u : Frm E) : Frm E :=
  fun i => rotate (c.r z) (pull₁ (jacmat c.y z) u i)

def p₂ (z : V 4) (t : Two E) : Two E :=
  map₂ (rotate (c.r z)) (pull₂ (jacmat c.y z) t)

/-- Axis vector of the skew part. -/
@[expose] public def axial (m : Mat 3 3) : V 3 :=
  (1/2 : ℝ) • row3 (m 2 1 - m 1 2) (m 0 2 - m 2 0) (m 1 0 - m 0 1)

@[expose] public def rate (z : V 4) : Spin :=
  fun i => (0, axial (pd i c.r z * (c.r z)ᵀ))

/-- Transformation in the connection convention ∂ + a. -/
@[expose] public def connection (z : V 4) (a : Spin) : Spin := c.p₁ z a - c.rate z

lemma axial_cross {m : Mat 3 3} (h : m + mᵀ = 0) (v : V 3) :
    cross (axial m) v = m *ᵥ v := by
  have e (m : Mat 3 3) (v : V 3) :
      cross (axial m) v =
        rotate m v - (1/2 : ℝ) • (rotate m v + rotate mᵀ v) := by vring
  rw [e, rotate_v3, rotate_v3, ← add_mulVec, h, zero_mulVec, smul_zero, sub_zero]

lemma dr : DifferentiableAt ℝ c.r z := c.r_cd.differentiable (by simp) z
lemma dy : DifferentiableAt ℝ c.y z := c.y_cd.differentiable (by simp) z

lemma rate_cross (h : c.Ok z) (i) (v : V 3) :
    cross (c.rate z i).2 (rotate (c.r z) v) = pd i c.r z *ᵥ v := by
  have e : (fun x => c.r x * (c.r x)ᵀ) =ᶠ[𝓝 z] fun _ => 1 :=
    h.eventually.mono fun _ k => mul_eq_one_comm.mp k.turn.1
  have e' := e.pd_eq (i := i)
  rw [pd_matrix_mul c.dr c.dr.matrix_transpose, pd_matrix_transpose c.dr, pd_const] at e'
  simp only [rate]
  rw [axial_cross, rotate_v3, mulVec_mulVec, mul_assoc, h.turn.1, mul_one]
  rwa [transpose_mul, transpose_transpose]

lemma pd_rotate3 (h : c.Ok z) {v : V 4 → V 3} (hv : DifferentiableAt ℝ v z) (i) :
    pd i (fun x => rotate (c.r x) (v x)) z =
      cross (c.rate z i).2 (rotate (c.r z) (v z)) + rotate (c.r z) (pd i v z) := by
  rw [c.rate_cross h]
  simp only [rotate_v3, pd_matrix_mulVec c.dr hv]

lemma drt {v : V 4 → E} (hv : DifferentiableAt ℝ v z) :
    DifferentiableAt ℝ (fun x => rotate (c.r x) (v x)) z :=
  (cd_rotate.differentiable (by simp) _).comp z (c.dr.prodMk hv)

end Clutch

/-- Rotation-compatible Lie algebra action, with a differentiated
rotation formula. -/
structure HasRate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Turns E]
    (op : LorAlg → E → E) : Prop where
  bil : IsBilinearMap ℝ op
  rot {r} (h : IsTurn r) (m v) :
    rotate r (op m v) = op (rotate r m) (rotate r v)
  pd_rt {c : Clutch} {z} (h : c.Ok z) {v} (hv : DifferentiableAt ℝ v z) (i) :
    pd i (fun x => rotate (c.r x) (v x)) z =
      op (c.rate z i) (rotate (c.r z) (v z)) + rotate (c.r z) (pd i v z)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : V 4 → Frm E} {z : V 4}

lemma diff_tail (hu : DifferentiableAt ℝ u z) :
    DifferentiableAt ℝ (fun x => tail (u x)) z :=
  differentiableAt_pi.mpr fun _ => differentiableAt_pi.mp hu _

lemma pd_tail (hu : DifferentiableAt ℝ u z) (i) :
    pd i (fun x => tail (u x)) z = tail (pd i u z) := by
  funext j
  rw [← pd_apply (diff_tail hu)]
  exact pd_apply hu _

end

lemma rate_act : HasRate LorAlg.act where
  bil := act_bil
  rot h := h.rotate_act
  pd_rt {c z} h {v} hv i := by
    have ax : (c.rate z i).1 = 0 := rfl
    apply tail_ext
    · rw [← pd_apply (c.drt hv)]
      simp only [LorAlg.act, Pi.add_apply, rotate_four_zero, rotate_real, pd_apply hv, join_zero,
        ax, dot_sum, zero_dotProduct, zero_add]
    · change _ = tail (LorAlg.act _ _) + tail _
      rw [← pd_tail (c.drt hv)]
      simp only [tail_rotate, LorAlg.act, tail_join, ax, smul_zero, zero_add]
      rw [c.pd_rotate3 h (diff_tail hv), pd_tail hv]

lemma rate_br : HasRate LorAlg.br where
  bil := br_bil
  rot h := h.rotate_br
  pd_rt {c z} h {v} hv i := by
    have ax : (c.rate z i).1 = 0 := rfl
    have l (x) : cross 0 x = 0 := by vring
    have hf : DifferentiableAt ℝ (fun x => (v x).1) z := hv.fst
    have hs : DifferentiableAt ℝ (fun x => (v x).2) z := hv.snd
    refine (pd_prodMk (c.drt hf) (c.drt hs)).trans ?_
    rw [c.pd_rotate3 h hf, c.pd_rotate3 h hs, LorAlg.br, ax, l, l, zero_add, sub_zero]
    erw [pd_fst hv, pd_snd hv]
    rfl

namespace Clutch

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Turns E]
    {op : LorAlg → E → E} {c : Clutch} {z : V 4}

lemma conn_rule (h : c.Ok z) (hr : HasRate op) (a : Spin)
    {v} (hv : DifferentiableAt ℝ v z) (i) :
    pd i (fun x => rotate (c.r x) (v x)) z +
        op (c.connection z a i) (rotate (c.r z) (v z)) =
      rotate (c.r z) (pd i v z + op (pull₁ (jacmat c.y z) a i) (v z)) := by
  rw [hr.pd_rt h hv, connection, Pi.sub_apply, (FormCalc.lft hr.bil _).map_sub,
    map_add, hr.rot h.turn, p₁]
  abel

variable {a b : V 4 → Spin}

lemma cov0 (h : c.Ok z) (ha : b z = c.connection z (a (c.y z)))
    {v} (hv : DifferentiableAt ℝ v (c.y z)) :
    cov₀ b (fun x => rotate (c.r x) (v (c.y x))) z =
      c.p₁ z (cov₀ a v (c.y z)) := by
  unfold cov₀ p₁
  rw [ha, (Cov.lin_pull₁ _).map_add, ← Cov.parts_comp hv c.dy,
    ← Cov.pull₁_map _ (FormCalc.lft act_bil _)]
  exact funext fun i => conn_rule h rate_act _ (hv.comp z c.dy) i

omit [Turns E] in
lemma cov_get (w : Spin) {v} (dv : DifferentiableAt ℝ v z) (i j) :
    (d₁ (parts v z) + w11 op w (v z)).get i j =
      (pd i (fun x => v x j) z + op (w i) (v z j)) -
      (pd j (fun x => v x i) z + op (w j) (v z i)) := by
  rw [(Cov.lin_get ..).map_add, Cov.d₁_get, FormCalc.get_w11, pd_apply dv, pd_apply dv, parts, parts]
  abel

lemma cov1 [FiniteDimensional ℝ E] (h : c.Ok z) (hr : HasRate op)
    (ha : b z = c.connection z (a (c.y z)))
    {u} (du : DifferentiableAt ℝ u (c.y z)) {v}
    (e : v =ᶠ[𝓝 z] fun x => c.p₁ x (u (c.y x))) :
    cov₁ op b v z = c.p₂ z (cov₁ op a u (c.y z)) := by
  let w x := pull₁ (jacmat c.y x) (u (c.y x))
  let v' x i := rotate (c.r x) (w x i)
  change v =ᶠ[𝓝 z] v' at e
  have ep : parts v z = parts v' z := funext fun _ => e.pd_eq
  have dw : DifferentiableAt ℝ w z := by
    change DifferentiableAt ℝ (fun x => pull₁ (jacmat c.y x) ((u ∘ c.y) x)) z
    poly_fam [jacmat, Function.comp]
    · exact (c.y_cd.contDiffAt.jacmat (show ∞+1 ≤ ∞ by simp)).differentiableAt (by simp)
    · exact du.comp z c.dy
  have d := differentiableAt_pi.mp dw
  have dv : DifferentiableAt ℝ v' z := differentiableAt_pi.mpr fun i => c.drt (d i)
  rw [cov₁, ep, e.self_of_nhds, ha, p₂, cov₁, (Cov.lin_pull₂ _).map_add,
    ← Cov.d₁_pull du (c.y_cd.contDiffAt.of_le (by decide)), ← w11_pull _ hr.bil]
  refine Two.ext fun i j => ?_
  rw [cov_get _ dv, get_map₂_linear, cov_get _ dw, map_sub]
  exact congrArg₂ (· - ·) (conn_rule h hr _ (d j) i) (conn_rule h hr _ (d i) j)

lemma act_inj {m n : LorAlg} (h : ∀ v, m.act v = n.act v) : m = n := by
  have e : w11 LorAlg.act (fun _ => m) flatLegs = w11 LorAlg.act (fun _ => n) flatLegs := by
    simp only [w11, h]
  apply_fun untwistFlat at e
  rw [untwist_flat, untwist_flat] at e
  exact congrFun e 0

-- Curvature transformation follows by applying the squared covariant
-- derivative to arbitrary vectors. No explicit Maurer-Cartan calculation.

lemma curv (h : c.Ok z) (da : DifferentiableAt ℝ a (c.y z))
    (db : DifferentiableAt ℝ b z)
    (ha : b =ᶠ[𝓝 z] fun x => c.connection x (a (c.y x))) :
    curvAt b z = c.p₂ z (curvAt a (c.y z)) := by
  refine Two.ext fun i j => act_inj fun v => ?_
  let w := rotate (c.r z)ᵀ v
  have ev : rotate (c.r z) w = v := by
    rw [← rotate_mul, mul_eq_one_comm.mp h.turn.1, rotate_one]
  have e : cov₀ b (fun x => rotate (c.r x) w) =ᶠ[𝓝 z] fun x =>
      c.p₁ x (cov₀ a (fun _ => w) (c.y x)) := by
    filter_upwards [ha, h.eventually] with x k hx
    exact cov0 (v := fun _ => w) (a := a) hx k (differentiableAt_const w)
  have du : DifferentiableAt ℝ (cov₀ a (fun _ => w)) (c.y z) := by
    have o (x) : parts (fun _ => w) x = 0 := by funext t; exact pd_const _
    unfold cov₀
    simp only [o, zero_add]
    poly_fam
    exact da
  have g := cov1 h rate_act ha.self_of_nhds du e
  rw [cov_sq db ((cd_rot c.r_cd contDiff_const).contDiffAt.of_le (by decide)),
    ev, cov_sq da contDiffAt_const, p₂, ← Cov.pull₂_map _ (FormCalc.lft act_bil w)] at g
  apply_fun (fun r => r.get i j) at g
  rw [Cov.map₂_get (FormCalc.lft act_bil v), get_map₂_linear, Cov.map₂_get (FormCalc.lft act_bil w),
    h.turn.rotate_act, ev] at g
  rw [g, p₂, get_map₂_linear]

lemma p₁_colegs (c : Clutch) (z) (m : Mat 4 4) :
    c.p₁ z (colegs m) =
      colegs (block (c.r z) * m * jacmat c.y z) := by
  funext i
  rw [p₁, rotate_v4, ← colegs_mul, mul_assoc]
  rfl

public lemma spin (h : c.Ok z) {m n : V 4 → Mat 4 4}
    (dm : DifferentiableAt ℝ m (c.y z))
    (hm : (m (c.y z)).det ≠ 0) (hn : (n z).det ≠ 0)
    (e : n =ᶠ[𝓝 z] fun x => block (c.r x) * m (c.y x) * jacmat c.y x) :
    spinOf n z = c.connection z (spinOf m (c.y z)) := by
  let b x := c.connection x (spinOf m (c.y x))
  have ec : (fun x => colegs (n x)) =ᶠ[𝓝 z] fun x => c.p₁ x (colegs (m (c.y x))) := by
    filter_upwards [e] with x k
    rw [k, p₁_colegs]
  have d : DifferentiableAt ℝ (fun x => colegs (m x)) (c.y z) := by poly_fam; exact dm
  apply torsion_unique hn
  change cov₁ LorAlg.act b (fun x => colegs (n x)) z = 0
  rw [cov1 h rate_act (a := spinOf m) (b := b) rfl d ec]
  change c.p₂ z (torsionAt m (c.y z) (spinOf m (c.y z))) = 0
  rw [torsion_zero hm, p₂, (Cov.lin_pull₂ _).map_zero]
  exact (Cov.lin_map₂ (rotate _).isLinear).map_zero

end Clutch

end Reduction

/-!
## Background connection on packed overlaps
-/

section

open SmoothBranching.Micro Pack Reduction _root_.Filter

namespace Reduction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma parts_shift {f : V 4 → E} {z u}
    (e : (fun x => f (x + u)) =ᶠ[𝓝 z] f) : parts f (z + u) = parts f z := by
  funext i
  rw [parts, pd, ← fderiv_comp_add_right, e.fderiv_eq]; rfl

-- Also follows from Stat.Rf.F.parts_per; avoid importing that layer.

lemma parts_per {f : V 4 → E} (hp : ∀ t, TPer (fun x => f (tx t x))) (t) :
    TPer (fun x => parts f (tx t x)) := by
  intro x k
  dsimp only
  rw [show tx t (x + grid k) = tx t x + tx 0 (grid k) by rw [← tx_add, add_zero]]
  apply parts_shift
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [← tx_sp z, ← tx_add, add_zero]
    exact hp ..

lemma parts_tail {f : V 4 → E}
    (h : ∀ t : ℝ, 2 < |t| → ∀ x, f (tx t x) = f (tx 3 x))
    {t : ℝ} (ht : 2 < |t|) (x) :
    parts f (tx t x) = parts f (tx 3 x) := by
  let u := tx (3 - t) (0 : V 3)
  have e : (fun z => f (z + u)) =ᶠ[𝓝 (tx t x)] f := by
    have c : Continuous (fun z : V 4 => z 0) := continuous_apply (0 : Fin 4)
    have ht' : 2 < |(tx t x) 0 + (3-t)| := by rw [tx_zero, add_sub_cancel]; norm_num
    filter_upwards [c.abs.continuousAt.eventually (lt_mem_nhds ht),
      (c.add continuous_const).abs.continuousAt.eventually (lt_mem_nhds ht')] with z hz hzu
    rw [← tx_sp z, ← tx_add, add_zero, h (z 0 + (3-t)) hzu, h _ hz]
  rw [show tx 3 x = tx t x + u by rw [← tx_add, add_zero, add_sub_cancel],
    parts_shift e]

public lemma spin_per {m : V 4 → Mat 4 4} (hp : ∀ t, TPer (fun x => m (tx t x))) (t) :
    TPer (fun x => spinOf m (tx t x)) := by
  have he := parts_per (f := fun z => colegs (m z))
    (fun _ _ _ => congrArg colegs (hp ..)) t
  intro x k
  simp only [spinOf, torsionAt, hp t x k, he x k]

end Reduction

namespace Auxiliary

variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y) {i j : Disk Y} {z : V 4}

public lemma γ_cd : ContDiff ℝ ∞ a.γ :=
  contDiff_iff_contDiffAt.mpr fun _ => cd_spinOf a.e_cd.contDiffAt (a.e_pos _).ne'

public lemma γ_per (t) : TPer (fun x => a.γ (tx t x)) := spin_per a.e_per t

lemma γ_tail {t} (ht : 2 < |t|) (x) : a.γ (tx t x) = a.γ (tx 3 x) := by
  have he := parts_tail (f := fun z => colegs (a.e z))
    (fun _ h _ => congrArg colegs (a.e_tail h _)) ht x
  simp only [γ, spinOf, torsionAt, a.e_tail ht, he]

lemma Pinv_cd : ContDiff ℝ ∞ (fun x => (a.P x)⁻¹) :=
  a.P_cd.matrix_inv fun _ => (a.P_pos _).ne'

public lemma r_cd : ContDiff ℝ ∞ a.r := by
  unfold r
  poly_fam [P, curvAt, sp]
  · exact (a.P_cd.comp contDiff_sp).contDiffAt
  · exact (a.P_pos _).ne'
  · exact cd_curvAt a.γ_cd.contDiffAt

public lemma r_per (t) : TPer (fun x => a.r (tx t x)) := by
  intro x k
  simp only [r, sp_tx, curvAt, a.P_per x k, a.γ_per t x k, parts_per a.γ_per t x k]

lemma r_tail {t} (ht : 2 < |t|) (x) : a.r (tx t x) = a.r (tx 3 x) := by
  have h := parts_tail (f := a.γ) (fun _ => a.γ_tail) ht x
  simp only [r, sp_tx, curvAt, a.γ_tail ht, h]

public lemma pull_r (z) : pull₂ (a.P (sp z)) (a.r z) = curvAt a.γ z :=
  pull₂_cancel (a.P_pos _).ne' _

@[expose] public def clutch (i j : Disk Y) : Clutch :=
  ⟨trip i j, fun z => a.rot i j (sp z), trip_cd .., (a.rot_cd i j).comp contDiff_sp⟩

public lemma overlap_sp {ρ} (h : Overlap i j ρ (sp z)) : ∀ᶠ w in 𝓝 z, Overlap i j ρ (sp w) :=
  continuous_sp.continuousAt.eventually h.eventually

public lemma clutch_ok (h : Overlap i j 1 (sp z)) : (a.clutch i j).Ok z :=
  (overlap_sp h).mono fun _ => a.rot_overlap

public lemma γ_clutch (h : Overlap i j 1 (sp z)) :
    a.γ z = (a.clutch i j).connection z (a.γ (trip i j z)) := by
  refine Clutch.spin (m := a.e) (n := a.e) (a.clutch_ok h)
    (a.e_cd.differentiable (by simp) _) (a.e_pos _).ne' (a.e_pos _).ne' ?_
  unfold clutch
  filter_upwards [overlap_sp h] with x hx
  simpa only [trip_jac] using (a.e_overlap hx).symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Turns E]

public lemma clutch_pull₁ (h : Overlap i j 1 (sp z)) (u : Frm E) :
    (a.clutch i j).p₁ z (pull₁ (a.P (sp (trip i j z))) u) =
      pull₁ (a.P (sp z)) (rotate (a.rot i j (sp z)) u) := by
  unfold Clutch.p₁
  simp only [clutch]
  rw [Cov.pull₁_map _ (rotate (E := E) _).isLinear,
    Cov.pull₁_map _ (rotate (E := E) _).isLinear,
    rotate₁, ← pull₁_mul, ← pull₁_mul, a.P_trip h]

lemma clutch_pull₂ (h : Overlap i j 1 (sp z)) (u : Two E) :
    (a.clutch i j).p₂ z (pull₂ (a.P (sp (trip i j z))) u) =
      pull₂ (a.P (sp z)) (rotate (a.rot i j (sp z)) u) := by
  simp only [Clutch.p₂, clutch]
  rw [← pull₂_map₂_linear, ← pull₂_map₂_linear, (a.rot_overlap h).rotate₂,
    ← pull₂_mul, ← pull₂_mul, a.P_trip h]

lemma r_overlap (h : Overlap i j 1 (sp z)) :
    rotate (a.rot i j (sp z)) (a.r (trip i j z)) = a.r z := by
  apply pull₂_inj (a.P_pos (sp z)).ne'
  rw [← a.clutch_pull₂ h, a.pull_r, a.pull_r]
  have d := a.γ_cd.differentiable (by simp)
  exact (Clutch.curv (a.clutch_ok h) (d _) (d _)
    ((overlap_sp h).mono fun _ => a.γ_clutch)).symm

public lemma r_coh (t) : a.Coh 1 (fun x => a.r (tx t x)) := by
  intro i j x h
  simpa only [sp_tx, trip_tx] using a.r_overlap (z := tx t x) (by simpa [sp_tx])

/-- Overlap lemma for covariant exterior differentiation of one-forms in
coordinate components obtained from auxiliary ones. -/
lemma cov_overlap [FiniteDimensional ℝ E] {op : LorAlg → E → E} (hr : HasRate op)
    (h : Overlap i j 1 (sp z))
    {u : V 4 → Frm E} {s : V 4 → Two E}
    (coh : ∀ᶠ w in 𝓝 z, rotate (a.rot i j (sp w)) (u (trip i j w)) = u w)
    (du : Differentiable ℝ u)
    (eqn : ∀ w, pull₂ (a.P (sp w)) (s w) =
      cov₁ op a.γ (fun x => pull₁ (a.P (sp x)) (u x)) w) :
    rotate (a.rot i j (sp z)) (s (trip i j z)) = s z := by
  apply pull₂_inj (a.P_pos (sp z)).ne'
  rw [← a.clutch_pull₂ h, eqn, eqn]
  symm
  apply Clutch.cov1 (u := fun x => pull₁ (a.P (sp x)) (u x))
    (a.clutch_ok h) hr (a.γ_clutch h)
  · poly_fam [P]
    · exact (a.P_cd.comp contDiff_sp).differentiable (by simp) _
    · exact du _
  · filter_upwards [overlap_sp h, coh] with w hw k
    exact ((a.clutch_pull₁ hw (u (trip i j w))).trans (congrArg _ k)).symm

end Auxiliary

end

/-!
## Covariant exterior differentiation in auxiliary components
-/

namespace Reduction

open SmoothBranching.Micro Pack

variable {U W : Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Package to verify the same operator construction in several degrees.
`p`, `q` are pullbacks in the domain and codomain; `alt` is the exterior
alternation (giving the symbol); `w` is connection action with wedge. -/
public structure Exterior (alt : Frm U → W) (w : Spin → U → W)
    (p : Mat 4 4 → U → U) (q : Mat 4 4 → W → W) : Prop where
  alt_lin : IsLinearMap ℝ alt
  w_bil : IsBilinearMap ℝ w
  p_lin (M) : IsLinearMap ℝ (p M)
  q_lin (M) : IsLinearMap ℝ (q M)
  p_cd : ContDiff ℝ ∞ (Function.uncurry p)
  q_cd : ContDiff ℝ ∞ (Function.uncurry q)
  cancel {M} : M.det ≠ 0 → ∀ v, q M (q M⁻¹ v) = v
  cancel' {M} : M.det ≠ 0 → ∀ v, q M⁻¹ (q M v) = v
  symbol (M k u) :
    q M (alt (long4 k u)) = alt (long4 (pull₁ M k) (p M u))

namespace Exterior

variable [FiniteDimensional ℝ U] {alt : Frm U → W} {w : Spin → U → W}
    {p : Mat 4 4 → U → U} {q : Mat 4 4 → W → W}
    (h : Exterior alt w p q)
    {Y : Mfd 3} [Pack Y] (a : Auxiliary Y)

def coeff (z : V 4) : U →L[ℝ] U :=
  ((h.p_lin (a.P (sp z))).mk' _).toContinuousLinearMap

lemma coeff_cd : ContDiff ℝ ∞ (h.coeff a) :=
  contDiff_clm_apply_iff.mpr fun _ =>
    h.p_cd.comp ((a.P_cd.comp contDiff_sp).prodMk contDiff_const)

lemma jet_eq (z u) :
    parts (fun x => p (a.P (sp x)) u) z = fun i => pd i (h.coeff a) z u := by
  have d := (h.coeff_cd a).differentiable (by simp) z
  funext i
  change pd i (fun x => h.coeff a x u) z = _
  rw [pd_clm_apply d (differentiableAt_const u), pd_const, map_zero, add_zero]

include h

lemma K_cd :
    ContDiff ℝ ∞ (fun z : V 4 × U => (a.auxDeriv alt w p q).K (z.1 0) (sp z.1) z.2) := by
  simp only [Auxiliary.auxDeriv, tx_sp, h.jet_eq]
  have da : ContDiff ℝ ∞ alt := (h.alt_lin.mk' _).toContinuousLinearMap.contDiff
  have wb : IsBoundedBilinearMap ℝ (Function.uncurry w) :=
    isBoundedBilinearMap_of_linear h.w_bil.toLinearMap
  have di := (a.Pinv_cd.comp contDiff_sp).comp
    (contDiff_fst (F := U))
  refine h.q_cd.comp (di.prodMk ((da.comp ?_).add ?_))
  · exact contDiff_pi.mpr fun i =>
      (((h.coeff_cd a).pd i (by simp)).comp contDiff_fst).clm_apply contDiff_snd
  · exact wb.contDiff.comp ((a.γ_cd.comp contDiff_fst).prodMk
      (h.p_cd.comp (((a.P_cd.comp contDiff_sp).comp contDiff_fst).prodMk contDiff_snd)))

lemma L_cd :
    ContDiff ℝ ∞ (fun z : V 4 × Sp3 U => (a.auxDeriv alt w p q).L (z.1 0) (sp z.1) z.2) := by
  simp only [Auxiliary.auxDeriv]
  have da : ContDiff ℝ ∞ alt := (h.alt_lin.mk' _).toContinuousLinearMap.contDiff
  have di := (a.Pinv_cd.comp contDiff_sp).comp
    (contDiff_fst (F := Sp3 U))
  refine h.q_cd.comp (di.prodMk (da.comp ?_))
  refine contDiff_pi.mpr fun i =>
    h.p_cd.comp (((a.P_cd.comp contDiff_sp).comp contDiff_fst).prodMk ?_)
  exact contDiff_pi.mp (show ContDiff ℝ ∞ (fun z : V 4 × Sp3 U => join 0 z.2) from by poly_fam) i

lemma K_lin (t x) : IsLinearMap ℝ ((a.auxDeriv alt w p q).K t x) := by
  simp only [Auxiliary.auxDeriv, h.jet_eq]
  apply (h.q_lin _).comp
  exact .add
    (h.alt_lin.comp (.pi fun _ => (pd _ (h.coeff a) _).isLinear))
    ((FormCalc.rgt h.w_bil _).comp (h.p_lin _))

omit [FiniteDimensional ℝ U] in
lemma L_lin (t x) : IsLinearMap ℝ ((a.auxDeriv alt w p q).L t x) := by
  have j : IsLinearMap ℝ (join (α := U) 0) := by poly_fam
  simp only [Auxiliary.auxDeriv]
  exact (h.q_lin _).comp (h.alt_lin.comp
    (.pi fun i => (h.p_lin _).comp (j.eval i)))

public lemma regular : (a.auxDeriv alt w p q).Regular where
  lin_K := h.K_lin a
  lin_L := h.L_lin a
  cd_K := h.K_cd a
  cd_L := h.L_cd a
  per_K t := by
    intro x k
    funext u
    have e := parts_per (f := fun z => p (a.P (sp z)) u)
      (fun _ _ _ => by simp only [sp_tx, a.P_per _ _]) t x k
    simp only [Auxiliary.auxDeriv, e, a.P_per x k, a.γ_per t x k]
  per_L t := by
    intro x k
    simp only [Auxiliary.auxDeriv, a.P_per x k]
  tail_K {t} ht := by
    funext x u
    have e := parts_tail (f := fun z => p (a.P (sp z)) u)
      (fun _ _ _ => by simp only [sp_tx]) ht x
    simp only [Auxiliary.auxDeriv, e, a.γ_tail ht]
  tail_L _ := rfl

omit h [FiniteDimensional ℝ U] in
lemma pull_ξ (x η) :
    pull₁ (a.P x) (join 0 (a.ξ x η)) = join 0 η := by
  rw [Auxiliary.P, pull₁_block_join]
  exact congrArg (join 0) (a.ξ_decomp x η)

omit h [FiniteDimensional ℝ U] in
lemma pull_t (x) :
    pull₁ (a.P x) (join (1 : ℝ) 0) = join 1 0 := by
  rw [Auxiliary.P, pull₁_block_join]
  congr 1
  funext i
  simp [spPull]

omit [FiniteDimensional ℝ U] in
public lemma top (t x η u) :
    (a.auxDeriv alt w p q).top t x η u = alt (long4 (join 0 (a.ξ x η)) u) := by
  rw [← h.cancel' (a.P_pos x).ne' (alt _), h.symbol, pull_ξ]
  unfold FirstOrder.top
  simp only [Auxiliary.auxDeriv]
  refine congrArg _ (congrArg alt (tail_ext ?_ ?_))
  · rw [long4, join_zero, join_zero, zero_smul, (h.p_lin _).map_zero]
  · funext i
    change p _ (tail (join _ _) i) = tail (join _ _) i • _
    rw [tail_join, tail_join, long3, (h.p_lin _).map_smul]

lemma parts_coeff (t x) {u} (du : DifferentiableAt ℝ u (tx t x)) :
    parts (fun z => p (a.P (sp z)) (u z)) (tx t x) =
      parts (fun z => p (a.P (sp z)) (u (tx t x))) (tx t x) +
        (fun i => p (a.P x) (parts u (tx t x) i)) := by
  rw [h.jet_eq]
  funext i
  change pd i (fun z => h.coeff a z (u z)) (tx t x) = _
  rw [pd_clm_apply ((h.coeff_cd a).differentiable (by simp) _) du, Pi.add_apply]
  rfl

public lemma eval (t x) {u} (du : DifferentiableAt ℝ u (tx t x)) :
    q (a.P x) ((a.auxDeriv alt w p q).eval t (fun x => u (tx t x)) x +
      alt (long4 (join 1 0) (pd 0 u (tx t x)))) =
    let v z := p (a.P (sp z)) (u z)
    alt (parts v (tx t x)) + w (a.γ (tx t x)) (v (tx t x)) := by
  have e : (fun i => p (a.P x) (parts u (tx t x) i)) =
      (fun i => p (a.P x) (join 0 (parts3 (fun x => u (tx t x)) x) i)) +
      long4 (join 1 0) (p (a.P x) (pd 0 u (tx t x))) := by
    refine tail_ext ?_ ?_
    · rw [Pi.add_apply, join_zero, long4, join_zero, one_smul,
        (h.p_lin _).map_zero, zero_add]
      rfl
    · funext i
      change p _ (pd i.succ u _) = p _ (tail (join _ _) i) + tail (join _ _) i • _
      rw [tail_join, tail_join, parts3, pd_tx_right du, Pi.zero_apply, zero_smul, add_zero]
  simp only [Auxiliary.auxDeriv, FirstOrder.eval, (h.q_lin _).map_add,
    h.cancel (a.P_pos x).ne', h.symbol, pull_t, sp_tx,
    h.parts_coeff a _ _ du, e, h.alt_lin.map_add]
  abel

end Exterior

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma d₁_long4 (k) (u : Frm E) : d₁ (long4 k u) = wedgeK k u := rfl

lemma d₁_time (u : Frm E) : d₁ (long4 (join 1 0) u) = (tail u, 0) := by
  have h (x y : E) : (1 : ℝ) • x - (0 : ℝ) • y = x := by simp
  have k (x y : E) : (0 : ℝ) • x - (0 : ℝ) • y = 0 := by simp
  apply Prod.ext
  · funext i
    fin_cases i <;> apply h
  · funext i
    fin_cases i <;> apply k

variable [FiniteDimensional ℝ E] {op : LorAlg → E → E} {Y : Mfd 3} [Pack Y]

lemma exterior₁ (hb : IsBilinearMap ℝ op) :
    Exterior d₁ (w11 op) pull₁ pull₂ where
  alt_lin := by poly_fam
  w_bil := FormCalc.bil11 hb
  p_lin := Cov.lin_pull₁
  q_lin := Cov.lin_pull₂
  p_cd := by poly_fam
  q_cd := by poly_fam
  cancel := pull₂_cancel
  cancel' := pull₂_cancel'
  symbol M k u := (w11_pull M (b := fun (r : ℝ) (x : E) => r • x) (by poly_fam) k u).symm

lemma dSpec [Turns E] (a : Auxiliary Y) (hr : HasRate op) :
    a.DSpec op (a.auxDeriv d₁ (w11 op) pull₁ pull₂) := by
  let d := a.auxDeriv d₁ (w11 op) pull₁ pull₂
  have h := exterior₁ hr.bil
  refine { top := h.top a
           eval_dt := fun t x u du => by simpa only [d₁_time] using h.eval a t x du
           good := { toRegular := h.regular a
                     top_rotate := ?_
                     eval_coh := ?_ } }
  · intro t i j x hx η u
    have k := hx.mono (by norm_num : (0.9 : ℝ) ≤ 1)
    rw [h.top, h.top, d₁_long4, d₁_long4, (a.rot_overlap k).rotate_wedgeK,
      rotate_join, map_zero, a.ξ_move k]
  intro t ρ hρ f df hf i j x hx
  let u z := f (sp z)
  let s (z : V 4) := d.eval (z 0) f (sp z)
  have du := (df.comp contDiff_sp).differentiable (by simp)
  have ho : Overlap i j ρ (sp (tx t x)) := by rwa [sp_tx]
  have coh : ∀ᶠ w in 𝓝 (tx t x), rotate (a.rot i j (sp w)) (u (trip i j w)) = u w := by
    filter_upwards [Auxiliary.overlap_sp ho] with w hw
    simpa only [u, sp_trip] using hf hw
  have eqn (w) : pull₂ (a.P (sp w)) (s w) =
      cov₁ op a.γ (fun z => pull₁ (a.P (sp z)) (u z)) w := by
    have e : pd 0 u w = 0 := by
      unfold u
      rw [pd_fun_comp (df.differentiable (by simp) _) (differentiable_sp w),
        pd_sp, sp_single_zero, map_zero]
    have g := h.eval a (w 0) (sp w) (u := u) (du _)
    have ez : d₁ (long4 (join 1 0) (pd 0 u w)) = 0 := by rw [e, d₁_time]; rfl
    rw [tx_sp, ez, add_zero] at g
    simpa only [u, sp_tx, s, d, cov₁] using g
  simpa only [s, sp_tx, tx_zero, trip_tx] using
    (a.cov_overlap hr (ho.mono (hρ.trans (by norm_num))) coh du eqn)

public theorem provideGeo [CurvatureAPI] [CoreAPI] : GeoAPI where
  facts a := {
    torsion := fun z => torsion_zero (a.e_pos z).ne'
    source := by
      intro i z hz
      rw [← hWedge_pull, ← colegs_mul, a.m_decomp, a.pull_r,
        show a.γ = spinOf a.e from rfl,
        Physical.spinH_eq a.e_cd.contDiffAt (a.e_pos _).ne',
        show coMetric a.e = a.G from funext a.metric, a.einstein hz]
    r_cd := a.r_cd
    r_per := a.r_per
    r_tail := a.r_tail
    r_coh := a.r_coh
    dLeg_spec := dSpec a rate_act
    dSpin_spec := dSpec a rate_br
  }

end Reduction

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Assembly] attribute [instance] LightFocusing.Beam.Reduction.provideGeo

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
