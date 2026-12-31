module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankZoomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Good
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.Build.Prolongation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.CameraFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Inflating a vertex

Proof of `Bank.ZoomAPI`. The chamber and zoom equations are both
canonical. The vertex-adapted choice of zoom basis respects both time
and the first slice spatial direction; thus the change of canonical
variables is affine. Composition gives the affine matching to exterior
increments on the tile, including the equations throughout WKB deletion
and linearization.

Then the scaling estimates, proof of `Bank.TinyAPI`. At the actual
calibration experiment the raw geometry has finite-order control
at level zero. Zoom widths are infinitesimal there; we issue a finitary
warranty encoding the corresponding separation, including for the LC
in both chambers (uniformly by echo compactness).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.Build

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix SmoothAt

open Matrix WJ EAlg House
open Render (VField)
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "M" => Mat 4 4
local notation "N" => Mat 10 10
local notation "G" => Ten ℝ

open Filter Cyl
open scoped Topology

local notation "Cd" => ContDiffAt ℝ ∞

namespace Inflate

open Stab.Laser

local notation "PhaseFn" => (X → ℝ)

/-! ## Affine change of canonical variables -/

structure BasisOK (B : M) : Prop where
  det : B.det ≠ 0
  row (j) : j ≠ 0 → B 0 j = 0
  col (i) : i ≠ 1 → B i 1 = 0

-- The column condition is guaranteed by the basis construction;
-- see `Way.basisMatrix`. Its deployment in choosing coordinates
-- allows affine matching even for *canonical* variables.

theorem basis_ok [Way.API] {g} (hg : Sliced g) : BasisOK (Way.basisMatrix g) where
  det := Way.basisMatrix_det hg
  row j h := by cases j using Fin.cases <;> [contradiction; simp [Way.basisMatrix]]
  col := Way.basisMatrix_col hg

namespace BasisOK

variable {B : Mat 4 4}

open EAlg.Reduced (size size_shift size_smul size_body size_dBody
  dBody body scale dBody_eq lift psym normE)

def a (B : M) : ℝ := (B 1 1 ^ 2)⁻¹

/-- Full change of variables. This formula uses the first-spatial-column
condition to hold for **all** inputs; see `up_decode`. Its differential
is constant, given by `Way.affineLink`. -/
def up (B : M) (u : G) : G := a B • (pullMat B *ᵥ body u) +
  (size u + Real.log (B 1 1 ^ 2) / 2 - 1) • scale

local notation "T" => Way.affineLink B

theorem link_mv (u) :
    T *ᵥ u = a B • (pullMat B *ᵥ dBody u) + size u • scale := by
  refine samples_mulVec _ (fun u v => ?_) (fun r u => ?_) u
  · rw [map_add, mulVec_add, Reduced.size_add]; module
  · rw [map_smul, mulVec_smul, size_smul]; module

theorem up_add (u k) : up B (u + k) = up B u + T *ᵥ k := by
  rw [up, up, link_mv, Reduced.size_add, show body (u + k) = body u + dBody k from by
    rw [body, body, map_add, add_right_comm], mulVec_add]
  module

theorem up_cd (u) : Cd (up B) u := by
  unfold up
  smooth_at [Reduced.size_cd, Reduced.body_cd]

variable (h : BasisOK B)

include h

theorem col_mul : B *ᵥ Pi.single 1 1 = B 1 1 • Pi.single 1 1 := by
  funext i
  simp [mulVec, Pi.single_apply]
  split
  · congr
  · exact h.col i ‹_›

theorem row_mul : Bᵀ *ᵥ Pi.single 0 1 = B 0 0 • Pi.single 0 1 := by
  funext i
  simp [mulVec, Pi.single_apply]
  split
  · congr
  · exact h.row i ‹_›

theorem ne : B 1 1 ≠ 0 := by
  intro e
  have : Pi.single (1 : Fin 4) (1 : ℝ) = 0 :=
    mv_inj h.det (by rw [h.col_mul, e, zero_smul, mulVec_zero])
  simpa using congrFun this 1

theorem apos : 0 < a B := inv_pos.mpr (sq_pos_of_ne_zero h.ne)

theorem link_cd : Cd Way.affineLink B := by
  unfold Way.affineLink
  smooth_at [samples_cd, pullMat_cd]
  exact pow_ne_zero _ h.ne

theorem id_size (u) : size (a B • (pullMat B *ᵥ u)) = size u := by
  change mat (a B • (pullMat B *ᵥ u)) 1 1 = mat u 1 1
  rw [map_smul,
    mat_pullMat, ← pull, ← bil_single (a B • _), smul_bil, bil_pull, h.col_mul,
    bil_smul_left, bil_smul_right, bil_single, ← mul_assoc (B 1 1), ← sq,
    a, inv_mul_cancel_left₀ (pow_ne_zero _ h.ne)]

theorem up_size (u) : size (up B u) = size u + Real.log (B 1 1 ^ 2) / 2 := by
  rw [up, size_shift, h.id_size, size_body]
  ring

theorem up_body (u) : body (up B u) = a B • (pullMat B *ᵥ body u) := by
  rw [up, Reduced.body_shift, body, dBody_eq, h.id_size, size_body, one_smul, sub_add_cancel]

theorem exp_transport (u k) :
    Real.exp (2 * size (up B u)) • mat (a B • (pullMat B *ᵥ k)) =
      pull (Real.exp (2 * size u) • mat k) B := by
  rw [map_smul, mat_pullMat, ← pull, smul_smul, h.up_size,
    mul_add, mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.exp_add,
    Real.exp_log (sq_pos_of_ne_zero h.ne), a, mul_inv_cancel_right₀ (pow_ne_zero _ h.ne),
    smul_pull]

theorem up_decode (u) :
    Reduced.decode (up B u) = pull (Reduced.decode u) B := by
  rw [Reduced.decode, Reduced.decode, h.up_body, h.exp_transport]

theorem lift_link (u k) :
    lift (up B u) *ᵥ T *ᵥ k = a B • (pullMat B *ᵥ lift u *ᵥ k) := by
  rw [Reduced.lift_mulVec, Reduced.lift_mulVec, h.up_body, link_mv, dBody_eq,
    size_shift, h.id_size, size_dBody, zero_add, add_sub_cancel_right,
    mulVec_add, mulVec_smul, smul_add, smul_comm (2 * size k) (a B)]

theorem ddecode (u k) :
    fderiv ℝ Reduced.decode (up B u) (T *ᵥ k) =
      pull (fderiv ℝ Reduced.decode u k) B := by
  rw [Reduced.fderiv_decode, Reduced.fderiv_decode, h.lift_link, h.exp_transport]

variable {u : Ten ℝ} (hu : Reduced.Good u)

include hu

local notation "U" => up B u

theorem good : Reduced.Good U := by
  rw [← Reduced.sliced_decode, h.up_decode]
  refine ((Reduced.sliced_decode u).mpr hu).pull_of_zero h.det fun v hv => ?_
  simp only [mulVec, dotProduct]
  exact Finset.sum_eq_zero fun i _ => by
    by_cases e : i = 0
    · rw [e, hv, mul_zero]
    · rw [h.row i e, zero_mul]

/-- Relation of the two DeWitt geometries; in particular implies
preservation of TT pairing. -/
theorem step : Transition (body u) (lift u) U B T (a B) where
  good := h.good hu
  det := h.det
  pos := h.apos
  body := h.up_body u
  lift := ext_mulVec fun k => by
    rw [smul_mulVec, ← mulVec_mulVec, h.lift_link, mulVec_mulVec]

/-- Time normalization. This is where we use the row condition. -/
theorem weight :
    Reduced.den u = B 0 0 ^ 2 * (a B * Reduced.den U) := by
  rw [Reduced.den, Reduced.invG, ← bil_single (mat _)⁻¹,
    ← (h.step hu).principal,
    h.row_mul, bil_smul_left, bil_smul_right, bil_single, (h.good hu).goodA.2]
  ring

theorem bil_pull_up (ξ η) :
    bil (psym U) (Bᵀ *ᵥ ξ) (Bᵀ *ᵥ η) = B 0 0 ^ 2 * bil (psym u) ξ η := by
  refine mul_left_cancel₀ (h.step hu).weight_pos.ne' ?_
  rw [(h.step hu).principal, mul_left_comm, ← mul_assoc, ← h.weight hu, psym,
    smul_bil, mul_inv_cancel_left₀ hu.den_pos.ne']
  rfl

/-- Traction on the equation (before normalization to Einstein stress).
Also handles feeding the emission. -/
theorem lift_transfer (k) :
    Reduced.den U • (lift U *ᵥ (B 0 0 ^ 2 • (T *ᵥ k))) =
      pullMat B *ᵥ (Reduced.den u • (lift u *ᵥ k)) := by
  rw [mulVec_smul, h.lift_link, mulVec_smul, h.weight hu]
  module

theorem emit (ξ) :
    Reduced.emit U (Bᵀ *ᵥ ξ) = B 0 0 ^ 2 • (T *ᵥ Reduced.emit u ξ) := by
  refine mv_inj (Reduced.lift_det U) ?_
  refine smul_right_injective _ (h.good hu).den_pos.ne' ?_
  dsimp only
  rw [h.lift_transfer hu, Reduced.emit_lift hu, Reduced.emit_lift (h.good hu),
    mulVec_smul, pullMat_mulVec, mat_ten_of_isSymm, mul_vecMulVec,
    vecMulVec_mul, ← mulVec_transpose]
  exact transpose_vecMulVec ξ ξ

theorem residMap (r : ℝ) (k) :
    Reduced.residMap (r • B) u U *ᵥ k = (r * B 0 0)^2 • (T *ᵥ k) := by
  refine mv_inj (Reduced.lift_det U) ?_
  refine smul_right_injective _ (h.good hu).den_pos.ne' ?_
  dsimp only
  rw [Reduced.residMap, smul_mulVec, mulVec_smul, smul_smul,
    mul_div_cancel₀ _ (h.good hu).den_pos.ne', Matrix.mul_assoc, ← mulVec_mulVec,
    mv_inv (Reduced.lift_det _), ← mulVec_mulVec, ← mulVec_smul,
    pullMat_smul, smul_mulVec, mul_pow, mul_smul, mulVec_smul (lift U),
    smul_comm (Reduced.den U), h.lift_transfer hu]

theorem stress (r : ℝ) (t) :
    (normE U)⁻¹ *ᵥ (r^2 • (stressMat B *ᵥ t)) =
      (r * B 0 0)^2 • (T *ᵥ (normE u)⁻¹ *ᵥ t) := by
  apply mv_inj (h.good hu).normE_det
  rw [mv_inv (h.good hu).normE_det, mulVec_smul, mulVec_mulVec, (h.step hu).stress,
    smul_mulVec, mul_pow, mul_smul, smul_smul (B 0 0 ^ 2), ← h.weight hu, ← mulVec_mulVec,
    ← mulVec_smul _ (Reduced.den u), ← smul_mulVec (Reduced.den u), ← Reduced.normE,
    mv_inv hu.normE_det]

theorem lor (ξ k) : lorOK U (Bᵀ *ᵥ ξ) (cmul T k) ↔ lorOK u ξ k := by
  rw [(h.step hu).lor_iff, lorOK_parts_iff, Reduced.sC, mulVec_mulVec, mulVec_mulVec]

end BasisOK

public theorem affine_ok [Way.API] {g} (hg : Sliced g) :
    Cd Way.affineLink (Way.basisMatrix g) ∧
      (Way.affineLink (Way.basisMatrix g)).det ≠ 0 :=
  ⟨(basis_ok hg).link_cd, ((basis_ok hg).step (Reduced.good_encode hg)).nonsing
    (Reduced.lift_det _)⟩

/-! ## Chart change for the canonical equation -/

theorem pullS_zoom {r : ℝ} (hr : 0 < r) (B : M) (s) :
    pullS (r • B) 0 s = r • pullS B 0 s := by
  rw [pullS, pullS, transpose_smul, det_smul, Fintype.card_fin,
    mat_inv_real_smul, abs_mul, abs_of_pos (pow_pos hr _),
    Real.sqrt_mul (pow_pos hr _).le, show r^4 = (r^2)^2 by ring, Real.sqrt_sq (sq_nonneg _),
    smul_mulVec, smul_mulVec, smul_smul, sq, mul_right_comm _ _ r⁻¹,
    mul_inv_cancel_right₀ hr.ne', mul_smul, Prod.smul_mk, Prod.smul_mk]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  dsimp only
  rw [Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hz : (of fun a b => (0 : Hess X) a b k) = 0 := rfl
  rw [hz, add_zero, add_zero, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul, mul_comm r⁻¹, mul_smul, inv_smul_smul₀ hr.ne', smul_comm]

theorem no_stress [Reduced.ReducedAPI] {v : Fabric} {z} (g : Reduced.Good (v z)) (s σ t) :
    Reduced.form.resid (Reduced.params s σ t 0 z, j2 v z) =
      Reduced.form.resid (Reduced.params s σ 0 0 z, j2 v z) -
        (Reduced.normE (v z))⁻¹ *ᵥ t z := by
  have e : Reduced.params s σ t 0 z =
      Reduced.params s σ 0 0 z + Reduced.pulse 0 (t z) :=
    Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm
      (Prod.ext (zero_add _).symm (add_zero _).symm))
  rw [e, Reduced.resid_pulse g, map_zero, zero_sub, mulVec_neg, sub_eq_add_neg]
  rfl

section

variable (W : Way) (d : VField) (i : UnitID)

local notation "B" => W.basis i
local notation "T" => W.H i
local notation "S" => W.span i
local notation "b" => i.origin
local notation "r" => W.ζ i
local notation "m" => W.bank d
local notation "F" => W.blow i
local notation "up" => BasisOK.up (W.basis i)
local notation "e" => putAt i.origin
local notation "v₀" => W.base i.origin
local notation "v₁" => W.zoomBase i
local notation "s₀" => outS b d (Mint.calib m)
local notation "t₀" => lensStress e (Mint.baseStress m)

theorem blow_cd (z) : Cd (F) z := (W.cd_blow i).contDiffAt

theorem curvature (z) : hess (F) z = 0 := by
  have g : grad (F) = fun _ j k => (r • B) k j :=
    funext fun z => funext fun j => funext fun k =>
      (jacmat_apply _ _ _ _).symm.trans (congrArg (· k j) (Way.jacmat_blow ..))
  rw [hess_grad ((blow_cd W i z).of_le (by decide)), g]
  exact funext fun _ => pd_const _

def setting (z : X) := r • pullS B 0 (s₀ (F z))
def expn (z : X) := sigma (F z) + Real.log (r^2)
def desired (z : X) := r^2 • (stressMat B *ᵥ t₀ (F z))

local notation "s₁" => setting W d i
local notation "σ" => expn W i
local notation "t₁" => desired W d i

theorem sigma_cd (y) : Cd sigma y := by unfold sigma; smooth_at

theorem expn_cd (z) : Cd (σ) z :=
  ((sigma_cd _).comp z (blow_cd W i z)).add contDiffAt_const

theorem expn_grad : grad (σ) = r • grad (fun z => sigma (B *ᵥ z)) := by
  have h : σ = fun z => (sigma (W.event i) + Real.log (r^2)) +
      (r • (fun t => sigma (B *ᵥ t))) z := by
    funext z
    simp only [expn, sigma, Way.blow, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  exact funext fun _ => funext fun _ => (pd_const_add _).trans (pd_const_smul _)

/-- Compute the parameters, with conformal factor exp(σ).
Only grad σ matters here (Λ=0); the chosen additive constant in σ
ensures exact covariance of the physical metrics. -/
theorem params_eq (z) (hz : ‖z‖ ≤ 1) :
    W.zoomParam d i z = Reduced.params (s₁) (σ) (t₁) 0 z := by
  rw [Way.zoomParam, ite_eq_left hz, Way.zoomCoeff, Reduced.params, Reduced.params,
    expn_grad, j1_smul, zero_mul, zero_mul]
  refine Prod.ext (j1_smul ..).symm (Prod.ext rfl (Prod.ext ?_ (smul_zero _)))
  dsimp only [Prod.smul_snd, Prod.smul_fst]
  rw [desired, sq, smul_smul]

public theorem scale {z} (hz : ‖z‖ ≤ 1) :
    (W.zoomParam d i z).2.1.1 = grad (fun y => 2 * W.blow i y 0) z := by
  rw [params_eq W d i z hz]
  exact funext fun _ => pd_add_const _

/-- Packaging the chamber data and identities to use at a vertex i:
effective (in particular on the core throughout the tile),
eligible basis B and positive length r,
chamber laws on the tile.
For `On` below take z in the tile. The corresponding chamber point
is y, Cartesian point x. We write v₀ for chamber canonical variable
at raw, v₁ for zoom counterpart; T is the linear part in the change
between them, L for the change from exterior u to zoom increment.
S (span) is the chamber time difference across a zoom unit of time,
the source of our scaling in acceleration. -/
structure Resident : Prop where
  ok : BasisOK B
  pos : 0 < r
  eff : W.Effective d i
  laws (z : X) : ‖z‖ < 1 → HereLaws m b (F z)

theorem at_blow (g : W.Effective d i) {z} (hz : ‖z‖ < 1) :
    (m).Here b (F z) :=
  ⟨g.domain, (g.core z hz).trans (by norm_num)⟩

theorem slice (g : W.Effective d i) {z} (hz : ‖z‖ < 1) :
    Sliced (W.met b (F z)) :=
  g.domain.chamber _ _ (at_blow W d i g hz).radius

theorem resident [API] [Way.API] (g : W.Effective d i) : Resident W d i where
  ok := basis_ok (by simpa using slice W d i g (z := 0) (by simp))
  pos := sq_pos_of_pos g.w_pos
  eff := g
  laws _ hz := (at_blow W d i g hz).laws

structure On (z : X) : Prop extends Resident W d i where
  hz : ‖z‖ < 1

namespace On

variable {W d i} {z : V 4} (h : On W d i z)

local notation "y" => W.blow i z
local notation "x" => W.here i z
local notation "L" => W.link i z
local notation "P" => Mint.par m b y

include h

theorem near : ∀ᶠ z' in 𝓝 z, On W d i z' :=
  (continuous_norm.continuousAt.eventually (gt_mem_nhds h.hz)).mono
    fun _ hz => ⟨h.toResident, hz⟩

theorem bank : HereLaws m b y := h.laws z h.hz

theorem settings : Cd (s₀) y :=
  (canon_cd h.bank.par_cd).fst.fst

theorem params : Cd (W.zoomParam d i) z := by
  have hs : Cd (s₁) z := contDiffAt_const.fun_smul
    (pullS_cd contDiffAt_const contDiffAt_const (h.settings.comp z (blow_cd W i z)) h.ok.det)
  have ht : Cd (t₀) y := (canon_cd h.bank.par_cd).snd.snd.fst
  have hg := ht.comp z (blow_cd W i z)
  have hu : Cd (t₁) z := by
    unfold desired
    smooth_at
  refine (Reduced.params_cd ?_ ?_ hu 0).congr_of_eventuallyEq
    (h.near.mono fun _ k => params_eq _ _ _ _ k.hz.le)
  · exact hs
  · exact expn_cd W i z

theorem setting_eq : s₁ = Reduced.pullSettings (F) (s₀) := by
  funext l
  rw [Reduced.pullSettings, Way.jacmat_blow, curvature, pullS_zoom h.pos]
  rfl

/-- Nonlinear acceleration identity: `u` is any history in the good
domain for the chamber *canonical* equation. -/
theorem canonical [Reduced.ReducedAPI] {u v : Fabric}
    (hu : ContDiffAt ℝ 2 u y) (g : Reduced.Good (u y))
    (he : v =ᶠ[𝓝 z] up ∘ u ∘ F) :
    Reduced.form.resid (W.zoomParam d i z, j2 v z) =
      S^2 • (T *ᵥ Reduced.form.resid ((m).canon b y, j2 u y)) := by
  have hv := (((BasisOK.up_cd _).of_le (by decide)).comp z
    (hu.comp z ((blow_cd W i z).of_le (by decide)))).congr_of_eventuallyEq he
  have ev : v z = up (u y) := he.self_of_nhds
  have gv : Reduced.Good (v z) := ev.symm ▸ h.ok.good g
  have det : (jacmat (F) z).det ≠ 0 := by
    rw [Way.jacmat_blow, det_smul]
    exact mul_ne_zero (pow_ne_zero _ h.pos.ne') h.ok.det
  have hm : (fun l => mat (Reduced.phys (σ l) (v l))) =ᶠ[𝓝 z]
      Coord.pullback (F) (fun l => mat (Reduced.phys (sigma l) (u l))) := by
    filter_upwards [he] with l hl
    rw [hl, Reduced.mat_phys, Function.comp_apply, h.ok.up_decode, expn, Real.exp_add,
      Real.exp_log (sq_pos_of_pos h.pos), Coord.pullback, Reduced.mat_phys,
      Way.jacmat_blow, smul_pull, pull_smul, mul_smul]
    rfl
  have pull := Reduced.resid_pull ((blow_cd W i z).of_le (by decide)) det
    (h.settings.of_le (by decide)) (Eventually.of_forall (congrFun h.setting_eq))
    ((sigma_cd _).of_le (by decide)) hu g ((expn_cd W i z).of_le (by decide)) hv gv hm 0
  rw [show (m).canon b y = Reduced.params (s₀) sigma (t₀) 0 y from rfl,
    no_stress g, mulVec_sub, smul_sub, params_eq _ _ _ _ h.hz.le, no_stress gv,
    pull, ev, Way.jacmat_blow, h.ok.residMap g, desired, h.ok.stress g]
  rfl

/-! ## Base change and linearization -/

theorem raw : Reduced.Good (v₀ y) := h.bank.good

theorem base_eq : v₁ z = up (v₀ y) := by
  rw [Way.zoomBase, Way.zoomG, ite_eq_left h.hz.le]
  conv_rhs =>
    rw [← Reduced.encode_decode (up _), h.ok.up_decode, Way.base,
      Reduced.decode_encode_sliced (slice W d i h.eff h.hz)]

theorem good : Reduced.Good (v₁ z) := h.base_eq.symm ▸ h.ok.good h.raw

theorem base_cd₀ : Cd (v₀) y := h.bank.base_cd

theorem base_cd₁ : Cd (v₁) z :=
  ((BasisOK.up_cd _).comp z (h.base_cd₀.comp z (blow_cd W i z))).congr_of_eventuallyEq
    (h.near.mono fun _ k => k.base_eq)

omit h in
theorem vary_link {f : ℝ → G} {u v} (hf : Varies f u v) (A : N) (c : ℝ) :
    Varies (fun t => c • (A *ᵥ f t)) (c • (A *ᵥ u)) (c • (A *ᵥ v)) := by
  simpa only [zero_mulVec, zero_add] using ((Varies.const A).mv hf).const_smul c

omit h in
theorem vary_resid {q} {u v : Fabric} (hu : Cd u q) (hv : ContDiffAt ℝ 2 v q)
    (g : Reduced.Good (u q)) (p) :
    Varies (fun t => Reduced.form.resid (p, j2 (u + t • v) q))
      (Reduced.form.resid (p, j2 u q))
      ((Reduced.form.lin (p, j2 u q)).resid (j2 v q)) := by
  rw [Reduced.lin_resid (z := (p, j2 u q)) g]
  refine ((Varies.const _).prodMk ?_).map (Reduced.resid_diff g)
  exact (Varies.line _ _).congr (.of_forall fun t =>
    (j2_line (hu.of_le (by decide)) hv t).symm)

theorem load [Reduced.ReducedAPI] {u : Fabric} (hu : ContDiffAt ℝ 2 u y) :
    (W.zoomP d i z).resid (j2 (W.load i u) z) =
      W.acc i (fun t => (outP b W.g d t).resid (j2 u t)) z := by
  have cd₀ := hu.comp z ((blow_cd W i z).of_le (by decide))
  have cd₁ : ContDiffAt ℝ 2 (W.load i u) z := by unfold Way.load; smooth_at
  have l := vary_resid h.base_cd₁ cd₁ h.good (W.zoomParam d i z)
  have k := vary_link (vary_resid h.base_cd₀ hu h.raw ((m).canon b y)) (T) (S^2)
  refine l.unique (k.congr ?_)
  filter_upwards [(Varies.line _ (u y)).tendsto.eventually
    (Reduced.isOpen_good.eventually_mem h.raw)] with t gt
  refine (h.canonical ((h.base_cd₀.of_le (by decide)).add (hu.const_smul t)) gt ?_).symm
  filter_upwards [h.near] with q hq
  rw [Pi.add_apply, hq.base_eq, Function.comp_apply, Function.comp_apply,
    BasisOK.up_add, Pi.smul_apply, mulVec_smul]
  rfl

/-! ## Exterior to zoom -/

theorem point (k) :
    v₁ z + L *ᵥ k = up (encode (P).frame k) := by
  change _ = up (encode ((m).frame b y) k)
  rw [h.base_eq, h.bank.encode_core (h.eff.core z h.hz), BasisOK.up_add,
    Way.link, ← mulVec_mulVec]
  rfl

theorem full_good {k} (s : Sound P k) : Reduced.Good (v₁ z + L *ᵥ k) := by
  rw [h.point]; exact h.ok.good s.good

theorem link_cd : Cd (W.link i) z := by
  change Cd (fun t => T * (m).T b (F t)) z
  have := h.bank.T_cd.comp z (blow_cd W i z)
  smooth_at

omit h in
theorem here_cd (W : Way) (i z) : Cd (W.here i) z :=
  (put_cd _ _).comp z (blow_cd W i z)

theorem lift_cd {u : Fabric} (hu : Cd u x) : Cd (W.liftU i u) z := by
  have := hu.comp z (here_cd W i z)
  have := h.link_cd
  unfold Way.liftU
  smooth_at

theorem full_cd {u : Fabric} (hu : Cd u x) : Cd (W.fullU i u) z :=
  h.base_cd₁.add (h.lift_cd hu)

/-- Nonlinear acceleration identity directly on *exterior* inputs.
Here it is crucial that our exterior encoding and normalization were
chosen to make the matching affine on the vertex core. -/
theorem resid [Reduced.ReducedAPI] {u : Fabric} (hu : Cd u x) (s : Sound P (u x)) :
    Reduced.form.resid (W.zoomParam d i z, j2 (W.fullU i u) z) =
      S^2 • (L *ᵥ form.resid (P, j2 (u ∘ e) y)) := by
  have hu' : Cd (u ∘ e) y := hu.comp y (put_cd _ _)
  have hc := encode_cd h.bank.frame_cd hu' s.sliced
  have hv : via P ((u ∘ e) y) = ((m).T b y)⁻¹ := by
    change via P (u x) = _
    rw [via, h.bank.ratio_core (h.eff.core z h.hz) s, one_smul,
      show (P).frame = (m).frame b y from rfl, h.bank.link_core (h.eff.core z h.hz)]
  have hl : L * via P ((u ∘ e) y) = T := by
    rw [hv, show L = T * (m).T b y from rfl, Matrix.mul_assoc, mul_inv_mat h.bank.T_det,
      Matrix.mul_one]
  rw [change_frame h.bank.frame_cd hu' rfl s, mulVec_mulVec, hl]
  exact h.canonical (hc.of_le (by decide)) s.good (h.near.mono fun _ k => k.point _)

omit h in
theorem full_add (u k : Fabric) (t : ℝ) :
    W.fullU i (u + t • k) = W.fullU i u + t • W.liftU i k := by
  funext q
  simp only [Way.fullU, Way.liftU, Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_smul, add_assoc]

omit h in
theorem full_zero : W.fullU i 0 = v₁ := by
  funext q
  simp [Way.fullU, Way.liftU]

theorem dresid [Reduced.ReducedAPI] {u k : Fabric} (hu : Cd u x)
    (s : Sound P (u x)) (hk : Cd k x) :
    fderiv ℝ Reduced.form.resid (W.zoomParam d i z, j2 (W.fullU i u) z)
        (0, j2 (W.liftU i k) z) =
      S^2 • (L *ᵥ fderiv ℝ form.resid (P, j2 (u ∘ e) y) (0, j2 (k ∘ e) y)) := by
  have l := (Varies.const (W.zoomParam d i z)).prodMk
    (vary_j2_line (h.full_cd hu) (h.lift_cd hk))
  have c := (Varies.const (P)).prodMk
    (vary_j2_line (hu.comp y (put_cd _ _)) (hk.comp y (put_cd _ _)))
  refine (l.map (Reduced.resid_diff (h.full_good s))).unique
    ((vary_link (c.map (resid_diff s)) _ _).congr ?_)
  filter_upwards [c.fst.prodMk c.snd.fst.fst |>.tendsto.eventually
    (isOpen_sound.eventually_mem s)] with t gt
  rw [← full_add]
  exact (h.resid (hu.add (hk.const_smul t)) gt).symm

theorem raw_zero [Reduced.ReducedAPI] :
    Reduced.form.resid (W.zoomParam d i z, j2 (v₁) z) = 0 := by
  rw [← full_zero, h.resid (u := 0) contDiffAt_const h.bank.sound,
    show (0 : Fabric) ∘ e = 0 from rfl,
    j2_zero, h.bank.raw_resid, mulVec_zero, smul_zero]

theorem lc [Reduced.ReducedAPI] {u : Fabric} (hu : Cd u x) :
    (W.zoomP d i z).resid (j2 (W.liftU i u) z) =
      S^2 • (L *ᵥ ((m).localOp b y).resid (j2 (u ∘ e) y)) := by
  have sm := QForm.Smooth.form (smooth h.bank.sound) 1
  rw [Way.zoomP, Reduced.lin_resid (z := (_, j2 (v₁) z)) h.good, ← full_zero,
    h.dresid (u := 0) contDiffAt_const h.bank.sound hu,
    show (0 : Fabric) ∘ e = 0 from rfl, j2_zero, Mint.localOp, sm.lin_resid (z := (P, 0))]

theorem transport [Reduced.ReducedAPI] {φ : PhaseFn} (hφ : Cd φ x)
    {u : Fabric} (hu : Cd u x) :
    (W.zoomP d i z).transport (jCov (W.liftPhi i φ) z) (j1 (W.liftU i u) z) =
      S^2 • (L *ᵥ ((m).localOp b y).transport (jCov (φ ∘ e) y) (j1 (u ∘ e) y)) := by
  have hp : Cd (W.liftPhi i φ) z := hφ.comp z (here_cd W i z)
  have hv : (fun q => (W.liftPhi i φ q - W.liftPhi i φ z) • W.liftU i u q) =
      W.liftU i (fun t => (φ t - φ x) • u t) :=
    funext fun _ => (mulVec_smul ..).symm
  rw [transport_eq _ hp (h.lift_cd hu), hv,
    transport_eq _ (hφ.comp y (put_cd _ _)) (hu.comp y (put_cd _ _))]
  exact h.lc ((hφ.sub contDiffAt_const).smul hu)

omit h in
theorem phase {φ : PhaseFn} (hφ : Cd φ y) :
    grad (φ ∘ F) z = r • (Bᵀ *ᵥ grad φ y) := by
  rw [grad_comp (blow_cd W i z) hφ, Way.jacmat_blow, transpose_smul, smul_mulVec]

theorem lor_phase {φ : PhaseFn} (hφ : Cd φ y) (k) :
    lorOK (v₁ z) (grad (φ ∘ F) z) (cmul (T) k) ↔ lorOK (v₀ y) (grad φ y) k := by
  rw [h.base_eq, phase hφ, ← h.ok.lor h.raw, Way.H]
  simp only [lorOK_parts_iff, Reduced.sC_smul, smul_mulVec, smul_eq_zero, h.pos.ne', false_or]

theorem chamber {k} (s : Sound P k) {φ ψ : PhaseFn} (hφ : Cd φ y) (hψ : Cd ψ y) :
    bil (Reduced.psym (v₁ z + L *ᵥ k)) (grad (φ ∘ F) z) (grad (ψ ∘ F) z) =
      S^2 * bil (Reduced.psym (encode (P).frame k)) (grad φ y) (grad ψ y) := by
  rw [h.point, phase hφ, phase hψ, bil_smul_left, bil_smul_right, h.ok.bil_pull_up s.good, Way.span]
  ring

omit h in
public theorem chamber_symbol [API] [Way.API] (g : W.Effective d i) (hz : ‖z‖ < 1)
    {k} (s : Sound P k) {φ : PhaseFn} (hφ : Cd φ y) :
    Way.zoomEik (v₁ z + L *ᵥ k, grad (φ ∘ F) z) =
      S^2 * symb (Reduced.psym (encode ((m).frame b y) k)) (grad φ y) := by
  rw [Way.zoomEik, symb_bil, symb_bil]
  exact chamber ⟨resident _ _ _ g, hz⟩ s hφ hφ

theorem principal {k} (s : Sound P k) {φ ψ : PhaseFn} (hφ : Cd φ x) (hψ : Cd ψ x) :
    bil (Reduced.psym (v₁ z + L *ᵥ k))
        (grad (W.liftPhi i φ) z) (grad (W.liftPhi i ψ) z) =
      S^2 * bil (qform.a (P, k)) (grad (φ ∘ e) y) (grad (ψ ∘ e) y) := by
  change bil _ (grad ((φ ∘ e) ∘ F) z) (grad ((ψ ∘ e) ∘ F) z) =
    S^2 * bil (ratio P k • Reduced.psym (encode (P).frame k)) _ _
  rw [h.bank.ratio_core (h.eff.core z h.hz) s, one_smul]
  exact h.chamber s (hφ.comp y (put_cd _ _)) (hψ.comp y (put_cd _ _))

theorem symbol {k} (s : Sound P k) {φ : PhaseFn} (hφ : Cd φ x) :
    symb (Reduced.psym (v₁ z + L *ᵥ k)) (grad (W.liftPhi i φ) z) =
      S^2 * symb (qform.a (P, k)) (grad (φ ∘ e) y) := by
  rw [symb_bil, symb_bil, h.principal s hφ hφ]

theorem drift {φ : PhaseFn} (hφ : Cd φ x) (k : G) :
    symb (fderiv ℝ Reduced.psym (v₁ z) (L *ᵥ k)) (grad (W.liftPhi i φ) z) =
      S^2 * symb (fderiv ℝ qform.a (P, 0) (0, k)) (grad (φ ∘ e) y) := by
  have sm : Cd Reduced.psym (v₁ z) := Reduced.psym_cd contDiffAt_id h.good
  have l := (Varies.line _ (L *ᵥ k)).map (sm.differentiableAt (by decide))
  have v := (Varies.const (P)).prodMk (Varies.line 0 k)
  have c := v.map ((smooth h.bank.sound).1.differentiableAt (by decide))
  refine (vary_symb l _).unique (((vary_symb c _).const_mul _).congr ?_)
  filter_upwards [v.tendsto.eventually (isOpen_sound.eventually_mem h.bank.sound)] with t ht
  simpa only [zero_add, mulVec_smul] using (h.symbol ht hφ).symm

/-! ## Modulated equations -/

variable {p θ : ℝ} {u k : Fabric} {φ ψ : V 4 → ℝ} {v w : V 4 × ℝ → Ten ℝ}

local notation "j" => Mint.args m b p u φ v 0 0 (y, θ)
local notation "J" => W.zoomArgs d i p u φ v (z, θ)
local notation "ez" => (W.fullU i u z, grad (W.liftPhi i φ) z)

theorem diff (s : (m).Open b p u v y θ) :
    DifferentiableAt ℝ Reduced.qform.Del (J) ∧ DifferentiableAt ℝ Way.zoomEik ez := by
  have g : Reduced.Good (W.fullU i u z) := h.full_good s.1
  have g' : Reduced.Good (W.fullU i u z + p • W.liftV i v (z, θ)) := by
    have t := h.full_good s.2
    rw [mulVec_add, mulVec_smul, ← add_assoc] at t
    exact t
  have c : Cd Way.zoomEik ez :=
    cd_symb (Reduced.psym_cd contDiffAt_fst g) contDiffAt_snd
  have a := Reduced.qform.cd_Del p (J).1.2 (J).2.1 (J).2.2
    (Reduced.qform_smooth g) (Reduced.qform_smooth g')
  exact ⟨a.differentiableAt (by decide), c.differentiableAt (by decide)⟩

omit h in
theorem phi_cd (hφ : Cd φ x) : Cd (W.liftPhi i φ) z :=
  hφ.comp z (here_cd W i z)

theorem v_cd (hv : Cd v (x, θ)) : Cd (W.liftV i v) (z, θ) := by
  have := here_cd W i z
  have := h.link_cd
  unfold Way.liftV
  smooth_at

theorem eik (g : Regular u φ v 0 x θ) (s : (m).Open b p u v y θ) :
    Way.zoomEik ez = S^2 * Eik (j) := by
  change _ = S^2 * symb (qform.a ((m).param b 0 0 y, u x)) _
  rw [Mint.a_param]
  exact h.symbol s.1 g.φ_cd

variable [Reduced.ReducedAPI] [API]

/-- Match even the deleted residual from exact match of the nonlinear
residual and eikonal, first at nonzero wavelength. -/
theorem del_ne (g : Regular u φ v 0 x θ) (s : (m).Open b p u v y θ) (hp : p ≠ 0) :
    Reduced.qform.Del (J) = S^2 • (L *ᵥ qform.Del (j)) := by
  have hv := h.v_cd g.v_cd
  have cd := sample_cd hp g.u_cd g.φ_cd g.v_cd
  have A : sample p (W.fullU i u) (W.liftPhi i φ) (W.liftV i v) z θ =
      W.fullU i (sample p u φ v x θ) := by
    rw [sample, sample, full_add]
    rfl
  have l := restored (m) b y hp g 0
  dsimp only at l
  rw [l, Mint.param_zero, Way.zoomArgs,
    del_eq _ _ hp (h.full_cd g.u_cd) (phi_cd g.φ_cd) hv, Reduced.qform_one, A,
    h.resid cd (by rw [sample_self hp]; exact s.2),
    (angles_mv (L) (g.v_cd.of_le (by decide)) (hv.of_le (by decide)) (fun _ => rfl)).2,
    mulVec_add, mulVec_smul, smul_add]
  rw [smul_smul, mul_left_comm (S^2), ← h.eik g s]
  rfl

theorem del (g : Regular u φ v 0 x θ) (s : (m).Open b p u v y θ) :
    Reduced.qform.Del (J) = S^2 • (L *ᵥ qform.Del (j)) := by
  have a : ContinuousAt (fun t => W.zoomArgs d i t u φ v (z, θ)) p :=
    (continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const
  have c := (L).mulVecLin.toContinuousLinearMap.continuous
  have l : ContinuousAt (fun t => Reduced.qform.Del (W.zoomArgs d i t u φ v (z, θ))) p :=
    (h.diff (φ := φ) s).1.continuousAt.tendsto.comp a.tendsto
  have k : ContinuousAt (fun t => S^2 •
      (L *ᵥ qform.Del ((m).args b t u φ v 0 0 (y, θ)))) p :=
    (show ContinuousAt (fun _ => S^2) p from continuousAt_const).smul
      (c.continuousAt.comp (del_cont s φ 0 0))
  exact through_zero l k ((open_wavelength s).mono fun _ t => h.del_ne g t)

theorem dmodulated (g : Regular u φ v 0 x θ) (s : (m).Open b p u v y θ)
    (f : Regular k ψ w 0 x θ) :
    let dj := dargs b k ψ w 0 0 (y, θ)
    Reduced.qform.dDel (J) (W.incArgs i k ψ w (z, θ)) = S^2 • (L *ᵥ qform.dDel (j) dj) ∧
      Way.zoomDEik ez (W.liftU i k z, grad (W.liftPhi i ψ) z) = S^2 * dEik (j) dj := by
  have c := vary_args (m) b y p g f 0 0 (by simp [dp_zero])
  simp only [smul_zero, add_zero] at c
  have gc := regular_line g f
  simp only [smul_zero, add_zero] at gc
  have l : Varies
      (fun t => W.zoomArgs d i p (u + t • k) (φ + t • ψ) (v + t • w) (z, θ))
      (J) (W.incArgs i k ψ w (z, θ)) := by
    simp only [Way.zoomArgs, Way.incArgs, full_add]
    refine ((Varies.const _).prodMk ((Varies.const _).prodMk
      (vary_j2_line (h.full_cd g.u_cd) (h.lift_cd f.u_cd)))).prodMk (Varies.prodMk ?_ ?_)
    · exact (Varies.line _ _).congr (.of_forall fun t =>
        (jCov_line (phi_cd g.φ_cd) (phi_cd f.φ_cd) t).symm)
    · have eq (t : ℝ) : W.liftV i (v + t • w) = W.liftV i v + t • W.liftV i w := by
        funext q
        simp only [Way.liftV, Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_smul]
      simp only [eq]
      exact (Varies.line _ _).congr (.of_forall fun t =>
        (jFast_line (h.v_cd g.v_cd) (h.v_cd f.v_cd) t).symm)
  have le := l.fst.snd.snd.fst.fst.prodMk l.snd.fst.fst
  have hz := h.diff (φ := φ) s
  have hc := diff_args s φ 0 0
  constructor
  · refine (l.map hz.1).unique ((vary_link (c.map hc.1) (L) (S^2)).congr ?_)
    exact (open_line s k w).mono fun t a => (h.del (gc t) a).symm
  · refine (le.map hz.2).unique (((c.map hc.2).const_mul (S^2)).congr ?_)
    exact (open_line s k w).mono fun t a => (h.eik (gc t) a).symm

/-! ## Provider -/

theorem laws : W.ZoomLaws d i z where
  at_blow := at_blow W d i h.eff h.hz
  H_det := (h.ok.step h.raw).nonsing (Reduced.lift_det _)
  link_det := by
    rw [Way.link, det_mul]
    exact mul_ne_zero ((h.ok.step h.raw).nonsing (Reduced.lift_det _)) h.bank.T_det
  here_cd := here_cd W i z
  link_cd := h.link_cd
  zoomParam_cd := h.params
  good := h.good
  raw_resid := h.raw_zero
  decode k := by rw [h.base_eq]; exact h.ok.ddecode _ k
  emit ξ := by rw [h.base_eq]; exact h.ok.emit h.raw ξ
  pairTT a c := by rw [h.base_eq]; exact (h.ok.step h.raw).pair a c
  lorOK_basis ξ a := by rw [h.base_eq]; exact h.ok.lor h.raw ξ a
  lorOK_phase := h.lor_phase
  load := h.load
  fullU_good := h.full_good
  resid := h.resid
  dresid := h.dresid
  baseLin hu := by
    rw [h.lc hu, Way.liftR, Way.liftU, Way.here, h.bank.baseLin_zero hu]
  transport := h.transport
  bil g f := by simpa only [mulVec_zero, add_zero] using h.principal h.bank.sound g f
  drift := h.drift
  modulated g s := ⟨h.del g s, h.eik g s⟩
  dmodulated g s := fun f => h.dmodulated g s f

end On

end

public theorem makeZoom [API] [Way.API] [Reduced.ReducedAPI] : ZoomAPI where
  laws g _ hz := On.laws ⟨resident _ _ _ g, hz⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Bank.Build.Inflate.makeZoom

end Inflate

namespace Narrow
open SmoothBranching.Extensions

open Ultra

/-! ## Compactness -/

theorem limited {y : Hy X} {R : ℝ} (hy : Ev (‖y‖ ≤ R)) : ∃ z, Tendsto @y uf (𝓝 z) := by
  obtain ⟨z, _, hz⟩ := near_of_isCompact (isCompact_closedBall (0 : X) R) (x := y)
    (hy.mono fun h => by simpa using h)
  exact ⟨z, hz⟩

public theorem bool_fixed (b : Hy Bool) : ∃ c : Bool, Ev (b = c) := by
  rcases ev_or.mp (show Ev (b = true ∨ b = false) by exact .of_forall (by simp))
    with h | h <;> exact ⟨_, h⟩

def step (p : ℕ) : X := tx (shift p) 0

theorem center {p : ℕ} (hp : 0 < p) (y : X) (hy : rad (sp y) ≤ 0.139) :
    ∃ j : ℤ, ‖y + j • step p‖ ≤ max (shift p) 0.139 ∧
      rad (sp (y + j • step p)) ≤ 0.139 := by
  obtain ⟨j, ⟨l, r⟩, -⟩ := existsUnique_add_zsmul_mem_Ico
    (shift_pos (Int.natCast_pos.mpr hp)) (y 0) 0
  rw [zero_add] at r
  refine ⟨j, ?_⟩
  have e : y + j • step p = tx (y 0 + j • shift p) (sp y) := by
    funext i
    cases i using Fin.cases <;> simp [step, sp]
  rw [e, sp_tx, norm_tx, Real.norm_of_nonneg l]
  exact ⟨max_le_max r.le ((norm_le_rad _).trans hy), hy⟩

-- Every chamber point has a shadow, after rephasing.

theorem view {p : ℕ} (hp : 0 < p) {y : Hy X} (hy : Ev (rad (sp y) ≤ 0.139)) :
    ∃ (j : Hy ℤ) (Y : Hy X) (z : X), Ev (Y = y + j • step p) ∧
      rad (sp z) ≤ 0.139 ∧ Tendsto @Y uf (𝓝 z) := by
  obtain ⟨j, hj⟩ := ev_exists.mp (hy.mono (center hp _))
  let Y : Hy X := y + j • step p
  obtain ⟨z, hz⟩ := limited (y := Y) (ev_and.mp hj).1
  exact ⟨j, Y, z, .of_forall rfl,
    (isClosed_le (continuous_rad.comp continuous_sp) continuous_const).mem_of_tendsto
      hz (ev_and.mp hj).2,
    hz⟩

/-! ## Smaller than focus width -/

/-- Re-evaluate the zoom equation data from zoomed samples of the
canonical chamber parameter. -/
@[expose] public def refract (B : M) (r : ℝ) (p : X → Reduced.Param) (z : X) : Reduced.Param :=
  (j1 (fun x => pullS B 0 (p x).1.1) z,
    j1 (grad (fun x => sigma (B *ᵥ x))) z,
    r • (stressMat B *ᵥ (p z).2.2.1),
    0)

public theorem refract_congr (B r) {p q : X → Reduced.Param} {z} (h : p =ᶠ[𝓝 z] q) :
    refract B r p z = refract B r q z := by
  rw [refract, refract, h.self_of_nhds]
  refine Prod.ext ?_ rfl
  dsimp only
  exact j1_congr (h.mono fun _ e => by dsimp only; rw [e])

public theorem zoomCoeff (W : Way) d i :
    W.zoomCoeff d i = refract (W.basis i) (W.ζ i) ((W.bank d).canon i.origin ∘ W.blow i) :=
  funext fun _ => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (zero_mul _)))

theorem tc_mv {B : UIdx → M} {A} (h : Tendsto B uf (𝓝 A)) {z : X} {k : ℕ∞ω} :
    TendsCAt k uf (fun n x => B n *ᵥ x) (fun x => A *ᵥ x) z :=
  ((tendsCAt_const h).prodMk tendsCAt_id).post
    (contDiffAt_fst.matrix_mulVec contDiffAt_snd)

theorem tc_refract {B : UIdx → M} {A} (h : Tendsto B uf (𝓝 A)) (hd : A.det ≠ 0)
    {r : UIdx → ℝ} {a} (hr : Tendsto r uf (𝓝 a))
    {k : ℕ} {z} {p : UIdx → X → Reduced.Param} {q} (hp : TendsCAt (k+1) uf p q z) :
    TendsCAt k uf (fun n => refract (B n) (r n) (p n)) (refract A a q) z := by
  have hg : TendsCAt (k+1+1) uf (fun n x => sigma (B n *ᵥ x)) (fun x => sigma (A *ᵥ x)) z :=
    (tc_mv h).post (by unfold sigma; smooth_at)
  have hs := ((tendsCAt_const h).prodMk hp.fst.fst).post
    (pullS_cd contDiffAt_fst (contDiffAt_const (c := 0)) contDiffAt_snd hd)
  have ht := ((tendsCAt_const h).prodMk hp.snd.snd.fst).post
    ((stressMat_cd (x := (A, (q z).2.2.1)) contDiffAt_fst hd).matrix_mulVec contDiffAt_snd)
  exact (tendsCAt_j1 hs).prodMk ((tendsCAt_j1 (tendsCAt_j1 hg).snd).prodMk
    (((tendsCAt_const hr).smul (ht.of_le (by simp))).prodMk tendsCAt_fixed))

/-- Preparing a finitary warranty at fixed k. Near a standard raw
metric, with standard echo period. -/
structure Scene (k p : ℕ) (m : Mint) (W : Hy Way) (d : Hy VField) : Prop where
  positive : 0 < p
  slice (b y) : rad (sp y) ≤ 0.139 → Sliced (gout b m.g y)
  g_near : TendsCOn (k+1+2) uf (fun [UIdx] => W.g) m.g {0}ᶜ
  d_near : TendsCOn (k+1+2) uf @d m.d {0}ᶜ
  echo : Ev ((W.bank d).Echo p)
  smooth : Ev (IsCd ∞ W.g ∧ IsCd ∞ d)

namespace Scene

variable {k p : ℕ} {m : Mint} {W : Hy Way} {d : Hy VField}
variable (h : Scene k p m W d)

include h

theorem canon {y : X} (hy : rad (sp y) ≤ 0.139) (b) :
    TendsCAt (k+1) uf (fun [UIdx] => (W.bank d).canon b) (m.canon b) y := by
  have hx := putAt_ne b y
  have hs := met_det_of_sliced (h.slice b y hy)
  have hd := (h.d_near _ hx).of_le (add_le_add_right (by decide : (1 : ℕ∞ω) ≤ 2) _)
  have hg := h.g_near _ hx
  have hg' := tendsCAt_gau hx hs hd (by rw [add_assoc (k+1 : ℕ∞ω)]; exact hg)
  exact tendsCAt_outParam (WithTop.coe_le_coe.mpr le_top) hd hg'.neg (tendsCAt_grav hx hs hg)

theorem metric (b : Bool) {y Y : Hy X} {z : X} {j : Hy ℤ}
    (e : Ev (Y = y + j • step p)) (g : Tendsto @Y uf (𝓝 z)) :
    Tendsto (fun [UIdx] => gout b W.g y) uf (𝓝 (gout b m.g z)) := by
  refine ((tendsCAt_gout ?_ (h.g_near _ (putAt_ne b z))).tendsto_apply g).congr' ?_
  · exact WithTop.coe_le_coe.mpr le_top
  filter_upwards [e, h.echo] with i e a
  have l : Function.Periodic (gout b W.g) (step p) := gout_echo b a.g_echo
  exact e ▸ l.zsmul j y

omit h in
theorem bound {f : UIdx → ℝ} {x} (g : Tendsto f uf (𝓝 x))
    {A : Hy ℝ} (a : Tendsto @A uf atTop) : ∀ᶠ i in uf, f i ≤ @A i :=
  ((g.eventually (ge_mem_nhds (lt_add_one x))).and (a.eventually (eventually_ge_atTop _))).mono
    fun _ hy => le_trans hy.1 hy.2

theorem chamber {A : Hy ℝ} (a : Tendsto @A uf atTop) :
    Ev (∀ b y, rad (sp y) ≤ 0.139 →
      Cd (outP b W.g d) y ∧ jnorm k (outP b W.g d) y ≤ A) := by
  refine ev_forall.mpr fun c => ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨b, eb⟩ := bool_fixed c
  obtain ⟨j, Y, z, e, hz, g⟩ := view h.positive hy
  have hs := h.slice b z hz
  have slice := (h.metric b e g).eventually_sliced hs (.of_forall fun _ => gout_symm ..)
  have hx := putAt_ne b z
  have tc := tendsCAt_outP (k := (k+1 : ℕ∞ω))
    (by exact_mod_cast le_top (α := ℕ∞) (a := k + 1)) hs
    (h.g_near _ hx) ((h.d_near _ hx).of_le (add_le_add_right (by decide) _))
  have cost := bound ((tc.tendsto_jnorm (k := k) (by simp)).comp (tendsto_id.prodMk g)) a
  filter_upwards [eb, e, slice, cost, h.echo, h.smooth] with i eb e hs hc he hd
  rw [eb]
  refine ⟨contDiffAt_outP le_rfl hs (hd.1.contDiffAt (putAt_ne b y))
    (hd.2.contDiffAt (putAt_ne b y)), ?_⟩
  have l : Function.Periodic (outP b W.g d) (step p) := outP_echo b he.g_echo he.d_echo
  change jnorm k (outP b W.g d) Y ≤ A at hc
  rw [e, ← jnorm_comp_add_right, funext (l.zsmul j)] at hc
  exact hc

-- Basis from event, then chamber parameter samples used at zoom
-- points, after translating the event to a bounded time. The
-- contractions limit to a constant map. Result: Cᵏ convergence
-- for zoomCoeff (the zoom equation parameters *divided* by length,
-- on the interior).

theorem zoom [API] [Way.API] {i : Hy UnitID}
    (hy : Ev (rad (sp (W.event i)) ≤ 0.139))
    (r : Tendsto (fun [UIdx] => W.ζ i) uf (𝓝 0)) :
    (∃ a, Tendsto (fun [UIdx] => ‖W.basis i‖ + ‖(W.basis i)⁻¹‖) uf (𝓝 a)) ∧
      ∃ q, ∀ x, TendsCAt k uf (fun [UIdx] => W.zoomCoeff d i) q x := by
  obtain ⟨b, eb⟩ := bool_fixed i.origin
  obtain ⟨j, Y, z, e, hz, g⟩ := view h.positive hy
  let B := Way.basisMatrix (gout b m.g z)
  have hs := h.slice b z hz
  have hd : B.det ≠ 0 := Way.basisMatrix_det hs
  have bt : Tendsto (fun [UIdx] => W.basis i) uf (𝓝 B) := by
    refine (Way.basisMatrix_cd hs).continuousAt.tendsto.comp ?_
    refine (h.metric b e g).congr' ?_
    filter_upwards [eb] with n en
    rw [en]; rfl
  refine ⟨⟨_, bt.norm.add (((continuousAt_id.matrix_inv hd).tendsto.comp bt).norm)⟩, ?_⟩
  refine ⟨refract B 0 (fun _ => m.canon b z), fun x => ?_⟩
  simp only [zoomCoeff]
  apply tc_refract bt hd r
  have f := (tendsCAt_const (n := (k+1 : ℕ∞ω)) (x := x) g).add
    ((tendsCAt_const r).smul (tc_mv bt))
  simp only [zero_smul, add_zero] at f
  refine (f.andThen (h.canon hz b)).congr ?_ .rfl
  have ep : Ev (∀ v, (W.bank d).canon b (Y + W.ζ i • (W.basis i *ᵥ v)) =
      (W.bank d).canon i.origin (W.blow i v)) := by
    filter_upwards [eb, e, h.echo] with n eb e a v
    have l : Function.Periodic ((W.bank d).canon b) (step p) :=
      fun y => congrArg Param.canon (a.echoes.par b y)
    rw [eb, e, add_right_comm, l.zsmul j, Way.blow]
  exact (tendsto_fst.eventually ep).mono fun _ hv => hv _

-- Issue the narrowness warranty. ZoomParam really is tiny even
-- paying for a width; length is width².

theorem warranty [API] [Way.API] (n : ℕ)
    (loc : ∀ i : Hy UnitID, Ev (W.has i) →
      Ev (rad (sp (W.event i)) ≤ 0.10 ∧ 0 < W.w i) ∧ W.w i ≺ 1) :
    Ev (W.TinyWarranty d n k) := by
  refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
  obtain ⟨g, w⟩ := loc i hi
  have wt : Tendsto (fun [UIdx] => W.w i) uf (𝓝 0) := near_zero_iff.mpr w
  have r : Tendsto (fun [UIdx] => W.ζ i) uf (𝓝 0) := by simpa [Way.ζ] using wt.pow 2
  obtain ⟨⟨_, basis⟩, q, tc⟩ := h.zoom (g.mono fun t => t.1.trans (by norm_num)) r
  have c : 0 < 1 / (n+1 : ℝ) := by positivity
  refine ev_and.mpr ⟨(ev_and.mp g).2, ev_and.mpr ⟨?_, ?_⟩⟩
  · obtain ⟨a, inf, tol⟩ := overspill (fun j => W.w i * (j : ℝ)^k ≤ 1 / (n+1 : ℝ))
      (fun j => (wt.mul_const _).eventually (ge_mem_nhds (by simpa using c)))
    have a' : Tendsto (fun [UIdx] => (a : ℝ)) uf atTop :=
      tendsto_natCast_atTop_atTop.comp inf
    filter_upwards [a'.eventually (eventually_ge_atTop 1), tol, bound basis a', h.chamber a']
      with _ one tol co op using ⟨a, one, tol, co, op⟩
  · refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    obtain ⟨x, hx⟩ := limited (hz.mono fun t => t.le)
    have ht := tendsto_id.prodMk hx
    have hd := ht.eventually ((tc x).eventually_contDiffAt le_rfl (by simp))
    have cost := wt.mul (((tc x).tendsto_jnorm le_rfl).comp ht)
    rw [zero_mul] at cost
    filter_upwards [g, hz, hd, cost.eventually (ge_mem_nhds c)] with _ g hz hd cost
    have e : W.zoomParam d i =ᶠ[𝓝 z] W.ζ i • W.zoomCoeff d i :=
      (continuous_norm.continuousAt.eventually (ge_mem_nhds hz)).mono fun _ hy => ite_eq_left hy
    change ContDiffAt ℝ k (W.zoomCoeff d i) z at hd
    rw [jnorm_congr e, jnorm_const_smul _ hd, Way.ζ, Real.norm_of_nonneg (sq_nonneg _),
      sq, mul_assoc, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left cost g.2.le

end Scene

/-! ## Readout

Interpreting a warranty whose k and n have become infinite (this
time without assuming the raw geometry approaches a good standard
limit).
-/

theorem saving {n : Hy ℕ} (hn : ∀ m : ℕ, Ev (m ≤ n)) {x y : Hy ℝ}
    (h : Ev (0 ≤ x ∧ 0 < y ∧ x ≤ y / (n+1 : ℝ))) : x ≺ y := by
  rintro ⟨C, c, g⟩
  obtain ⟨m, hm⟩ := exists_nat_gt C
  obtain ⟨i, ⟨⟨hx, hy, h⟩, g⟩, l⟩ := ((h.and g).and (hn m)).exists
  rw [abs_of_pos hy, abs_of_nonneg hx] at g
  have cn : C < (n+1 : ℝ) :=
    hm.trans ((Nat.cast_le.mpr l).trans_lt (lt_add_one _))
  exact not_lt_of_ge g ((mul_le_mul_of_nonneg_left h c.le).trans_lt
    (by rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm y]; gcongr))

theorem readback {n k : Hy ℕ} (hn : ∀ m : ℕ, Ev (m ≤ n)) (hk : ∀ m : ℕ, Ev (m ≤ k))
    {W : Hy Way} {d : Hy VField} (h : Ev (W.TinyWarranty d n k)) :
    Way.Tiny W d where
  price i hi := by
    obtain ⟨hw, ha⟩ := ev_and.mp (ev_imp.mp (ev_forall.mp h i) hi)
    obtain ⟨A, a⟩ := ev_exists.mp (ev_and.mp ha).1
    refine ⟨A, (ev_and.mp a).1, fun m => saving hn ?_, ?_, fun b y hy => ?_⟩
    · filter_upwards [a, hw, hk m] with _ a w l
      exact ⟨mul_nonneg w.le (pow_nonneg (zero_le_one.trans a.1) _), one_pos,
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a.1 l) w.le).trans a.2.1⟩
    · exact .of_le (.of_forall (add_nonneg (norm_nonneg _) (norm_nonneg _)))
        (a.mono fun z => z.2.2.1)
    · have e : Ev (Cd (outP b W.g d) y ∧ jnorm k (outP b W.g d) y ≤ A) := by
        filter_upwards [a, hy] with _ a hy using a.2.2.2 _ _ hy
      refine ⟨fun m => ⟨e.mono fun z => z.1.of_le (WithTop.coe_le_coe.mpr le_top),
        Budget.bound_base.mpr (.of_le (.of_forall (jnorm_nonneg ..)) ?_)⟩,
        fun _ => (ev_and.mp e).1⟩
      filter_upwards [e, hk m] with _ e l using (jnorm_mono l).trans e.2
  small i hi z hz m := saving hn (by
    filter_upwards [h, hi, hz, hk m] with _ h hi hz l
    exact ⟨jnorm_nonneg .., (h _ hi).1, (jnorm_mono l).trans ((h _ hi).2.2 _ hz)⟩)

public theorem makeTiny [API] [Way.API] : TinyAPI where
  warranty n k p hp g hg _ slice d hd W t ng nt eg et loc := by
    have e : (k+1+2 : ℕ∞ω) = ((k+3 : ℕ) : ℕ∞ω) := by norm_num [add_assoc]
    refine Scene.warranty (p := p) (m := ⟨g, d⟩) ⟨hp, slice, ?_, ?_, ?_, ?_⟩ n loc
    · rw [e]; exact of_cdGauge_tendsto hg ng
    · rw [e]; exact of_cdGauge_tendsto hd nt
    · filter_upwards [eg, et] with _ a b using ⟨a.1, b.1⟩
    · filter_upwards [eg, et] with _ a b using ⟨a.2, b.2⟩
  tiny := readback

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Bank.Build.Narrow.makeTiny

end Narrow

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.Build
