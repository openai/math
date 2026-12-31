module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Reply
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Canvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Halo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# A response to the auxiliary stress problem

We prescribe the stress up to symmetrized gradient of a covector, *before*
trace reversal. Thus the conservation constraint has scalar wave principal
part. The two nontrivial tests are variations with respect to the coframe.
To see the WKB cancellation including the connection term, we compute with
stress in internal indices.

Also starts model-making: canvas extension and its backward ray readings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix VRing

open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD

open _root_.Filter CEFE.Wave _root_.Matrix

namespace Auxiliary
open scoped TangentTactic

local notation "M" => Mat 4 4
local notation "W" => V 4
local notation "η" => eta 4

def J (m : M) : M →L[ℝ] Current :=
  Lin.cl (f := fun s => current m (reverseTr (metric m) s))
    ⟨fun a b => by rw [reverseTr_add, current_add],
      fun r a => by rw [reverseTr_smul, current_smul]⟩

def gradient : Frm W →L[ℝ] M :=
  Lin.cl (f := fun d => legsMat d + (legsMat d)ᵀ)
    (by apply Lin.mk; intros; vring)

-- Lift from spacetime covectors to internal vectors, and inverse.

def G (m : M) := η * m⁻¹ᵀ
def H (m : M) := mᵀ * η

variable {m : M}

lemma G_H (hm : TimeFrame m) : G m * H m = 1 := by
  rw [G, H, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ η, ← transpose_mul,
    mat_mul_inv hm.det, transpose_one, one_mul, eta_mul_eta]

lemma H_G (hm : TimeFrame m) : H m * G m = 1 := mul_eq_one_comm.mp (G_H hm)

lemma inv_metric' (m) : (metric m)⁻¹ = m⁻¹ * G m := by
  rw [inv_metric,pull,transpose_transpose, Matrix.mul_assoc,G]

lemma symm_metric (m) : (metric m).IsSymm := (isSymm_eta _).pull _

lemma cd_J (hm : TimeFrame m) : ContDiffAt ℝ ∞ J m := by
  refine ContDiffOn.contDiffAt ?_ hm.eventually
  refine contDiffOn_clm_apply.mpr fun s x hx => ?_
  exact (cd_current contDiffAt_id hx.det (cd_reverseTr (cd_metric contDiffAt_id)
    (det_pull_eta hx.det) contDiffAt_const)).contDiffWithinAt

lemma gradient_symm (d) : (gradient d).IsSymm := by
  change (_ + (legsMat d)ᵀ)ᵀ = legsMat d + _
  rw [transpose_add,transpose_transpose,add_comm]

lemma contract (hm : TimeFrame m) (k w) :
    contract4 k (J m (gradient (long4 k w))) =
    bil (metric m)⁻¹ k k • m.det • G m *ᵥ w := by
  rw [show gradient (long4 k w) = vecMulVec k w + vecMulVec w k by
       rw [gradient,Lin.cl_apply]; vring,
    J, Lin.cl_apply, contract4, metric, current_contract hm.det, ← metric, inv_metric',
    ← Matrix.mul_assoc, mat_mul_inv hm.det, one_mul, mul_comm m.det, mul_smul]

def dt : W := join 1 0
def pre : Request →L[ℝ] M :=
  Lin.cl (f := fun q => q.1 + gradient (join 0 q.2.1)) (by
    apply Lin.mk
    intros q c r
    rw [show join 0 (q + c • r).2.1 = join 0 q.2.1 + c • join 0 r.2.1 by vring,
      map_add,map_smul,smul_add]
    exact add_add_add_comm ..)

def gradTime := gradient.comp (Reply.bi_long.right dt).cl

def factor (m) := m.det⁻¹ • (H m).mulVecLin.toContinuousLinearMap

def solve (m : M) (q : Request) : W :=
  ((metric m)⁻¹ 0 0)⁻¹ • factor m (q.2.2 - J m (pre q) 0)

def stressAt (m : M) (q : Request) :=
  pre q + gradTime (solve m q)

/-- Auxiliary stress response by trace reversal. -/
def answer : Reply where
  resp m q := (solve m q, J m (stressAt m q))
  principal m := (J m).comp gradient
  factor := factor

lemma stress_symm (m : M) {q : Request} (hs : q.1.IsSymm) : (stressAt m q).IsSymm :=
  (hs.add (gradient_symm _)).add (gradient_symm _)

lemma contract_dt (Y : Current) : contract4 dt Y = Y 0 := by vring

lemma time (hm : TimeFrame m) (w) :
    J m (gradTime w) 0 = (metric m)⁻¹ 0 0 • m.det • G m *ᵥ w := by
  rw [← contract_dt (J m _), gradTime, ContinuousLinearMap.comp_apply,Lin.cl_apply,contract hm,
    show ∀ x : M, bil x dt dt = x 0 0 by intro; vring]

lemma factor_apply (m) (v) : factor m v = m.det⁻¹ • H m *ᵥ v := rfl

lemma momentum (hm : TimeFrame m) (q) : (answer.resp m q).2 0 = q.2.2 := by
  change J m (stressAt m q) 0 = _
  rw [stressAt,map_add,Pi.add_apply,time hm, solve,mulVec_smul, smul_comm m.det,
    smul_inv_smul₀ (sliced hm).inv_neg.ne, factor_apply, mulVec_smul, mulVec_mulVec,
    G_H hm, one_mulVec, smul_inv_smul₀ hm.det, add_sub_cancel]

lemma recover (hm : TimeFrame m) (q) (w)
    (he : q.2.2 = J m (pre q + gradTime w) 0) : solve m q = w := by
  rw [solve,he,map_add, Pi.add_apply, add_sub_cancel_left,time hm,map_smul,
    inv_smul_smul₀ (sliced hm).inv_neg.ne,factor_apply, mulVec_smul,mulVec_mulVec,H_G hm,
    one_mulVec,inv_smul_smul₀ hm.det]

set_option backward.isDefEq.respectTransparency.types false in
lemma reply (m : M) (b : M) :
    answer.resp m (b,0,J m b 0) = (0,J m b) := by
  have h : pre (b,0,J m b 0) = b := by
    simp only [pre,Lin.cl_apply, show join 0 0 = (0 : Frm W) by vring, map_zero,add_zero]
  simp only [answer,solve,h,sub_self,map_zero,smul_zero,stressAt,add_zero]

set_option backward.isDefEq.respectTransparency.types false in
lemma gradient_join (w g p) : pre (0,g,p) + gradTime w = gradient (join w g) := by
  simp only [pre,Lin.cl_apply,zero_add, gradTime,ContinuousLinearMap.comp_apply, ← map_add]
  congr 1
  vring

set_option backward.isDefEq.respectTransparency.types false in
lemma stress_plane (hm : TimeFrame m) (σ ξ w) :
    stressAt m (answer.planeAsk m σ ξ w) = gradient (long4 (root m σ ξ) w) := by
  have e : join (phi m σ ξ • w) (long3 ξ w) = long4 (root m σ ξ) w := by
    rw [root_join]
    generalize phi .. = p
    vring
  rw [stressAt,Reply.planeAsk,recover hm _ (phi m σ ξ • w)]
  · rw [gradient_join,e]
  · rw [gradient_join,e]
    rfl

lemma cd_factor (hm : TimeFrame m) : ContDiffAt ℝ ∞ factor m := by
  refine ContDiffOn.contDiffAt ?_ hm.eventually
  refine contDiffOn_clm_apply.mpr fun v x hx => ?_
  simp only [factor_apply,H]
  exact ((contDiffAt_id.matrix_det.inv hx.det).smul
    ((contDiffAt_id.matrix_transpose.matrix_mul contDiffAt_const).matrix_mulVec
      contDiffAt_const)).contDiffWithinAt

lemma cd (p : M × Request) (hm : TimeFrame p.1) :
    ContDiffAt ℝ ∞ (fun y => answer.resp y.1 y.2) p := by
  have dJ := (cd_J hm).comp p contDiffAt_fst
  have dp := (contDiffAt_snd (p := p) (n := ∞)).continuousLinearMap_comp pre
  have ds : ContDiffAt ℝ ∞ (fun y : M × Request => solve y.1 y.2) p :=
    ((((cd_metric contDiffAt_fst).matrix_inv (det_pull_eta hm.det)).matrix_elem 0 0).inv
      (sliced hm).inv_neg.ne).smul (((cd_factor hm).comp p contDiffAt_fst).clm_apply
      (contDiffAt_snd.snd.snd.sub ((lin_eval 0).cd (dJ.clm_apply dp))))
  exact ds.prodMk (dJ.clm_apply (dp.add (ds.continuousLinearMap_comp gradTime)))

/-! ## Eliminating time derivatives at an outgoing test -/

def pair := (show Bi (fun (k : W) (Y : Current) => contract4 k Y) by
  constructor <;> intro <;> apply Lin.mk <;> intros <;> vring).cl

lemma pair_eq (k Y) : pair k Y = contract4 k Y := rfl

lemma outgoing (hm : TimeFrame m) (σ : Bool) {ξ} (hξ : ξ ≠ 0) (v) :
    pair (root m σ ξ) (J m (gradTime v)) + answer.mo m (root m (!σ) ξ) v = 0 := by
  let k := root m σ ξ
  let l := root m (!σ) ξ
  let g := phi m σ ξ - phi m (!σ) ξ
  have hg : g ≠ 0 := sub_ne_zero.mpr (gap_ne hm hξ)
  have he : g • dt = k - l := by
    unfold g k l
    rw [root_join,root_join m (!σ)]
    generalize phi m σ ξ = x; generalize phi m (!σ) ξ = y
    vring
  let A := (J m).comp (gradient.comp (Reply.bi_long.left v).cl)
  have h (τ) : pair (root m τ ξ) (A (root m τ ξ)) = 0 := by
    unfold A
    simp only [pair_eq,ContinuousLinearMap.comp_apply,Lin.cl_apply,contract hm,null hm hξ,zero_smul]
  rw [show answer.mo m (root m (!σ) ξ) v = pair dt (A l) from (contract_dt _).symm]
  change pair k (A dt) + pair dt (A l) = 0
  apply smul_right_injective _ hg
  dsimp only
  rw [smul_zero,smul_add, ← map_smul, ← map_smul, ← _root_.smul_apply,
    ← map_smul,he,map_sub,map_sub,map_sub,_root_.sub_apply,h σ,h (!σ)]
  abel

lemma test (hm : TimeFrame m) (Ω σ p v l q τ) {ξ} (hξ : ξ ≠ 0) :
    answer.mixedTest m Ω σ p v l q τ ξ =
    pair (root m τ ξ) (fderiv ℝ J m (legsMat (waveE m Ω (size m σ p)
      (normal m σ p) v l)) (stressAt m q)) +
      Ω • w13 LorAlg.act (aWave m σ p v) (J m (stressAt m q)) := by
  rw [Reply.mixedTest]
  generalize legsMat _ = f
  let d := fderiv ℝ (fun x => answer.resp x q) m f
  have h : HasTan m f (fun x => answer.resp x q) d := .of_diff
    (((cd (m,q) hm).comp m (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide))
  have e : (fun x => (answer.resp x q).2 0) =ᶠ[𝓝 m] fun _ => q.2.2 :=
    hm.eventually.mono fun _ hx => momentum hx q
  have hz : d.2 0 = 0 := by rw [← (h.snd.eval 0).eq,e.fderiv_eq,fderiv_const_apply]; rfl
  have hs : HasTan m f (fun x => stressAt x q) (gradTime d.1) := by
    rw [← zero_add (gradTime d.1)]
    exact (HasTan.const m f (pre q)).add (h.fst.clm gradTime)
  have hd : d.2 = fderiv ℝ J m f (stressAt m q) + J m (gradTime d.1) :=
    h.snd.eq.symm.trans (((HasTan.of_diff ((cd_J hm).differentiableAt
      (by decide))).clm_apply hs).eq)
  have hp : contract3 ξ (tail d.2) = pair (root m τ ξ) d.2 := by
    have h' (k : W) (Y : Current) :
        pair k Y = k 0 • Y 0 + contract3 (tail k) (tail Y) := by rw [pair_eq]; vring
    rw [h',tail_root,hz,smul_zero,zero_add]
  rw [hp, hd, map_add, add_right_comm _ (Ω • _), add_assoc _ (pair _ _)
    (answer.mo _ _ _), outgoing hm τ hξ, add_zero]
  rfl

/-! ## Variation at fixed stress, in internal indices -/

def adj (A : M) := η * Aᵀ * η
def dyad (u v : W) := vecMulVec u (η *ᵥ v)
def C (m s : M) := G m * s * m⁻¹
def reversed (A : M) := A - (A.trace / 2) • (1 : M)

lemma J_eq (hm : TimeFrame m) (s) :
    legsMat (J m s) = m.det • (reversed (C m s) * G m) := by
  rw [J,Lin.cl_apply,legsMat_current,reverseTr, ← metric, metricTrace_eq _ (symm_metric m),
    Matrix.mul_sub,Matrix.mul_smul, Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc _ _ (metric m),
    mat_inv_mul (A := metric m) (det_pull_eta hm.det),mul_one, inv_metric', ← Matrix.mul_assoc m,
    mat_mul_inv hm.det,one_mul,reversed,C,Matrix.sub_mul,Matrix.smul_mul,one_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_cycle]

lemma adj_mul (A B) : adj (A*B) = adj B * adj A := by
  have e (X : M) : η * (η * X) = X := by rw [← Matrix.mul_assoc,eta_mul_eta,one_mul]
  simp only [adj,transpose_mul,Matrix.mul_assoc,e]

lemma adj_C (m) {s : M} (hs : s.IsSymm) : adj (C m s) = C m s := by
  simp only [adj,C,G,transpose_mul,transpose_transpose,hs.eq,(isSymm_eta _).eq,
    Matrix.mul_assoc,eta_mul_eta,mul_one]

lemma trace_adj (A) : (adj A).trace = A.trace := by
  rw [adj,trace_mul_cycle,eta_mul_eta,one_mul,trace_transpose]

lemma dyad_apply (u v w) : dyad u v *ᵥ w = mdot v w • u := by vring

lemma adj_dot (A v w) : mdot (A *ᵥ v) w = mdot v (adj A *ᵥ w) := by vring

lemma adj_dyad (u v) : adj (dyad u v) = dyad v u := by vring

lemma trace_dyad (u v) : (dyad u v).trace = mdot u v := by
  rw [dyad, trace_vecMulVec, mdot_eq]
  rfl

lemma dyad_mul (A u v) : A * dyad u v = dyad (A *ᵥ u) v := by
  rw [dyad,mul_vecMulVec,dyad]

lemma tan_inv (hm : TimeFrame m) (D : M) :
    HasTan m (D*m) (fun x => x⁻¹) (-(m⁻¹ * D)) := by
  simpa only [Matrix.mul_assoc,mat_mul_inv hm.det,mul_one] using
    (HasTan.id m (D*m)).matrix_inv hm.det

lemma tan_G (hm : TimeFrame m) (D) :
    HasTan m (D*m) G (-(adj D * G m)) := by
  unfold G
  tangent_deriv (disch := assumption) [tan_inv]
  rw [zero_mul,zero_add,transpose_neg,transpose_mul, mul_neg, adj, ← Matrix.mul_assoc _ η,
    Matrix.mul_assoc _ η η,eta_mul_eta,mul_one, Matrix.mul_assoc]

lemma tan_C (hm : TimeFrame m) (s D) :
    HasTan m (D*m) (fun x => C x s) (-(adj D * C m s) - C m s * D) := by
  unfold C
  tangent_deriv (disch := assumption) [tan_inv,tan_G]
  simp only [mul_zero,add_zero,neg_mul,mul_neg,Matrix.mul_assoc,sub_eq_add_neg]

lemma tan_tr (hm : TimeFrame m) {s : M} (hs : s.IsSymm) (D) :
    HasTan m (D*m) (fun x => (C x s).trace / 2) (-(C m s * D).trace) := by
  tangent_deriv (disch := assumption) [tan_C]
  rw [trace_sub, trace_neg, ← adj_C m hs, ← adj_mul,trace_adj,adj_C m hs]
  ring

lemma tan_pair (hm : TimeFrame m) (f s k) :
    HasTan m f (fun x => pair k (J x s)) (pair k (fderiv ℝ J m f s)) := by
  have h : HasTan m f J (fderiv ℝ J m f) := .of_diff ((cd_J hm).differentiableAt (by decide))
  simpa only [map_zero,add_zero] using (h.clm_apply (.const _ _ s)).clm (pair k)

lemma tan_K (hm : TimeFrame m) (D k) :
    HasTan m (D*m) (fun x => G x *ᵥ k) (-(adj D *ᵥ G m *ᵥ k)) := by
  tangent_deriv (disch := assumption) [tan_G]
  rw [neg_mulVec,mulVec_zero,add_zero,mulVec_mulVec]

lemma stationary (hm : TimeFrame m) {D : M} {k : W}
    (he : adj D *ᵥ G m *ᵥ k = D.trace • G m *ᵥ k) :
    HasTan m (D*m) (fun x => x.det • G x *ᵥ k) 0 := by
  have h : HasTan m (D*m) Matrix.det (m.det * D.trace) :=
    ⟨differentiable_det m,by rw [fderiv_det_apply_of_ne_zero hm.det,
      trace_mul_cycle', ← Matrix.mul_assoc,mat_mul_inv hm.det,one_mul]⟩
  tangent_deriv (disch := assumption) [h,tan_K]
  rw [he,smul_neg,smul_smul,add_neg_cancel]

lemma variation (hm : TimeFrame m) {s : M} (hs : s.IsSymm) {D : M} {k : W}
    (he : adj D *ᵥ G m *ᵥ k = D.trace • G m *ᵥ k)
    (hd : D *ᵥ G m *ᵥ k = 0) :
    pair k (fderiv ℝ J m (D*m) s) =
      m.det • ((C m s * D).trace • G m *ᵥ k - adj D *ᵥ C m s *ᵥ G m *ᵥ k) := by
  have e : (fun x => pair k (J x s)) =ᶠ[𝓝 m] fun x =>
      reversed (C x s) *ᵥ (x.det • G x *ᵥ k) := by
    filter_upwards [hm.eventually] with x hx
    rw [pair_eq,contract4,← legsMat_mulVec,J_eq hx,mulVec_smul,mulVec_mulVec,smul_mulVec]
  rw [← (tan_pair hm ..).eq,e.fderiv_eq]
  unfold reversed
  have h := stationary hm he
  tangent_deriv (disch := assumption) [h,tan_tr,tan_C]
  rw [smul_zero,add_zero,mulVec_zero, add_zero, mulVec_smul,sub_mulVec,sub_mulVec,neg_mulVec,
    ← mulVec_mulVec,← mulVec_mulVec _ _ D,hd,mulVec_zero,sub_zero,
    smul_mulVec,one_mulVec,neg_smul,neg_sub_neg]

-- Matrix form of the exterior connection term.

lemma w13_eq (b : M) (K : W) (Y : Current) :
    w13 LorAlg.act (fun i => skew (b.col i) K) Y =
      (b * (legsMat Y)ᵀ * η) *ᵥ K - (b * (legsMat Y)ᵀ * η).trace • K := by
  simp only [trace,Fin.sum_univ_succ]
  vring

lemma reversed_internal (hm : TimeFrame m) {s : M} (hs : s.IsSymm) :
    m * (legsMat (J m s))ᵀ * η = m.det • reversed (C m s) := by
  have e : adj (reversed (C m s)) = reversed (C m s) := by
    rw [adj,reversed,transpose_sub,transpose_smul,transpose_one,Matrix.mul_sub,
      Matrix.mul_smul,mul_one,Matrix.sub_mul,← adj, adj_C m hs,Matrix.smul_mul,
      eta_mul_eta]
  rw [J_eq hm,transpose_smul,transpose_mul,Matrix.mul_smul,Matrix.smul_mul,
    ← Matrix.mul_assoc,G,transpose_mul,transpose_transpose, (isSymm_eta _).eq,
    ← Matrix.mul_assoc, mat_mul_inv hm.det, one_mul,← adj,e]

lemma connection (hm : TimeFrame m) {s : M} (hs : s.IsSymm) {P : M} {K : W}
    (ht : P.trace = 0) (hp : P *ᵥ K = 0) :
    w13 LorAlg.act (fun i => skew ((P*m).col i) K) (J m s) =
      m.det • (P *ᵥ C m s *ᵥ K - (C m s * P).trace • K) := by
  rw [w13_eq, Matrix.mul_assoc P, Matrix.mul_assoc P, reversed_internal hm hs,
    Matrix.mul_smul,smul_mulVec,trace_smul,smul_eq_mul,mul_smul,← smul_sub,
    reversed,Matrix.mul_sub,Matrix.mul_smul,mul_one,trace_sub,trace_smul,
    ht,smul_zero,sub_zero,sub_mulVec,smul_mulVec,hp,smul_zero,sub_zero,
    trace_mul_comm,mulVec_mulVec]

def rel (Ω : ℝ) (P : M) (K l : W) : M := Ω • P + dyad l K

structure Polarized (P : M) (K : W) : Prop where
  adjoint : adj P = P
  traceless : P.trace = 0
  transverse : P *ᵥ K = 0
  cone : mdot K K = 0

namespace Polarized

variable {P : M} {K : W} (h : Polarized P K) (Ω : ℝ) (l : W)
include h

lemma adj_rel : adj (rel Ω P K l) = rel Ω P l K := by
  rw [adj,rel,transpose_add,transpose_smul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,← adj,← adj,adj_dyad,h.adjoint,rel]

lemma annihilate : rel Ω P K l *ᵥ K = 0 := by
  rw [rel,add_mulVec,smul_mulVec,h.transverse,smul_zero,zero_add,dyad_apply,h.cone,zero_smul]

lemma eigen : adj (rel Ω P K l) *ᵥ K = (rel Ω P K l).trace • K := by
  rw [h.adj_rel,rel,add_mulVec,smul_mulVec,h.transverse,smul_zero,zero_add,dyad_apply,
    rel,trace_add,trace_smul,h.traceless,smul_zero,zero_add,trace_dyad]

lemma cancel (hm : TimeFrame m) {s : M} (hs : s.IsSymm) {k} (he : G m *ᵥ k = K) :
    pair k (fderiv ℝ J m (rel Ω P K l * m) s) +
      Ω • w13 LorAlg.act (fun i => skew ((P*m).col i) K) (J m s) = 0 := by
  subst K
  rw [variation hm hs (h.eigen Ω l) (h.annihilate Ω l),
    connection hm hs h.traceless h.transverse, h.adj_rel,rel,rel,
    add_mulVec,dyad_apply,smul_mulVec,Matrix.mul_add, Matrix.mul_smul,
    dyad_mul,trace_add,trace_smul,smul_eq_mul,trace_dyad,adj_dot,adj_C m hs]
  module

end Polarized

/-! ## Angular cancellation

The second root contracted into the stress variation will measure
variation of the cone. For null `y`, this is a quadratic form which
(after adding a multiple of the cone polynomial) annihilates the
first ray `K`, even with one slot free.
-/

lemma internal_metric (m k) : bil (metric m)⁻¹ k k = mdot (G m *ᵥ k) (G m *ᵥ k) := by
  rw [mdot_eq,← bil_pull,inv_metric', pull,G, transpose_mul,transpose_transpose,
    (isSymm_eta _).eq,Matrix.mul_assoc _ η η,eta_mul_eta,mul_one]

lemma bi_mdot : Bi mdot := by
  constructor <;> intro <;> apply Lin.mk <;> intros <;> vring

lemma tan_cone (hm : TimeFrame m) (D k) :
    HasTan m (D*m) (fun x => bil (metric x)⁻¹ k k)
      (-2 * mdot (D *ᵥ G m *ᵥ k) (G m *ᵥ k)) := by
  simp only [internal_metric]
  have h := tan_K hm D k
  have he (v : W) :
      -2 * mdot (D *ᵥ v) v = mdot (-(adj D *ᵥ v)) v + mdot v (-(adj D *ᵥ v)) := by vring
  rw [he]
  exact (h.clm bi_mdot.cl).clm_apply h

def speed (D : M) (y : W) :=
  D.trace * mdot y y - 2 * mdot (D *ᵥ y) y

lemma shift (D : M) (K : W) (hK : mdot K K = 0)
    (hd : D *ᵥ K = 0) (he : adj D *ᵥ K = D.trace • K)
    (c : ℝ) (y) : speed D (y - c • K) = speed D y := by
  have e : mdot (y - c • K) (y - c • K) =
      mdot y y - 2*c*mdot y K + c*c*mdot K K := by vring
  rw [speed,speed,e,hK,mulVec_sub,mulVec_smul,hd,smul_zero,sub_zero,
    show ∀ x : W, mdot x (y - c • K) = mdot x y - c * mdot x K by intro; vring,
    adj_dot D y K,he,(bi_mdot.right y).map_smul,smul_eq_mul]
  ring

lemma second (hm : TimeFrame m) {k} (hn : bil (metric m)⁻¹ k k = 0) (D w) :
    pair k (fderiv ℝ J m (D*m) (gradient (long4 k w))) =
    speed D (G m *ᵥ k) • m.det • G m *ᵥ w := by
  have e : (fun x => pair k (J x (gradient (long4 k w)))) =ᶠ[𝓝 m]
      (fun x => bil (metric x)⁻¹ k k • x.det • G x *ᵥ w) :=
    hm.eventually.mono fun _ hx => contract hx k w
  rw [← (tan_pair hm ..).eq, e.fderiv_eq]
  tangent_deriv (disch := assumption) [tan_cone,tan_K]
  rw [hn,zero_smul,add_zero,speed, ← internal_metric,hn,mul_zero,zero_sub,neg_mul]

/-! ## Application to gravitational waves -/

def kernel : Pol →L[ℝ] M :=
  Lin.cl (f := fun v => legsMat (join 0 fun i => (2:ℝ)⁻¹ • join 0 (v i)))
    (by apply Lin.mk; intros; vring)

lemma kernel_polarized {n v} (hn : dot n n = 1) (hv : IsTT n v) (t) :
    Polarized (kernel v) (rayInt t n) := by
  have ad : adj (kernel v) = kernel (fun i j => v j i) := by
    rw [kernel,Lin.cl_apply,Lin.cl_apply]
    vring
  constructor
  · rw [ad]
    exact congrArg kernel (funext fun _ => funext fun _ => hv.symm _ _)
  · have e : (kernel v).trace = (2:ℝ)⁻¹ * tracePol v := by
      simp only [trace,Fin.sum_univ_succ,kernel,Lin.cl_apply]
      vring
    rw [e,hv.trace,mul_zero]
  · have e : kernel v *ᵥ rayInt t n =
        (t*(2:ℝ)⁻¹) • join 0 (contract3 n v) := by rw [kernel,Lin.cl_apply]; vring
    rw [e,hv.transverse, show join 0 0 = (0 : W) by vring, smul_zero]
  · rw [show mdot (rayInt t n) (rayInt t n) = t*t*(dot n n - 1) by vring,
      hn,sub_self,mul_zero]

lemma pol_form (m n v) : polForm m n v = (kernel (tt n v) * m).col := by
  rw [polForm,kernel,Lin.cl_apply]
  generalize tt n v = w
  vring

lemma K_eq (hm : TimeFrame m) {σ : Bool} {p} (hp : p ≠ 0) :
    G m *ᵥ root m σ p = rayInt (size m σ p) (normal m σ p) := by
  rw [G, ← mulVec_mulVec,← pull₁_eq,← slot_eq, ← freq_eq hm hp,raise_freq hm.det]

lemma rel_wave (m Ω t n v l) :
    legsMat (waveE m Ω t n v l) = rel Ω (kernel (tt n v)) (rayInt t n) l * m := by
  rw [waveE,pol_form]
  generalize kernel _ = P
  vring

def K (m : M) (σ : Bool) (p : V 3) := G m *ᵥ root m σ p
def D (m : M) (Ω : ℝ) (σ : Bool) (p : V 3) (v : Pol) (l : W) :=
  rel Ω (kernel (polAt m σ p v)) (K m σ p) l

variable [LiftAPI]

lemma polarized (hm : TimeFrame m) {σ : Bool} {p} (hp : p ≠ 0) (v) :
    Polarized (kernel (polAt m σ p v)) (K m σ p) := by
  rw [K,K_eq hm hp]
  exact kernel_polarized (normal_unit hm hp) (LiftAPI.isTT_tt (normal_unit hm hp) _) _

lemma mixed_eq (hm : TimeFrame m) (Ω σ) {p} (hp : p ≠ 0) (v l)
    {Q : Request} (hs : Q.1.IsSymm) (τ) {ξ} (hξ : ξ ≠ 0) :
    answer.mixedTest m Ω σ p v l Q τ ξ =
      pair (root m τ ξ - root m σ p) (fderiv ℝ J m (D m Ω σ p v l * m) (stressAt m Q)) := by
  have hc := (polarized (σ := σ) hm hp v).cancel Ω l hm (stress_symm m hs) rfl
  rw [test hm Ω σ p v l Q τ hξ, rel_wave, aWave]
  unfold waveA
  rw [pol_form, ← K_eq hm hp,
    map_sub,_root_.sub_apply]
  exact congrArg (pair _ _ + ·) (eq_neg_of_add_eq_zero_right hc)

lemma angle_eq (hm : TimeFrame m) (Ω σ τ υ) {p q}
    (hp : p ≠ 0) (hq : q ≠ 0) (hs : p+q ≠ 0) (v l w) (c : ℝ) :
    answer.mixedTest m Ω σ p v l (answer.planeAsk m τ q w) υ (p+q) =
      speed (D m Ω σ p v l) (K m τ q - c • K m σ p) • m.det • G m *ᵥ w -
        pair (root m σ p + root m τ q - root m υ (p+q))
          (fderiv ℝ J m (D m Ω σ p v l * m) (gradient (long4 (root m τ q) w))) := by
  have h := polarized (σ := σ) hm hp v
  rw [mixed_eq hm Ω σ hp v l _ υ hs,stress_plane hm,
    shift (D m Ω σ p v l) _ h.cone (h.annihilate Ω l) (h.eigen Ω l),
    K, ← second hm (null hm hq)]
  · rw [← _root_.sub_apply,← map_sub]; congr 2; abel
  · exact isSymm_zero

omit [LiftAPI] in
lemma vanishing {z} {d : ℝ → M} {y v g : ℝ → W} {Y : ℝ → Current}
    (dd : DifferentiableAt ℝ d z) (dy : DifferentiableAt ℝ y z)
    (hy : y z = 0) (dv : DifferentiableAt ℝ v z)
    (hg : g z = 0 ∧ HasDerivAt g 0 z) (dY : DifferentiableAt ℝ Y z)
    {f : ℝ → W} (he : f =ᶠ[𝓝 z] fun t =>
      speed (d t) (y t) • v t - pair (g t) (Y t)) :
    f z = 0 ∧ HasDerivAt f 0 z := by
  have h : HasTan z 1 g 0 := ⟨hg.2.differentiableAt,hg.2.deriv⟩
  simp only [speed, ← bi_mdot.cl_apply] at he
  constructor
  · rw [he.self_of_nhds]
    simp [hy,hg.1]
  · refine HasDerivAt.congr_of_eventuallyEq ?_ he
    apply show ∀ a : ℝ → W, HasTan z 1 a 0 → HasDerivAt a 0 z from fun a ha =>
      ha.eq ▸ ha.diff.hasDerivAt
    tangent_deriv (disch := assumption) [h]
    simp [hy,hg.1]

omit [LiftAPI] in
lemma linear (m) : Lin (answer.resp m) := by
  have j : Lin (J m) := (J m).toLinearMap.isLinear
  have a : Lin pre := pre.toLinearMap.isLinear
  have r : Lin (fun q : Request => q.2.2) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  have s : Lin (solve m) := Lin.smul (Lin.comp (factor m).toLinearMap.isLinear
    (r.sub ((lin_eval 0).comp (j.comp a)))) _
  exact s.pair (j.comp (a.add (Lin.comp gradTime.toLinearMap.isLinear s)))

theorem law : answer.Law where
  lin := linear
  cd := cd
  cd_principal _ hm := (cd_J hm).clm_comp contDiffAt_const
  cd_factor _ hm := cd_factor hm
  momentum := momentum
  symmetric {m} _ {_} hs :=
    asymSource_current m _ (reverseTr_symm (symm_metric m) (stress_symm m hs))
  absent _ p g := congrArg (J _) (gradient_join _ g p)
  reduce {m} hm k w := by
    change factor m (contract4 k (J m (gradient (long4 k w)))) = _
    rw [contract hm,map_smul, factor_apply,mulVec_smul,
      mulVec_mulVec,H_G hm,one_mulVec,inv_smul_smul₀ hm.det]
  mixed {_} hm Ω σ {_} hp v l {_} hs := by
    rw [mixed_eq hm.1 Ω σ hp v l hs σ hp, sub_self,map_zero]; rfl
  angular {m} ha Ω σ τ υ {p q v l w z} dp dq dv dl dw hp hq hs al gap := by
    have hm := ha.1
    let c := size m τ (q z) / size m σ (p z)
    have dr (ρ : Bool) {r : ℝ → V 3} (d : DifferentiableAt ℝ r z) (h : r z ≠ 0) :
        DifferentiableAt ℝ (fun t => root m ρ (r t)) z :=
      ((cd_root (k := 1) ρ contDiffAt_const contDiffAt_id hm h).differentiableAt (by decide)).comp z d
    have dK : DifferentiableAt ℝ (fun t => K m σ (p t)) z :=
      (differentiableAt_const _).matrix_mulVec (dr σ dp hp)
    have b : Bi dyad := by
      constructor <;> intro <;> apply Lin.mk <;> intros <;> vring
    have dTT : DifferentiableAt ℝ (fun t => polAt m σ (p t) (v t)) z := by
      have e := ((cd_polAt (k := 1) σ contDiffAt_const contDiffAt_fst hm
        (z := (p z,v z)) hp contDiffAt_snd).differentiableAt (by decide)).comp
          (f := fun x => (p x,v x)) z (dp.prodMk dv)
      rw [Function.comp_def] at e
      exact e
    have dD : DifferentiableAt ℝ (fun t => D m Ω σ (p t) (v t) (l t)) z :=
      ((kernel.differentiableAt.comp z dTT).const_smul Ω).add
        ((b.cl.differentiableAt.comp z dl).clm_apply dK)
    intro f
    refine vanishing (f := f) (y := fun t => K m τ (q t) - c • K m σ (p t))
      (g := fun t => root m σ (p t) + root m τ (q t) - root m υ (p t + q t))
      dD ?_ ?_ (((differentiableAt_const (G m)).matrix_mulVec dw).const_smul m.det)
      gap (((fderiv ℝ J m).differentiableAt.comp z (dD.matrix_mul
        (differentiableAt_const m))).clm_apply (gradient.differentiableAt.comp z
        ((Reply.bi_long.cl.differentiableAt.comp z (dr τ dq hq)).clm_apply dw))) ?_
    · exact ((differentiableAt_const _).matrix_mulVec (dr τ dq hq)).sub (dK.const_smul c)
    · unfold c K
      rw [K_eq hm hq,K_eq hm hp,al,rayInt,rayInt,smul_smul,
        div_mul_cancel₀ _ (size_ne hm hp),sub_self]
    · filter_upwards [dp.continuousAt.eventually_ne hp,dq.continuousAt.eventually_ne hq,
        (dp.continuousAt.add dq.continuousAt).eventually_ne hs] with t ht hu hv
      simp only [Function.comp_apply, Bi.cl_apply, Pi.smul_apply]
      exact angle_eq hm Ω σ τ υ ht hu hv (v t) (l t) (w t) c

end Auxiliary

/-! ## Extending the effective solution through a frozen clock

We will also control the backward ray flow from the reading of the
same clock (uniform jets on normalized directions).
-/

namespace Studio

open _root_.Set DeckStat Ultra

local notation "X" => ℝ × V 3
local notation "P" => PS 3
local notation "Z" => ℝ × P

def bump (δ : ℝ) : ContDiffBump ((1:ℝ)/2) :=
  if h : 0 < δ then ⟨1/2 + δ/4, 1/2 + δ/2, by positivity, by linarith⟩
  else ⟨1,2,by norm_num,by norm_num⟩

def clock (δ t : ℝ) := bump δ t * t

def band (δ : ℝ) := Icc (-(δ/2)) (1 + δ/2)
def strip (δ : ℝ) := Icc (-δ) (1 + δ)

section
variable {δ : ℝ} (h : 0 < δ)
include h

lemma near_strip {t} (ht : t ∈ band δ) : strip δ ∈ 𝓝 t := Icc_mem_nhds
  ((show -δ < -(δ/2) by linarith).trans_le ht.1)
  (ht.2.trans_lt (by linarith))

lemma zero_band : (0:ℝ) ∈ band δ := ⟨by linarith,by linarith⟩

lemma clock_near {t} (ht : t ∈ Icc 0 1) : clock δ =ᶠ[𝓝 t] id := by
  have e : t ∈ Metric.ball (1/2) (bump δ).rIn := by
    rcases ht with ⟨a,b⟩
    simp only [Metric.mem_ball,bump,h,dite_eq_left, Real.dist_eq,abs_lt]
    constructor <;> linarith
  filter_upwards [Metric.isOpen_ball.mem_nhds e] with x hx
  rw [clock,(bump δ).one_of_mem_closedBall (Metric.ball_subset_closedBall hx),one_mul,id_eq]

lemma clock_far (t) (ht : t ∉ band δ) : clock δ t = 0 := by
  rw [clock,(bump δ).zero_of_le_dist,zero_mul]
  contrapose! ht
  simp only [bump,h,dite_eq_left,Real.dist_eq,abs_lt] at ht
  exact ⟨by linarith,by linarith⟩

lemma clock_band (t) : clock δ t ∈ band δ := by
  by_cases ht : t ∈ band δ
  · exact (convex_Icc _ _).smul_mem_of_zero_mem (zero_band h) ht
      ⟨(bump δ).nonneg,(bump δ).le_one⟩
  · rw [clock_far h _ ht]; exact zero_band h

end

/-! ### Parameter-uniform jets -/

variable {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

def Stable (n : ℕ) (L : Set ℝ) (S : Set E) (f : ℝ → E → A) : Prop :=
  ∀ l ∈ L, ∀ x ∈ S, TendsCAt n (𝓝[L] l) f (f l) x

omit [NormedSpace ℝ E] [NormedSpace ℝ A] in
lemma uncurry_cont {L : Set ℝ} {S : Set E} {f : ℝ → E → A}
    (h : ∀ l ∈ L, ∀ x ∈ S, Tendsto (Function.uncurry f)
      (𝓝[L] l ×ˢ 𝓝 x) (𝓝 (f l x))) :
    ContinuousOn (Function.uncurry f) (L ×ˢ S) := by
  rintro ⟨l,x⟩ ⟨hl,hx⟩
  refine (h l hl x hx).mono_left ?_
  rw [nhdsWithin_prod_eq]
  exact prod_mono le_rfl nhdsWithin_le_nhds

lemma Stable.cont {n L S} {f : ℝ → E → A} (h : Stable n L S f) :
    ContinuousOn (Function.uncurry f) (L ×ˢ S) :=
  uncurry_cont fun l hl x hx => (h l hl x hx).tendsto

lemma stable_jet {L : Hy (Set ℝ)} {S : Hy (Set E)} {f : Hy (ℝ → E → A)}
    (hL : Std 2 L) (hS : Std 2 S) (hf : Std 2 f)
    (cL : Ev (IsCompact L)) (cS : Ev (IsCompact S))
    (h : ∀ n : ℕ, Ev (Stable n L S f))
    {l : Hy ℝ} {x : Hy E} (hl : Ev (l ∈ L)) (hx : Ev (x ∈ S)) :
    AllJetAt sharp 1 (f l) x := by
  intro n
  have hs : Std 2 (fun C => ∀ y ∈ L, ∀ z ∈ S, jnorm n (f y) z ≤ C) :=
    by ustd [hL,hS,hf]
  obtain ⟨C,hC,hb⟩ := hs.ev_exists.mp (by
    filter_upwards [cL,cS,h n] with _ h₁ h₂ h₃
    have hc : ContinuousOn (Function.uncurry fun y z => jnorm n (f y) z) (L ×ˢ S) :=
      uncurry_cont fun y hy z hz => (h₃ y hy z hz).tendsto_jnorm le_rfl
    obtain ⟨C,b⟩ := ((h₁.prod h₂).image_of_continuousOn hc).bddAbove
    exact ⟨C,fun y hy z hz => b ⟨(y,z),⟨hy,hz⟩,rfl⟩⟩)
  refine JetAt.of_bound hC.level_bound ?_
  filter_upwards [h n,hb,hl,hx] with _ a b y z
  exact ⟨(a _ y _ z).contDiffAt,b _ y _ z⟩

lemma tends_slice {n : ℕ∞ω} {f : ℝ → E → A} {l x}
    (h : ContDiffAt ℝ n (Function.uncurry f) (l,x)) (L : Set ℝ) :
    TendsCAt n (𝓝[L] l) f (f l) x :=
  ((tendsCAt_const (c := id) (tendsto_id.mono_left nhdsWithin_le_nhds)).prodMk tendsCAt_id).post h

lemma clock_jet {δ : Hy ℝ} (hd : Std 2 δ) (h : Ev (0 < δ)) (t : Hy ℝ) :
    AllJetAt sharp 1 (clock δ) t := by
  by_cases ht : Ev (t ∈ band δ)
  · refine stable_jet (L := {(0 : ℝ)}) (f := fun _ => clock δ)
      (by ustd []) (hd.map band) (by ustd [hd])
      (.of_forall fun [_] => isCompact_singleton) (.of_forall fun [_] => isCompact_Icc)
      ?_ (.of_forall (mem_singleton _)) ht
    intro n
    exact .of_forall (fun _ _ _ _ => ((bump δ).contDiff.mul contDiff_id).contDiffAt.tendsCAt)
  · refine AllJetAt.zero.congr ?_
    filter_upwards [h,ev_not.mpr ht] with _ h' ht'
    exact mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds ht') fun _ hx => clock_far h' _ hx

/-! ### Extending the canvas -/

def panel (s : Slab) (δ : ℝ) (z : V 4) : Backdrop :=
  (s.u z, s.gasY z, reverseTr (s.g z) (s.X z), s.Y z, δ / 2)

def canvas (s : Slab) (δ : ℝ) (a : Long) : Canvas where
  long := a
  base z := panel s δ (tx (clock δ (z 0)) (sp z))

section
variable {s : Slab} {n : ℕ} {δ : ℝ} (hs : s.Good n δ)
include hs

set_option backward.isDefEq.respectTransparency.types false in
lemma panel_per : Slab.periodic (panel s δ) := by
  intro t x k
  have ep := hs.per t x k
  have ee : s.e (tx t (x + grid k)) = s.e (tx t x) := congrArg Raw.cof ep
  have eg : s.g (tx t (x + grid k)) = s.g (tx t x) := congrArg Raw.metric ep
  simp only [panel,Slab.gasY,Slab.gas,Slab.Y, ee,eg,ep,hs.perX t x k,hs.perF t x k]

lemma panel_regular {z} (hz : z ∈ Slab.margin δ) : (panel s δ z).Regular := by
  have h := hs.solves hz
  constructor
  · change TimeFrame (s.e z)
    rw [h.cof]
    exact timeFrame_sliceCoframe h.sliced
  · change 0 < (s.e z).det
    rw [h.cof]
    exact Sliced.det_sliceCoframe_pos h.sliced
  · change tail (s.e z 0) = 0
    rw [h.cof]
    rfl
  · exact reverseTr_symm (Auxiliary.symm_metric (s.e z)) h.symm
  · exact half_pos hs.pos

variable (a : Long)

lemma panel_near {z} (hz : z ∈ Slab.slab) :
    (canvas s δ a).base =ᶠ[𝓝 z] panel s δ := by
  filter_upwards [((continuous_apply 0).tendsto z).eventually (clock_near hs.pos hz)] with y hy
  simp only [canvas, hy,id_eq,tx_sp]

lemma fits : (canvas s δ a).Fits s δ a where
  bg hz := (panel_near hs a hz).mono fun _ h => congrArg Backdrop.bg h
  aux hz := (panel_near hs a hz).mono fun _ h => congrArg Backdrop.aux h
  gas hz := (panel_near hs a hz).mono fun _ h => congrArg Backdrop.gas h
  threshold _ := rfl
  safe hz := by
    filter_upwards [panel_near hs a (hs.sub hz),hs.safe hz] with y e h
    simp only [e,panel,Backdrop.B,h, Pi.zero_apply,reverseTr_zero]
  long := rfl

lemma trace_ok {z} (hz : z ∈ Slab.margin δ) :
    traceTerm (panel s δ z) (s.u z).toSplit (s.Y z) = s.trace z := by
  change safeInv (δ/2) (s.Ω z) * traceSource (legs (s.u z).A) (s.Y z) = _
  rw [Slab.trace]
  by_cases h : |s.Ω z| ≤ δ
  · rw [Slab.Y, hs.forbid hz h, current_zero,
      show ∀ u, traceSource u 0 = 0 by intro; vring, mul_zero, zero_div]
  · rw [safeInv_ok (half_pos hs.pos) ((half_le_self hs.pos.le).trans (le_of_not_ge h)),
      div_eq_inv_mul]

lemma effective {z} (hz : z ∈ Slab.slab) :
    (canvas s δ a).Effective Auxiliary.answer.resp z := by
  have h := fits hs a
  have hm := Slab.slab_subset_margin hs.pos.le hz
  have sol := hs.solves hm
  constructor
  · rw [(h.gas hz).self_of_nhds,(h.aux hz).self_of_nhds,
      unsplitAt_congr (h.bg hz),add_comm]
    exact sol.field.eqn
  · rw [(h.bg hz).self_of_nhds]
    exact sol.scale
  · rw [(h.bg hz).self_of_nhds,(panel_near hs a hz).self_of_nhds,(h.aux hz).self_of_nhds]
    change Auxiliary.answer.resp (s.e z) (reverseTr (s.g z) (s.X z), 0, s.Y z 0) = _
    have he : Auxiliary.J (s.e z) (reverseTr (s.g z) (s.X z)) = s.Y z := by
      rw [Auxiliary.J,Lin.cl_apply, show s.g z = metric (s.e z) by rfl,
        reverseTr_invol (Auxiliary.symm_metric (s.e z)) (det_pull_eta sol.field.det)]
      rfl
    rw [← he,Auxiliary.reply]
  · have he : parts (canvas s δ a).aux z = parts s.Y z := by
      funext i
      rw [parts,parts,pd,(h.aux hz).fderiv_eq]
      rfl
    rw [he,(h.bg hz).self_of_nhds,(h.aux hz).self_of_nhds,(panel_near hs a hz).self_of_nhds,
      trace_ok hs hm]
    exact sol.cons

lemma per (t) : TPer ((canvas s δ a).slice t) := by
  intro x k
  simpa only [Canvas.slice,canvas, tx_zero,sp_tx] using panel_per hs (clock δ t) x k

end

def param (δ : ℝ) := Icc (-δ) δ

lemma mem_param {δ l} : l ∈ param δ ↔ |l| ≤ δ := abs_le.symm

def box (δ : ℝ) := band δ ×ˢ Metric.closedBall (0:V 3) 1

lemma compact_box (δ) : IsCompact (box δ) :=
  isCompact_Icc.prod (isCompact_closedBall ..)

def surface (s : Slab) (δ : ℝ) (x : X) :=
  panel s δ (tx x.1 x.2)

lemma stable_surface {n δ} {f : ℝ → Slab} (hf : Slab.Family f n δ) :
    Stable n (param δ) (box δ) (fun l => surface (f l) δ) := by
  intro l hl x hx
  let z := tx x.1 x.2
  have hz : z ∈ Slab.margin δ := (show x.1 ∈ strip δ from mem_of_mem_nhds (near_strip hf.pos hx.1))
  rw [mem_param] at hl
  have hm := ((hf.good hl).solves hz).field.det
  have d := hf.cd hl hz
  have dp : ContDiffAt ℝ n (fun y : ℝ × V 4 => panel (f y.1) δ y.2) (l,z) :=
    d.prodMk ((cd_current (cd_rawcof d) hm (hf.cdGas hl hz)).prodMk
      ((cd_reverseTr (cd_rawmetric d) (det_pull_eta hm) (hf.cdX hl hz)).prodMk
        ((cd_current (cd_rawcof d) hm (hf.cdX hl hz)).prodMk contDiffAt_const)))
  exact tends_slice (dp.comp (l,x) (contDiffAt_fst.prodMk
    ((txCLE 3).contDiff.contDiffAt.comp _ contDiffAt_snd))) _

lemma grid_move (x : V 3) : ∃ k, x + grid k ∈ Metric.closedBall 0 1 := by
  obtain ⟨k,h⟩ := exists_norm_add_grid_le x
  exact ⟨k, mem_closedBall_zero_iff.mpr (h.trans (by norm_num))⟩

lemma shift_clm (L : E →L[ℝ] A) {x : Hy E} : ShiftJet sharp L x := by
  unfold ShiftJet
  simp only [← map_sub]
  exact AllJetAt.map _ ShiftJet.id

structure Shop (s : Hy Slab) (δ : Hy ℝ) : Prop where
  margin : Std 2 δ
  family : ∃ (f : Hy (ℝ → Slab)) (l : Hy ℝ), Std 2 f ∧
    (∀ n : ℕ, Ev (Slab.Family f n δ)) ∧ Ev (l ∈ param δ) ∧ Ev (s = f l)

namespace Shop
variable {s : Hy Slab} {δ : Hy ℝ} (h : Shop s δ)
include h

lemma good (n : ℕ) : Ev (s.Good n δ) := by
  obtain ⟨_,_,_,hf,hl,he⟩ := h.family
  filter_upwards [hf n,hl,he] with _ hf' hl' he'
  rw [he']
  exact hf'.good (mem_param.mp hl')

lemma pos : Ev (0 < δ) := (h.good 0).mono fun hs => hs.pos

lemma valid {a : Hy Long} (ha : LongGood a) :
    Canvas.Valid Auxiliary.answer.resp (canvas s δ a) where
  long := ha
  per := (h.good 0).mono fun hs => per hs a
  effective := (h.good 0).mono fun hs _ hz => effective hs a hz
  regular := by
    obtain ⟨f,l,hf,hv,hl,he⟩ := h.family
    refine ⟨Function.uncurry (fun u => surface (f u) δ) '' (param δ ×ˢ box δ),
      by ustd [hf,h.margin],?_⟩
    filter_upwards [hv 0,hl,he] with _ d b e
    refine ⟨(isCompact_Icc.prod (compact_box δ)).image_of_continuousOn
      (stable_surface d).cont, ?_,?_⟩
    · rintro _ ⟨⟨u,x⟩,⟨p,q⟩,rfl⟩
      exact panel_regular (d.good (mem_param.mp p))
        (show x.1 ∈ strip δ from mem_of_mem_nhds (near_strip d.pos q.1))
    intro z
    obtain ⟨k,hk⟩ := grid_move (sp z)
    rw [e]
    exact ⟨(l,clock δ (z 0), sp z + grid k), ⟨b,clock_band d.pos _,hk⟩,
      panel_per (d.good (mem_param.mp b)) _ _ k⟩
  jet z := by
    obtain ⟨f,l,hf,hv,hl,he⟩ := h.family
    obtain ⟨k,hk⟩ := ev_exists.mp (.of_forall (grid_move (sp z)))
    have ds := shift_clm (x := z) (txCLE 3).symm.toContinuousLinearMap
    have dp : ShiftJet sharp (fun y => (clock δ (y 0), sp y + grid k)) z :=
      (ShiftJet.of_jet (ds.fst.post (clock_jet h.margin h.pos _))).prodMk
        (ds.snd.add ShiftJet.const)
    refine (dp.post (stable_jet (f := fun u => surface (f u) δ)
      (h.margin.map param) (h.margin.map box) (by ustd [hf,h.margin])
      (.of_forall fun [_] => isCompact_Icc) (.of_forall fun [_] => compact_box δ)
      (fun n => (hv n).mono fun d => stable_surface d) hl
      ((h.pos.mono fun d => clock_band d _).and hk))).congr ?_
    filter_upwards [he,h.good 0] with _ e d
    rw [← e]
    exact .of_forall fun _ => (panel_per d _ _ k).symm

end Shop

/-! ### Back rays -/

open Bichar

def window (δ : ℝ) := interior (strip δ)

def returnRay (s : Slab) (p : Z) : P := Bichar.ray s.g p.1 p.2 0

def back (s : Slab) (δ : ℝ) (p : Z) : P :=
  returnRay s (clock δ p.1,p.2)

section
variable {δ : ℝ} (h : 0 < δ)
include h

lemma window_band : band δ ⊆ window δ :=
  fun _ ht => mem_interior_iff_mem_nhds.mpr (near_strip h ht)

lemma window_zero : (0 : ℝ) ∈ window δ := window_band h (zero_band h)

lemma window_clock (t) : clock δ t ∈ window δ := window_band h (clock_band h _)

end

section
variable {s : Slab} {δ : ℝ} {p : Z} (hs : s.Good 2 δ)
include hs

lemma torus : Torus (window δ) s.g where
  interval := by rw [window,strip,interior_Icc]; exact ordConnected_Ioo
  regular := by
    intro z hz
    have e := (continuous_apply 0 |>.tendsto z) (mem_interior_iff_mem_nhds.mp hz)
    have sol := hs.solves (mem_of_mem_nhds e)
    exact ⟨cd_rawmetric sol.cd,mem_of_superset e fun _ hx => (hs.solves hx).sliced⟩
  per t _ x k := congrArg Raw.metric (hs.per t x k)

lemma ray_ne (ht : p.1 ∈ window δ) (hp : p.2.2 ≠ 0) : (returnRay s p).2 ≠ 0 :=
  ((torus hs).lives ht (window_zero hs.pos) hp).finish.2

lemma back_ne (hp : p.2.2 ≠ 0) : (back s δ p).2 ≠ 0 :=
  ray_ne hs (p := (clock δ p.1,p.2)) (window_clock hs.pos p.1) hp

lemma back_add (hp : p.2.2 ≠ 0) (k : Λ 3) :
    back s δ (p.1,p.2.1 + grid k,p.2.2) = back s δ p + (grid k,0) := by
  rw [Prod.mk_add_mk,add_zero]
  exact (torus hs).ray_add (window_clock hs.pos p.1) (window_zero hs.pos) _ hp k

end

lemma tends_ray {δ} {f : ℝ → Slab} (n : ℕ)
    (hf : Slab.Family f (n+2) δ)
    {l} (hl : l ∈ param δ) {t} (ht : t ∈ window δ) {x : P} (hx : x.2 ≠ 0) :
    TendsCAt n (𝓝[param δ] l) (fun y => returnRay (f y)) (returnRay (f l)) (t,x) := by
  have T {z} (hz : z ∈ param δ) : Torus (window δ) (f z).g :=
    torus ((hf.good (mem_param.mp hz)).mono (by omega) hf.pos le_rfl)
  have h₀ := window_zero hf.pos
  have live := (T hl).lives ht h₀ hx
  have a := (Bichar.good _).tendsCAt_flowMap (l := 𝓝[param δ] l) (k := (n:ℕ∞ω) + 1)
    live (.of_forall fun y => Bichar.good (f y).g) (by simp) (by simp)
  have hw (u) (hu : u ∈ uIcc t 0) := (T hl).interval.uIcc_subset ht h₀ hu
  have hid := tendsCAt_id (x := (t,x)) (l := 𝓝[param δ] l) (n := (n:ℕ∞ω)+1)
  refine ((hid.fst.prodMk (hid.snd.prodMk (tendsCAt_fixed (c := (0:ℝ))))).andThen
    (a ?_ ?_).1).of_le (by simp)
  · intro u hu
    have e := (live.sub hu).finish
    refine (eventually_prod_iff.mpr
      ⟨_,self_mem_nhdsWithin,_,inter_mem (continuous_fst.continuousAt
        (isOpen_interior.mem_nhds (hw u hu))) ((continuous_snd.snd).continuousAt.eventually_ne e.2),?_⟩)
    rintro b hb y ⟨hy,hne⟩
    exact ⟨(T hb).reg hy _,hne⟩
  · intro u hu
    have e := (live.sub hu).finish
    apply tends_field _ e.1.sliced e.2
    apply tends_slice
    have m := hf.cd (mem_param.mp hl)
      (z := tx u (Bichar.ray (f l).g t x u).1) (show u ∈ strip δ from interior_subset (hw u hu))
    rw [show ((n+2:ℕ):ℕ∞ω) = (n:ℕ∞ω)+1+1 by rw [Nat.cast_add,add_assoc]; rfl] at m
    exact cd_rawmetric m

def shell (δ : ℝ) : Set Z :=
  band δ ×ˢ (Metric.closedBall 0 1 ×ˢ {p | rad p = 1})

lemma compact_shell (δ) : IsCompact (shell δ) :=
  isCompact_Icc.prod ((isCompact_closedBall ..).prod (isCompact_rad_eq _))

lemma ne_unit {p : V 3} (hp : rad p = 1) : p ≠ 0 :=
  rad_pos_iff.mp (hp.symm ▸ zero_lt_one)

lemma Shop.back_jet {s : Hy Slab} {δ : Hy ℝ} (h : Shop s δ) {z : Hy Z} (hz : Ev (rad z.2.2 = 1)) :
    ShiftJet sharp (back s δ) z ∧ Halo 2 {p | p ≠ 0} (back s δ z).2 := by
  obtain ⟨f,l,hf,hv,hl,he⟩ := h.family
  obtain ⟨k,hk⟩ := ev_exists.mp (.of_forall (grid_move z.2.1))
  have stable (n) : Ev (Stable n (param δ) (shell δ) (fun u => returnRay (f u))) :=
    (hv (n+2)).mono fun d _ a _ b => tends_ray n d a (window_band d.pos b.1) (ne_unit b.2.2)
  let g : Hy (Z → Z) := fun y => (clock δ y.1,y.2.1 + grid k,y.2.2)
  have hg : ShiftJet sharp g z :=
    (ShiftJet.of_jet (ShiftJet.id.fst.post (clock_jet h.margin h.pos _))).prodMk
      ((ShiftJet.id.snd.fst.add ShiftJet.const).prodMk ShiftJet.id.snd.snd)
  have hm : Ev (g z ∈ shell δ) :=
    (h.pos.mono fun d => clock_band d _).and (hk.and hz)
  have e : Ev (∀ᶠ y in 𝓝 z, returnRay (f l) (g y) = back s δ y + (grid k,0)) := by
    filter_upwards [he,h.good 2,hz] with _ e d b
    rw [← e]
    filter_upwards [continuous_snd.snd.continuousAt.eventually_ne (ne_unit b)] with y hy
    exact back_add d hy k
  constructor
  · have dj := hg.post (stable_jet (h.margin.map param) (h.margin.map shell) (by ustd [hf])
      (.of_forall fun [_] => isCompact_Icc) (.of_forall fun [_] => compact_shell _)
      stable hl hm)
    refine AllJetAt.congr (ShiftJet.of_jet dj) ?_
    filter_upwards [e] with _ e'
    filter_upwards [e'] with y ey
    rw [ey,e'.self_of_nhds,add_sub_add_right_eq_sub]
  · let S : Hy (Set (V 3)) := (fun p => (returnRay (f p.1) p.2).2) '' (param δ ×ˢ shell δ)
    refine Halo.of_compact_subset (t := S) (by unfold S; ustd [hf,h.margin]) ?_ ?_ ?_
    · filter_upwards [stable 0] with _ d
      exact (isCompact_Icc.prod (compact_shell _)).image_of_continuousOn d.cont.snd
    · filter_upwards [hv 2] with _ d
      rintro _ ⟨⟨u,p⟩,⟨a,b⟩,rfl⟩
      exact ray_ne (d.good (mem_param.mp a)) (window_band d.pos b.1) (ne_unit b.2.2)
    · filter_upwards [hl, hm,e] with _ a b c
      exact ⟨(l,g z),⟨a,b⟩,(congrArg Prod.snd c.self_of_nhds).trans (add_zero _)⟩

end Studio

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F
