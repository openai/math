module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Coeff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.FourierAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreTube
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

/-!
# Transport on the TT screen

The TT projection of `TOp` on TT sections is an ordinary transport
operator along the rays for aligned coframes. The subprincipal current
identity gives a flux conservation law. After conjugation by a ray
density we get skew (rotation) transport; thus propagation can be written
by ordinary line integrals. Here we prove the exact algebraic and
differential statements.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open SmoothBranching.Ultra _root_.Matrix _root_.Filter _root_.Set SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4
local notation "M" => Mat 4 4
local notation "D" => Mat 10 10
open scoped _root_.Matrix

/-! ## Spin

Canonical quarter-turn on TT, using the orientation of the screen.
We only need that the spin formula here makes a smooth global choice.
-/

def skewCross (w : V 3) : M := matOf (fun x => tx 0 (crossProduct w (sp x)))

def spin (w : V 3) : D :=
  matOf (fun h => ten (skewCross w * mat (tt w *ᵥ h)))

lemma skewCross_mulVec (w : V 3) (x : X) :
    skewCross w *ᵥ x = tx 0 (w ⨯₃ sp x) :=
  matOf_mulVec _ (fun _ _ => by rw [sp_add,map_add,← tx_add,add_zero])
    (fun _ _ => by rw [sp_smul,map_smul,← tx_smul,mul_zero]) x

lemma spin_mulVec (w : V 3) (h : H) :
    spin w *ᵥ h = ten (skewCross w * mat (tt w *ᵥ h)) :=
  matOf_mulVec _ (fun _ _ => by rw [mulVec_add,map_add,Matrix.mul_add,map_add])
    (fun _ _ => by rw [mulVec_smul,map_smul,Matrix.mul_smul,map_smul]) h

lemma spin_tt {w : V 3} (hw : w ⬝ᵥ w = 1) : spin w * tt w = spin w := by
  refine ext_mulVec fun _ => ?_
  rw [← mulVec_mulVec,spin_mulVec,spin_mulVec,mulVec_mulVec,tt_idem hw]

lemma spin_cd (w : V 3) : ContDiffAt ℝ ∞ spin w := by
  have h : ContDiffAt ℝ ∞ skewCross w := by
    refine smooth_matOf fun x => ?_
    let f := (crossProduct.flip (sp x)).toContinuousLinearMap
    change ContDiffWithinAt ℝ ∞ (fun z => tx 0 (f z)) _ w
    exact contDiffWithinAt_const.tx f.contDiff.contDiffWithinAt
  refine smooth_matOf fun x => ?_
  have ht : ContDiffAt ℝ ∞ tt w := smooth_tt contDiffWithinAt_id
  exact ten.contDiff.contDiffAt.comp w (h.matrix_mul
    (mat.contDiff.contDiffAt.comp w (ht.matrix_mulVec contDiffAt_const)))

namespace ScreenBasis

private lemma find_p (w : V 3) : ∃ p : V 3, p ⬝ᵥ p = 1 ∧ w ⬝ᵥ p = 0 := by
  let f : V 3 →ₗ[ℝ] ℝ :=
    { toFun := fun x => w ⬝ᵥ x
      map_add' := dotProduct_add w
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  have hn : ¬ Function.Injective f := by
    intro e
    have := LinearMap.finrank_le_finrank_of_injective e
    simp [V] at this
  obtain ⟨x,g,h⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt LinearMap.ker_eq_bot.mp hn)
  change w ⬝ᵥ x = 0 at g
  exact ⟨dir x, by rw [← rad_sq,rad_dir h,one_pow], by rw [dir,dotProduct_smul,g,smul_zero]⟩

private lemma split {w p : V 3} (hw : w ⬝ᵥ w = 1) (hp : p ⬝ᵥ p = 1)
    (e : w ⬝ᵥ p = 0) (x : V 3) :
    x - (w ⬝ᵥ x) • w =
      (p ⬝ᵥ x) • p + ((w ⨯₃ p) ⬝ᵥ x) • (w ⨯₃ p) := by
  have h := cross_cross_eq_smul_sub_smul' (w ⨯₃ p) (w ⨯₃ p) x
  rw [cross_dot_cross,hw,hp,e,one_mul,zero_mul,sub_zero,one_smul,
    cross_cross_eq_smul_sub_smul w p x,map_sub,map_smul,map_smul,
    cross_cross_eq_smul_sub_smul,cross_cross_eq_smul_sub_smul,hw,hp,e,
    dotProduct_comm p w,e,zero_smul,zero_sub,zero_smul,sub_zero,one_smul,one_smul,smul_neg] at h
  linear_combination (norm := abel) h

private lemma vec_mv (p q x : X) : vecMulVec p q *ᵥ x = (q ⬝ᵥ x) • p := by
  rw [vecMulVec_mulVec]
  ext
  exact mul_comm _ _

structure Frame (w : V 3) (p q : X) : Prop where
  ww : w ⬝ᵥ w = 1
  pp : p ⬝ᵥ p = 1
  qq : q ⬝ᵥ q = 1
  pq : p ⬝ᵥ q = 0
  pn : p ⬝ᵥ tx 0 w = 0
  qn : q ⬝ᵥ tx 0 w = 0
  pt : p ⬝ᵥ e₀ = 0
  qt : q ⬝ᵥ e₀ = 0
  cp : skewCross w *ᵥ p = q
  cq : skewCross w *ᵥ q = -p
  complete : Pulse.screen w = vecMulVec p p + vecMulVec q q

variable {w : V 3}

private lemma frame (hw : w ⬝ᵥ w = 1) : ∃ p q, Frame w p q := by
  obtain ⟨p,hp,e⟩ := find_p w
  refine ⟨tx 0 p,tx 0 (w ⨯₃ p),hw,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [tx_dot]; simp [hp]
  · rw [tx_dot,cross_dot_cross]; simp [hw,hp,e]
  · simp [tx_dot]
  · rw [dotProduct_comm,tx_dot]; simp [e]
  · rw [dotProduct_comm,tx_dot]; simp
  · simp [e₀,tx_dot]
  · simp [e₀,tx_dot]
  · rw [skewCross_mulVec,sp_tx]
  · rw [skewCross_mulVec,sp_tx,cross_cross_eq_smul_sub_smul']; simp [hw,e,← tx_neg]
  · refine ext_mulVec fun x => ?_
    rw [← tx_sp x]
    rw [Pulse.screen,sub_mulVec,sub_mulVec,one_mulVec,add_mulVec,vec_mv,vec_mv,vec_mv,vec_mv]
    simp only [e₀,tx_dot,zero_mul,zero_add,zero_dotProduct,add_zero,one_mul,← tx_smul,
      mul_one,smul_zero,mul_zero,← tx_sub,← tx_add,sub_self,sub_zero]
    rw [split hw hp e]

def a (p q : X) : H := ten (vecMulVec p p - vecMulVec q q)
def b (p q : X) : H := ten (vecMulVec p q + vecMulVec q p)

private lemma ma (p q : X) :
    mat (a p q) = vecMulVec p p - vecMulVec q q :=
  mat_ten_of_isSymm (by rw [Matrix.IsSymm,transpose_sub,transpose_vecMulVec,transpose_vecMulVec])

private lemma mb (p q : X) :
    mat (b p q) = vecMulVec p q + vecMulVec q p :=
  mat_ten_of_isSymm (by rw [Matrix.IsSymm,transpose_add,transpose_vecMulVec,
    transpose_vecMulVec,add_comm])

namespace Frame

variable {p q : X} (f : Frame w p q)
include f

private lemma qp : q ⬝ᵥ p = 0 := (dotProduct_comm ..).trans f.pq

private lemma tta : TT w (a p q) := by
  constructor <;> rw [ma]
  · rw [sub_mulVec,vec_mv,vec_mv,f.pt,f.qt,zero_smul,zero_smul,sub_self]
  · rw [sub_mulVec,vec_mv,vec_mv,f.pn,f.qn,zero_smul,zero_smul,sub_self]
  · rw [trace_sub,trace_vecMulVec,trace_vecMulVec,f.pp,f.qq,sub_self]

private lemma ttb : TT w (b p q) := by
  constructor <;> rw [mb]
  · rw [add_mulVec,vec_mv,vec_mv,f.pt,f.qt,zero_smul,zero_smul,add_zero]
  · rw [add_mulVec,vec_mv,vec_mv,f.pn,f.qn,zero_smul,zero_smul,add_zero]
  · rw [trace_add,trace_vecMulVec,trace_vecMulVec,f.pq,f.qp,add_zero]

private lemma spin_a : spin w *ᵥ a p q = b p q := by
  rw [spin_mulVec,f.tta.tt_eq,ma,Matrix.mul_sub,mul_vecMulVec,mul_vecMulVec,f.cp,f.cq,
    neg_vecMulVec,sub_neg_eq_add,add_comm]
  rfl

private lemma spin_b : spin w *ᵥ b p q = -a p q := by
  rw [spin_mulVec,f.ttb.tt_eq,mb,Matrix.mul_add,mul_vecMulVec,mul_vecMulVec,f.cp,f.cq,
    neg_vecMulVec,← sub_eq_add_neg,a,← map_neg,neg_sub]

variable {h : H}
omit f in
private lemma dl (u v : X) : (mat h * vecMulVec u v).trace = bil (mat h) v u := by
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]; rfl

omit f in
private lemma vv (u v : X) :
    vecMulVec u u * (mat h * vecMulVec v v) = bil (mat h) u v • vecMulVec u v := by
  rw [mul_vecMulVec,mul_vecMulVec,vec_mv,smul_vecMulVec]; rfl

private lemma trace_free (ht : TT w h) : bil (mat h) q q = -bil (mat h) p p := by
  have e := ht.trace
  rw [← mul_screen ht.time ht.normal, f.complete, Matrix.mul_add,trace_add,dl,dl] at e
  exact eq_neg_of_add_eq_zero_right e

omit f in
private lemma switch (u v : X) : bil (mat h) u v = bil (mat h) v u := by
  rw [bil,bil,dot_mv,(isSymm_mat h).eq,dotProduct_comm]

private lemma expand (ht : TT w h) :
    h = bil (mat h) p p • a p q + bil (mat h) p q • b p q := by
  apply mat_injective
  conv_lhs =>
    rw [← screen_mul (isSymm_mat h) ht.time ht.normal,← mul_screen ht.time ht.normal,
      f.complete,Matrix.mul_add (mat h),Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
  rw [vv,vv,vv,vv,f.trace_free ht, switch q p, map_add,map_smul,map_smul,ma,mb,smul_sub,
    smul_add,neg_smul]
  abel

private lemma key_a (ht : TT w h) : bil W h (a p q) = 2 * bil (mat h) p p := by
  rw [bil_W,ma,Matrix.mul_sub,trace_sub,dl,dl,f.trace_free ht,sub_neg_eq_add,two_mul]

omit f in
private lemma key_b : bil W h (b p q) = 2 * bil (mat h) p q := by
  rw [bil_W,mb,Matrix.mul_add,trace_add,dl,dl,switch q p,two_mul]

private lemma ga : bil W (a p q) (a p q) = 2 := by
  rw [f.key_a f.tta,ma,bil,sub_mulVec,vec_mv,vec_mv,f.pp,f.qp,zero_smul,sub_zero,one_smul,
    f.pp,mul_one]

private lemma gb : bil W (b p q) (b p q) = 2 := by
  rw [key_b,mb,bil,add_mulVec,vec_mv,vec_mv,f.qq,f.pq,zero_smul,add_zero,one_smul,f.pp,
    mul_one]

omit f in
private lemma rank_one_mv (u v h : H) :
    vecMulVec u (W *ᵥ v) *ᵥ h = bil W h v • u := by
  rw [vecMulVec_mulVec,dotProduct_comm]
  ext
  exact mul_comm _ _

private lemma doubled :
    (2 : ℝ) • tt w = vecMulVec (a p q) (W *ᵥ a p q) + vecMulVec (b p q) (W *ᵥ b p q) := by
  refine ext_mulVec fun h => ?_
  have th := tt_TT f.ww h
  rw [smul_mulVec,add_mulVec,rank_one_mv,rank_one_mv]
  conv_rhs =>
    enter [1,1]
    rw [← f.tta.tt_eq,← tt_selfadjoint]
  conv_rhs =>
    enter [2,1]
    rw [← f.ttb.tt_eq,← tt_selfadjoint]
  rw [f.key_a th, key_b,mul_smul,mul_smul,← smul_add,← f.expand th]

private lemma rank : (tt w).trace = 2 := by
  have e := congrArg trace f.doubled
  rw [trace_smul,smul_eq_mul,trace_add,trace_vecMulVec,trace_vecMulVec,← bil,← bil,
    f.ga,f.gb] at e
  exact mul_left_cancel₀ two_ne_zero (e.trans (by norm_num))

private lemma classify {U : D}
    (hl : tt w * U = U) (hr : U * tt w = U)
    (hk : ∀ h, TT w h → bil W (U *ᵥ h) h = 0) :
    ∃ k : ℝ, U = k • spin w := by
  let ua := U *ᵥ a p q
  let ub := U *ᵥ b p q
  let k := bil (mat ua) p q
  have ht (h : H) : TT w (U *ᵥ h) := by
    rw [← hl,← mulVec_mulVec]; exact tt_TT f.ww _
  have ka := hk _ f.tta
  have kb := hk _ f.ttb
  have both : bil W ub (a p q) = -bil W ua (b p q) := by
    have e := hk _ (f.tta.add f.ttb)
    rw [mulVec_add,bil,add_dotProduct,mulVec_add,dotProduct_add,dotProduct_add,
      ← bil,ka,zero_add] at e
    unfold bil at kb
    rw [kb,add_zero] at e
    exact eq_neg_of_add_eq_zero_right e
  rw [f.key_a (ht _)] at ka
  rw [key_b] at kb
  have pair : bil (mat ub) p p = -k :=
    mul_left_cancel₀ two_ne_zero (by rw [← f.key_a (ht _),both,key_b,mul_neg])
  have A : ua = k • b p q := by
    calc
      ua = _ := f.expand (ht _)
      _ = k • b p q := by rw [mul_eq_zero.mp ka |>.resolve_left two_ne_zero,zero_smul,zero_add]
  have B : ub = k • -a p q := by
    calc
      ub = _ := f.expand (ht _)
      _ = k • -a p q := by
        rw [pair,mul_eq_zero.mp kb |>.resolve_left two_ne_zero,zero_smul,add_zero,neg_smul,smul_neg]
  refine ⟨k,ext_mulVec fun h => ?_⟩
  rw [← hr,← mulVec_mulVec,smul_mulVec,← spin_tt f.ww,← mulVec_mulVec,
    f.expand (tt_TT f.ww h),mulVec_add,mulVec_add]
  simp only [mulVec_smul,f.spin_a,f.spin_b]
  unfold ua at A; unfold ub at B
  rw [A,B,smul_comm _ k,smul_comm _ k,smul_add]

end Frame
end ScreenBasis

section
open ScreenBasis
variable {w : V 3} (hw : w ⬝ᵥ w = 1)
include hw

lemma trace_tt : (tt w).trace = 2 :=
  let ⟨_,_,f⟩ := frame hw; f.rank

lemma tt_spin : tt w * spin w = spin w := by
  obtain ⟨p,q,f⟩ := frame hw
  refine ext_mulVec fun h => ?_
  rw [← mulVec_mulVec,← spin_tt hw,← mulVec_mulVec,f.expand (tt_TT hw h)]
  simp only [mulVec_add,mulVec_smul,f.spin_a,f.spin_b,mulVec_neg,f.tta.tt_eq,f.ttb.tt_eq]

lemma spin_sq : spin w * spin w = -tt w := by
  obtain ⟨p,q,f⟩ := frame hw
  refine ext_mulVec fun h => ?_
  rw [← mulVec_mulVec,neg_mulVec]
  conv_lhs => enter [2]; rw [← spin_tt hw,← mulVec_mulVec]
  rw [f.expand (tt_TT hw h)]
  simp only [mulVec_add,mulVec_smul,f.spin_a,f.spin_b,mulVec_neg,smul_neg,neg_add]

lemma skew_eq_spin {U : D}
    (hl : tt w * U = U) (hr : U * tt w = U)
    (hk : ∀ h, TT w h → bil W (U *ᵥ h) h = 0) :
    U = (-(spin w * U).trace / 2) • spin w := by
  obtain ⟨_,_,f⟩ := frame hw
  obtain ⟨k,rfl⟩ := f.classify hl hr hk
  rw [Matrix.mul_smul,spin_sq hw,smul_neg,trace_neg,neg_neg,trace_smul,trace_tt hw,smul_eq_mul,
    mul_div_cancel_right₀ _ two_ne_zero]

end

/-- Positive screen rotation (projected to TT). -/
def rot (w : V 3) (θ : ℝ) : D := Real.cos θ • tt w + Real.sin θ • spin w

lemma rot_zero (w : V 3) : rot w 0 = tt w := by simp [rot]

section
variable {w : V 3} (hw : w ⬝ᵥ w = 1)
include hw

lemma tt_rot (θ : ℝ) : tt w * rot w θ = rot w θ := by
  simp only [rot,Matrix.mul_add,Matrix.mul_smul,tt_idem hw,tt_spin hw]

lemma rot_tt (θ : ℝ) : rot w θ * tt w = rot w θ := by
  simp only [rot,Matrix.add_mul,Matrix.smul_mul,tt_idem hw,spin_tt hw]

lemma rot_add (θ φ : ℝ) : rot w (θ+φ) = rot w θ * rot w φ := by
  simp only [rot,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,tt_idem hw,
    spin_tt hw,tt_spin hw,spin_sq hw,smul_neg,Real.cos_add,Real.sin_add,sub_smul,add_smul,
    smul_add,smul_smul,mul_comm]
  abel

lemma rot_deriv (θ : ℝ) : HasDerivAt (rot w) (spin w * rot w θ) θ := by
  simp only [rot,Matrix.mul_add,Matrix.mul_smul,spin_tt hw,spin_sq hw,smul_neg]
  rw [add_comm,← neg_smul]
  exact ((Real.hasDerivAt_cos θ).smul_const _).add ((Real.hasDerivAt_sin θ).smul_const _)

end

/-! ## Crossing, projection and complementary inverse -/

def stretch (S : M) (w : V 3) : ℝ := (S⁻¹ᵀ *ᵥ wick w) 0
def stride (S : M) (w : V 3) : ℝ := (S⁻¹ *ᵥ ray w) 0
def speed (S : M) (w : V 3) : ℝ := stretch S w * stride S w

/-- Inverse of the principal matrix on the complement. -/
def sidecar (S : M) (w : V 3) : D := (stretch S w ^2)⁻¹ • uncross w

structure TracksRay (S : M) (w : V 3) : Prop where
  det : S.det ≠ 0
  unit : w ⬝ᵥ w = 1
  aligned : Prism.Aligned S w

namespace TracksRay

variable {S : M} {w : V 3} (ht : TracksRay S w)
include ht

private lemma cov' : 0 < stretch S w ∧ S⁻¹ᵀ *ᵥ wick w = stretch S w • wick w := by
  obtain ⟨a,p,e⟩ := ht.aligned.cov
  change Sᵀ *ᵥ wick w = a • wick w at e
  have h : S⁻¹ᵀ *ᵥ wick w = a⁻¹ • wick w := by
    rw [eq_inv_smul_iff₀ p.ne',← mulVec_smul,← e,mulVec_mulVec,← transpose_mul,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht.det),transpose_one,one_mulVec]
  rw [stretch,h,Pi.smul_apply, show wick w 0 = 1 from rfl,smul_eq_mul,mul_one]
  exact ⟨inv_pos.mpr p,rfl⟩

private lemma dir' : 0 < stride S w ∧ S⁻¹ *ᵥ ray w = stride S w • ray w := by
  obtain ⟨a,p,e⟩ := ht.aligned.ray
  change S *ᵥ ray w = a • ray w at e
  have h : S⁻¹ *ᵥ ray w = a⁻¹ • ray w := by
    rw [eq_inv_smul_iff₀ p.ne',← mulVec_smul,← e,mulVec_mulVec,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht.det),one_mulVec]
  rw [stride,h,Pi.smul_apply,show ray w 0 = 1 from rfl,smul_eq_mul,mul_one]
  exact ⟨inv_pos.mpr p,rfl⟩

lemma stretch_pos : 0 < stretch S w := ht.cov'.1
lemma stride_pos : 0 < stride S w := ht.dir'.1

lemma speed_pos : 0 < speed S w := mul_pos ht.stretch_pos ht.stride_pos
lemma cov : S⁻¹ᵀ *ᵥ wick w = stretch S w • wick w := ht.cov'.2
lemma dir : S⁻¹ *ᵥ ray w = stride S w • ray w := ht.dir'.2

lemma lead_eq : lead S (wick w) = stretch S w ^2 • Λ 0 (wick w) :=
  lead_aligned ht.cov

lemma lead_tt : lead S (wick w) * tt w = 0 := by
  rw [ht.lead_eq,Matrix.smul_mul,Λ_tt ht.unit,smul_zero]

lemma tt_lead : tt w * lead S (wick w) = 0 := by
  rw [ht.lead_eq,Matrix.mul_smul,tt_Λ ht.unit,smul_zero]

lemma lead_sidecar : lead S (wick w) * sidecar S w = 1 - tt w := by
  rw [ht.lead_eq,sidecar,Matrix.smul_mul,Matrix.mul_smul,Λ_uncross ht.unit,
    smul_inv_smul₀ (pow_ne_zero _ ht.stretch_pos.ne')]

lemma sidecar_lead : sidecar S w * lead S (wick w) = 1 - tt w := by
  rw [ht.lead_eq,sidecar,Matrix.mul_smul,Matrix.smul_mul,uncross_Λ ht.unit,
    smul_inv_smul₀ (pow_ne_zero _ ht.stretch_pos.ne')]

lemma tt_sidecar : tt w * sidecar S w = 0 := by
  rw [sidecar,Matrix.mul_smul,tt_uncross ht.unit,smul_zero]

lemma sidecar_tt : sidecar S w * tt w = 0 := by
  rw [sidecar,Matrix.smul_mul,uncross_tt ht.unit,smul_zero]

lemma flux_tt (i : Ix) :
    tt w * flux S (wick w) i * tt w = (speed S w * ray w i) • tt w := by
  rw [flux_cross ht.det ht.unit ht.cov,ht.dir,Pi.smul_apply,smul_eq_mul,speed,mul_assoc]

end TracksRay

/-! ## Front

Wavefront with null bearings, ruled by straight rays, with factor `area` for
its expansion (transverse area varies like this field squared).
-/

structure Front where
  phase : X → ℝ
  w : X → V 3
  area : X → ℝ

namespace Front

variable (p : Front)

def flow (x : X) (t : ℝ) : X := x + t • ray (p.w x)

def current (x : X) : X := (p.area x ^2)⁻¹ • ray (p.w x)

structure Good (x : X) : Prop where
  unit : ∀ᶠ y in 𝓝 x, p.w y ⬝ᵥ p.w y = 1
  cov : ∀ᶠ y in 𝓝 x, covector p.phase y = wick (p.w y)
  phase : ContDiffAt ℝ 2 p.phase x
  w : ContDiffAt ℝ 1 p.w x
  straight : ∀ᶠ t in 𝓝 (0:ℝ), p.w (p.flow x t) = p.w x
  area : ContDiffAt ℝ 1 p.area x
  positive : 0 < p.area x
  div : ∑ i, pd i (fun y => p.current y i) x = 0

lemma flow_zero (x : X) : p.flow x 0 = x := by simp [flow]

lemma flow_deriv (x : X) : HasDerivAt (p.flow x) (ray (p.w x)) 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (ray (p.w x))).const_add x

lemma flow_tends (x : X) : Tendsto (p.flow x) (𝓝 0) (𝓝 x) := by
  simpa only [ContinuousAt,flow_zero] using (p.flow_deriv x).continuousAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : X} {f : X → E} {a : E}

lemma along_deriv (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t => f (p.flow x t))
      (∑ i, ray (p.w x) i • pd i f x) 0 := by
  have h : HasFDerivAt f (fderiv ℝ f x) (p.flow x 0) := by rw [flow_zero]; exact hf.hasFDerivAt
  rw [← fderiv_apply_eq_sum_pd]
  exact h.comp_hasDerivAt _ (p.flow_deriv x)

variable {p}

lemma div_mul (hp : p.Good x) {f : X → ℝ} (hf : DifferentiableAt ℝ f x)
    (hc : ∀ᶠ t in 𝓝 (0:ℝ), f (p.flow x t) = f x) :
    ∑ i, pd i (fun y => p.current y i * f y) x = 0 := by
  have hr : ContDiffAt ℝ 1 p.current x :=
    ((hp.area.pow 2).inv (pow_ne_zero _ hp.positive.ne')).smul (ray_cd hp.w)
  have hy (i : Fin 4) := (contDiffAt_pi.mp hr i).differentiableAt one_ne_zero
  have e := (p.along_deriv hf).unique ((hasDerivAt_const _ (f x)).congr_of_eventuallyEq hc)
  simp only [pd_fun_mul (hy _) hf,Finset.sum_add_distrib,← Finset.sum_mul,hp.div,zero_mul,zero_add]
  simp only [current,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  simp only [smul_eq_mul] at e
  rw [e,mul_zero]

/-! ## Dressing by half density -/

variable (p) (S : Co)

def rate (x : X) := speed (S x) (p.w x)

/-- Half density along transport. -/
def mass (x : X) := √(density (S x) * p.rate S x) * p.area x

/-- Undo mass normalization and project. -/
def skin (x : X) := (p.mass S x)⁻¹ • tt (p.w x)

/-- Subprincipal matrix on TT after mass conjugation and speed division. -/
def potential (x : X) : D := (p.mass S x / p.rate S x) •
  (tt (p.w x) *
    ((∑ i, flux (S x) (wick (p.w x)) i * pd i (p.skin S) x) +
      sublead S p.phase x * p.skin S x) * tt (p.w x))

/-- Rate of rotation along a ray. -/
def twist (x : X) : ℝ := -(spin (p.w x) * p.potential S x).trace / 2

structure Ride (x : X) : Prop where
  sound : Sound S x
  good : p.Good x
  aligned : ∀ᶠ y in 𝓝 x, Prism.Aligned (S y) (p.w y)

namespace Ride

variable {p S} (h : p.Ride S x)
include h

lemma unit : p.w x ⬝ᵥ p.w x = 1 := h.good.unit.self_of_nhds

lemma cov : covector p.phase x = wick (p.w x) := h.good.cov.self_of_nhds

lemma tracks : TracksRay (S x) (p.w x) := ⟨h.sound.det,h.unit,h.aligned.self_of_nhds⟩

lemma rate_pos : 0 < p.rate S x := h.tracks.speed_pos

lemma density_pos : 0 < density (S x) := abs_pos.mpr h.sound.det

lemma mass_pos : 0 < p.mass S x :=
  mul_pos (Real.sqrt_pos.mpr (mul_pos h.density_pos h.rate_pos)) h.good.positive

lemma mass_cd : ContDiffAt ℝ 1 (p.mass S) x := by
  have hs : ContDiffAt ℝ 1 S x := h.sound.cd.of_le (by decide)
  have hi := hs.matrix_inv h.sound.det
  have hr : ContDiffAt ℝ 1 (p.rate S) x :=
    (contDiffAt_pi.mp (hi.matrix_transpose.matrix_mulVec (wick_cd h.good.w)) 0).mul
      (contDiffAt_pi.mp (hi.matrix_mulVec (ray_cd h.good.w)) 0)
  have hd : ContDiffAt ℝ 1 (fun y => density (S y)) x :=
    smooth_abs hs.matrix_det h.sound.det
  exact ((hd.mul hr).sqrt (mul_pos h.density_pos h.rate_pos).ne').mul h.good.area

lemma skin_diff : DifferentiableAt ℝ (p.skin S) x :=
  ((h.mass_cd.inv h.mass_pos.ne').smul (smooth_tt h.good.w)).differentiableAt one_ne_zero

lemma tt_skin : tt (p.w x) * p.skin S x = p.skin S x := by
  rw [skin,Matrix.mul_smul,tt_idem h.unit]

lemma tt_potential : tt (p.w x) * p.potential S x = p.potential S x := by
  rw [potential,Matrix.mul_smul,← mul_assoc,← mul_assoc,tt_idem h.unit]

lemma potential_tt : p.potential S x * tt (p.w x) = p.potential S x := by
  rw [potential,Matrix.smul_mul,mul_assoc,tt_idem h.unit]

lemma tt_flux_skin (i : Ix) :
    tt (p.w x) * flux (S x) (wick (p.w x)) i * p.skin S x =
      (p.mass S x)⁻¹ • p.rate S x • ray (p.w x) i • tt (p.w x) := by
  rw [skin,Matrix.mul_smul,h.tracks.flux_tt,mul_smul]; rfl

private lemma action {v : Fabric} (hv : DifferentiableAt ℝ v x) {d : H}
    (hd : HasDerivAt (fun t => v (p.flow x t)) d 0) (ht : TT (p.w x) (v x)) :
    (p.mass S x / p.rate S x) •
        (tt (p.w x) *ᵥ TOp S p.phase (fun y => p.skin S y *ᵥ v y) x) =
      p.potential S x *ᵥ v x + tt (p.w x) *ᵥ d := by
  have he : (p.mass S x / p.rate S x) * (p.mass S x)⁻¹ * p.rate S x = 1 := by
    field_simp [h.rate_pos.ne',h.mass_pos.ne']
  rw [hd.unique (p.along_deriv hv),potential,smul_mulVec,← mulVec_mulVec,ht.tt_eq,TOp]
  simp only [h.cov,pd_matrix_mulVec h.skin_diff hv,mulVec_add,mulVec_sum,Finset.sum_add_distrib,
    smul_add,Matrix.mul_add,Matrix.mul_sum,add_mulVec,sum_mulVec,mulVec_mulVec]
  simp only [← mul_assoc,h.tt_flux_skin,smul_mulVec,← Finset.smul_sum,mulVec_smul]
  rw [smul_smul,smul_smul,he,one_smul]
  abel

omit h in
private lemma balance_current
    (hc : covector p.phase x = wick (p.w x))
    (ht : TracksRay (S x) (p.w x))
    (v : H) (i : Ix) :
    bil (weightedFlux S p.phase i x) (p.skin S x *ᵥ v) (p.skin S x *ᵥ v) =
      p.current x i * bil W v (tt (p.w x) *ᵥ v) := by
  have e : p.mass S x ^ 2 = density (S x) * speed (S x) (p.w x) * p.area x ^ 2 := by
    rw [mass,mul_pow,density,rate,Real.sq_sqrt (mul_pos (abs_pos.mpr ht.det) ht.speed_pos).le]
  rw [bil,bil,skin,weightedFlux,hc,weight,smul_mulVec,Matrix.smul_mul,smul_mulVec,mulVec_smul]
  rw [smul_dotProduct,dotProduct_smul,dotProduct_smul,dotProduct_comm (tt _ *ᵥ _),dot_mv,
    dotProduct_comm _ v,mulVec_mulVec,
    mulVec_mulVec,← mul_assoc,transpose_tt_W,mul_assoc W,mul_assoc W, ht.flux_tt]
  rw [Matrix.mul_smul,smul_mulVec,dotProduct_smul,mulVec_mulVec,current,Pi.smul_apply]
  simp only [smul_eq_mul]
  rw [mul_left_comm (density _) ((p.mass S x)⁻¹), ← mul_assoc,← pow_two,
    inv_pow,e, mul_inv, mul_inv]
  generalize (p.area x ^ 2)⁻¹ = A
  field_simp [ht.speed_pos.ne',show density (S x) ≠ 0 from (abs_pos.mpr ht.det).ne']

variable [Gravity.API]

private lemma balance (v : H) :
    bil (weight (S x)) (p.skin S x *ᵥ v) (TOp S p.phase (fun y => p.skin S y *ᵥ v) x) = 0 := by
  have he (i : Ix) :
      (fun y => bil (weightedFlux S p.phase i y) (p.skin S y *ᵥ v) (p.skin S y *ᵥ v))
        =ᶠ[𝓝 x] (fun y => p.current y i * bil W v (tt (p.w y) *ᵥ v)) := by
    filter_upwards [h.good.cov,h.good.unit,h.sound.nhds,h.aligned] with y hc hu hs ha
    exact balance_current hc ⟨hs.det,hu,ha⟩ v i
  apply (mul_eq_zero_iff_left two_ne_zero).mp
  rw [← continuity_flux h.sound h.good.phase
    (h.skin_diff.matrix_mulVec (differentiableAt_const v))]
  simp only [(he _).pd_eq]
  apply div_mul h.good
  · have d := (show ContDiffAt ℝ 1 _ _ from smooth_tt h.good.w).differentiableAt one_ne_zero
    exact (differentiableAt_const _).dotProduct
      ((differentiableAt_const _).matrix_mulVec (d.matrix_mulVec (differentiableAt_const _)))
  · exact h.good.straight.mono fun _ h => by rw [h]

lemma potential_eq : p.potential S x = p.twist S x • spin (p.w x) := by
  refine skew_eq_spin h.unit h.tt_potential h.potential_tt ?_
  intro v hv
  have e := h.balance v
  let g := TOp S p.phase (fun y => p.skin S y *ᵥ v) x
  change bil _ _ g = 0 at e
  rw [skin,smul_mulVec,hv.tt_eq,bil,weight,smul_mulVec,smul_dotProduct,dotProduct_smul,
    smul_eq_zero_iff_right (inv_ne_zero h.mass_pos.ne'),smul_eq_zero_iff_right h.density_pos.ne',
    ← bil] at e
  have eq := h.action (differentiableAt_const v) (hasDerivAt_const ..) hv
  rw [mulVec_zero,add_zero] at eq
  rw [bil,dot_mv,transpose_W,dotProduct_comm _ v,← eq,mulVec_smul,dotProduct_smul,← bil,
    ← tt_selfadjoint,hv.tt_eq,e,smul_zero]

end Ride

/-- Encode a field by its mass-normalized components in rotating variables. -/
def reading (θ : X → ℝ) (f : Fabric) : Fabric :=
  fun x => rot (p.w x) (θ x) *ᵥ (p.mass S x • f x)

/-- Encode a source for integration. -/
def postmark (θ : X → ℝ) (q : Fabric) : Fabric :=
  fun x => rot (p.w x) (θ x) *ᵥ ((p.mass S x / p.rate S x) • q x)

/-- Decode after integration. -/
def play (θ : X → ℝ) (g : Fabric) : Fabric :=
  fun x => (p.mass S x)⁻¹ • (rot (p.w x) (-θ x) *ᵥ g x)

variable {p S} {θ : X → ℝ} {f g q : Fabric}

lemma play_tt (hw : p.w x ⬝ᵥ p.w x = 1) :
    TT (p.w x) (p.play S θ g x) := by
  have h : tt (p.w x) *ᵥ p.play S θ g x = p.play S θ g x := by
    rw [play,mulVec_smul,mulVec_mulVec,tt_rot hw]
  rw [← h]; exact tt_TT hw _

lemma reading_play (hw : p.w x ⬝ᵥ p.w x = 1) (hm : p.mass S x ≠ 0) :
    p.reading S θ (p.play S θ g) x = tt (p.w x) *ᵥ g x := by
  rw [reading,play,smul_inv_smul₀ hm,mulVec_mulVec,← rot_add hw,add_neg_cancel,rot_zero]

lemma play_reading (hw : p.w x ⬝ᵥ p.w x = 1) (hm : p.mass S x ≠ 0) :
    p.play S θ (p.reading S θ f) x = tt (p.w x) *ᵥ f x := by
  rw [play,reading,mulVec_mulVec,mulVec_smul]
  rw [inv_smul_smul₀ hm,← rot_add hw, neg_add_cancel, rot_zero]

end Front

lemma top_congr {x : X} {f g : Fabric} (S : Co) (s : X → ℝ) (he : f =ᶠ[𝓝 x] g) :
    TOp S s f x = TOp S s g x := by
  simp only [TOp,he.eq_of_nhds,he.pd_eq]

lemma spin_comm_rot {w : V 3} (hw : w ⬝ᵥ w = 1) (θ : ℝ) :
    spin w * rot w θ = rot w θ * spin w := by
  simp only [rot,Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,spin_tt hw,
    tt_spin hw]

namespace Front.Ride

variable {p : Front} {S : Co} {θ : X → ℝ} {f g q : Fabric} {x : X} (h : p.Ride S x)
include h

lemma mark_eq :
    p.postmark S θ f x = p.postmark S θ g x ↔
      tt (p.w x) *ᵥ f x = tt (p.w x) *ᵥ g x := by
  rw [postmark,postmark,mulVec_smul,mulVec_smul,
    smul_right_inj (div_ne_zero h.mass_pos.ne' h.rate_pos.ne')]
  constructor
  · intro e
    have := congrArg (rot (p.w x) (-θ x) *ᵥ ·) e
    simpa only [mulVec_mulVec, ← rot_add h.unit, neg_add_cancel, rot_zero] using this
  · intro e
    have := congrArg (rot (p.w x) (θ x) *ᵥ ·) e
    simpa only [mulVec_mulVec,rot_tt h.unit] using this

variable [Gravity.API] (ht : HasDerivAt (fun t => θ (p.flow x t)) (p.twist S x) 0)
include ht

lemma propagate (hf : DifferentiableAt ℝ f x)
    (hw : ∀ᶠ y in 𝓝 x, TT (p.w y) (f y)) :
    HasDerivAt (fun t => p.reading S θ f (p.flow x t))
      (p.postmark S θ (TOp S p.phase f) x) 0 := by
  let v : Fabric := fun y => p.mass S y • f y
  have he : (fun y => p.skin S y *ᵥ v y) =ᶠ[𝓝 x] f := by
    filter_upwards [hw,h.mass_cd.continuousAt.eventually_ne h.mass_pos.ne'] with y hw hn
    rw [skin,smul_mulVec]; unfold v; rw [mulVec_smul,hw.tt_eq,inv_smul_smul₀ hn]
  have hv : DifferentiableAt ℝ v x := (h.mass_cd.differentiableAt one_ne_zero).smul hf
  have ha := h.action hv (p.along_deriv hv) (hw.self_of_nhds.smul _)
  rw [top_congr _ _ he,h.potential_eq] at ha
  have rd : HasDerivAt (fun t => rot (p.w (p.flow x t)) (θ (p.flow x t)))
      (p.twist S x • (rot (p.w x) (θ x) * spin (p.w x))) 0 := by
    have hr := (rot_deriv h.unit _).scomp _ ht
    rw [flow_zero,spin_comm_rot h.unit] at hr
    exact hr.congr_of_eventuallyEq
      (h.good.straight.mono fun _ e => by simp only [Function.comp_apply,e])
  rw [postmark]
  rw [← rot_tt h.unit,← mulVec_mulVec,mulVec_smul (tt _),ha,mulVec_add,mulVec_mulVec,
    Matrix.mul_smul,mulVec_mulVec,rot_tt h.unit]
  have h' := rd.matrix_mulVec (p.along_deriv hv)
  rw [flow_zero] at h'
  exact h'

lemma solution
    (hg : HasDerivAt (fun t => g (p.flow x t)) (p.postmark S θ q x) 0)
    (hf : DifferentiableAt ℝ (p.play S θ g) x) :
    tt (p.w x) *ᵥ TOp S p.phase (p.play S θ g) x = tt (p.w x) *ᵥ q x := by
  apply (h.mark_eq (θ := θ)).mp
  refine (h.propagate ht hf (h.good.unit.mono fun _ hu => play_tt hu)).unique ?_
  have h' := (hasDerivAt_const _ (tt (p.w x))).matrix_mulVec hg
  rw [zero_mulVec,zero_add,show tt (p.w x) *ᵥ p.postmark S θ q x = p.postmark S θ q x by
    rw [postmark,mulVec_mulVec,tt_rot h.unit]] at h'
  refine h'.congr_of_eventuallyEq ?_
  have hm := h.mass_cd.continuousAt.eventually_ne h.mass_pos.ne'
  filter_upwards [h.good.straight,(p.flow_tends x).eventually (h.good.unit.and hm)]
    with t e ⟨hu,hm⟩
  rw [reading_play hu hm,e]

end Front.Ride

/-! ## The two fronts -/

def fan (h : Half) : Front := ⟨s h, bearing h, ρ⟩
def sheet (w : V 3) : Front := ⟨Profile.U w, fun _ => w, fun _ => 1⟩

lemma fan_flow (h : Half) (x : X) (t : ℝ) :
    (fan h).flow x t = put h (s h x) (ρ x + h.sign * t) (bearing h x) := by
  change x + t • ray (bearing h x) = _
  conv_lhs => enter [1]; rw [← put_s h x]
  rw [put,ray,← tx_smul,mul_one,← tx_add,← add_smul,put,mul_add,
    ← mul_assoc,← pow_two,sign_sq,one_mul,add_assoc]

variable {x : X}

lemma covector_s (h : Half) (hx : 0 < ρ x) :
    covector (s h) x = wick (bearing h x) := by
  ext i
  simp only [covector,pd,fderiv_s h hx,dotProduct_single,mul_one,wick]

lemma pd_ρ_time (hx : 0 < ρ x) : pd 0 ρ x = 0 := by
  rw [pd,fderiv_ρ hx,← e₀_single,e₀,sp_tx,dotProduct_zero]

lemma pd_ρ_space (hx : 0 < ρ x) (i : Fin 3) :
    pd i.succ ρ x = (ρ x)⁻¹ * x i.succ := by
  have e : sp (Pi.single i.succ 1 : X) = Pi.single i 1 := by ext; simp [sp,Pi.single_apply]
  rw [pd,fderiv_ρ hx,e,dotProduct_single,mul_one]
  rfl

private lemma pd_inv_power (hx : 0 < ρ x) (n : ℕ) (i : Fin 4) :
    pd i (fun y => (ρ y ^ (n+1))⁻¹) x =
      (-(n+1) / ρ x ^ (n+2)) * pd i ρ x := by
  let f : ℝ → ℝ := fun t => (t ^ (n+1))⁻¹
  have d : HasDerivAt f (-(n+1) / ρ x ^ (n+2)) (ρ x) := by
    convert! ((hasDerivAt_pow (n+1) (ρ x)).inv (pow_ne_zero _ hx.ne')) using 1
    simp only [Nat.add_one_sub_one,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  change pd i (f ∘ ρ) x = _
  rw [pd_comp d.differentiableAt ((smooth_ρ hx).differentiableAt one_ne_zero),
    d.hasFDerivAt.fderiv]
  exact mul_comm ..

private lemma fan_radiance (h : Half) (i : Fin 3) (x : X) :
    (fan h).current x i.succ = h.sign * ((ρ x ^ 3)⁻¹ * x i.succ) := by
  change (ρ x ^ 2)⁻¹ • ray (bearing h x) i.succ = _
  rw [smul_eq_mul,ray,tx_succ,bearing,Pi.smul_apply,dir,Pi.smul_apply]
  change (ρ x ^ 2)⁻¹ * (h.sign * ((ρ x)⁻¹ * x i.succ)) = _
  simp only [← inv_pow]; ring

private lemma fan_div (h : Half) (hx : 0 < ρ x) :
    ∑ i, pd i (fun y => (fan h).current y i) x = 0 := by
  have ct : pd 0 (fun y => (fan h).current y 0) x = 0 := by
    change pd 0 (fun y => (ρ y ^ (1+1))⁻¹ * 1) x = _
    simp only [mul_one,pd_inv_power hx 1,pd_ρ_time hx,mul_zero]
  have cs (i : Fin 3) :
      pd i.succ (fun y => (fan h).current y i.succ) x =
        h.sign * ((-3 / ρ x ^5) * (x i.succ * x i.succ) + (ρ x ^ 3)⁻¹) := by
    have d : DifferentiableAt ℝ (fun y => (ρ y ^ 3)⁻¹) x :=
      (((smooth_ρ hx).differentiableAt one_ne_zero).pow 3).inv (pow_ne_zero _ hx.ne')
    simp only [fan_radiance]
    rw [pd_const_mul,pd_fun_mul d (by fun_prop),pd_proj,ite_eq_left rfl,mul_one]
    have de := pd_inv_power hx 2 i.succ
    norm_num at de
    rw [de,pd_ρ_space hx]
    ring
  have sn : ∑ i : Fin 3, x i.succ * x i.succ = ρ x ^ 2 := (rad_sq _).symm
  simp only [Fin.sum_univ_succ,ct,zero_add,cs,← Finset.mul_sum,
    Finset.sum_add_distrib,sn,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  field_simp
  norm_num

lemma fan_good (h : Half) (hx : 0 < ρ x) : (fan h).Good x where
  unit := (continuous_ρ.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ hy => by
    change bearing _ _ ⬝ᵥ bearing _ _ = _
    rw [← rad_sq,rad_bearing h hy,one_pow]
  cov := (continuous_ρ.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ hy => covector_s h hy
  phase := smooth_s h hx
  w := smooth_bearing h hx
  straight := by
    have hv : ∀ᶠ t in 𝓝 (0:ℝ), 0 < ρ x + h.sign * t :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually
        (lt_mem_nhds (by simpa))
    filter_upwards [hv] with t ht
    rw [fan_flow]
    exact bearing_put ht (rad_bearing h hx)
  area := smooth_ρ hx
  positive := hx
  div := fan_div h hx

lemma covector_U (w : V 3) (x : X) : covector (Profile.U w) x = wick w := by
  ext i
  change pd i (fun y => wick w ⬝ᵥ id y) x = _
  rw [pd_dotProduct (differentiableAt_const _) differentiableAt_id,pd_const,zero_dotProduct,
    zero_add,pd_id,dotProduct_single,mul_one]

lemma sheet_good {w : V 3} (hw : w ⬝ᵥ w = 1) (x : X) : (sheet w).Good x where
  unit := .of_forall fun _ => hw
  cov := .of_forall fun _ => covector_U ..
  phase := contDiffAt_const.dotProduct contDiffAt_id
  w := contDiffAt_const
  straight := .of_forall fun _ => rfl
  area := contDiffAt_const
  positive := one_pos
  div := Finset.sum_eq_zero fun i _ => pd_const ((sheet w).current x i)

lemma sublead_U (S : Co) (w : V 3) (x : X) :
    sublead S (Profile.U w) x = -(∑ i, wick w i • lowerOne S i x) := by
  have h (i) : pd i (Profile.U w) = fun _ => wick w i :=
    funext fun _ => congrFun (covector_U ..) i
  simp only [sublead,h,pd_const,zero_smul,Finset.sum_const_zero,neg_zero,zero_sub]

lemma aligned_one (w : V 3) : Prism.Aligned 1 w :=
  ⟨⟨1,one_pos,by simp⟩,⟨1,one_pos,by simp⟩⟩

lemma stretch_one (w : V 3) : stretch 1 w = 1 := by simp [stretch,wick]
lemma stride_one (w : V 3) : stride 1 w = 1 := by simp [stride,ray]
lemma speed_one (w : V 3) : speed 1 w = 1 := by rw [speed,stretch_one,stride_one,mul_one]

lemma Front.ride_flat {p : Front} (h : p.Good x) : p.Ride 1 x :=
  ⟨sound_one x,h,.of_forall fun _ => aligned_one _⟩

lemma Front.mass_flat (p : Front) : p.mass 1 = p.area := by
  funext x
  simp [mass,density,rate,speed_one]

lemma sheet_twist_flat [Gravity.API] [CovarianceAPI] (w : V 3) (x : X) :
    (sheet w).twist 1 x = 0 := by
  have he : (sheet w).skin 1 = fun _ => tt w := by
    funext y; simp [Front.skin,Front.mass_flat,sheet]
  have hl : sublead 1 (sheet w).phase x = 0 := by
    simp [sheet,sublead_U,lowerOne_one]
  simp [Front.twist,Front.potential,hl,he,pd_const]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse
