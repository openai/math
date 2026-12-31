module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorEllSSGraded
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Stationary operations commute with isometries

Only the covariance of A will be used beyond orthogonal matrices; for
the remaining operators tensoriality under orthogonal matrices is all
we check. The same calculation is used under three transformations
(time translation, inversion and axial rotation).

Also see the end of this file for the final bundling of these results
and `SSGraded` into `ToolsTheory` and `LinearTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Cov
open ZoomCalc AxK Filter Ext Grades
open Cal (Jac niceV niceM)
open Ext.EE.Spot
open scoped Matrix FastAdd

/-! ## Constant orthogonal matrices on pointwise tensors -/

section Algebra
open scoped TensorRing.Gen
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F]
variable (Q : Matrix I I F)

def m (g : Matrix I I F) : Matrix I I F := Qᵀ * g * Q

def m3 (g : I → Matrix I I F) (i : I) : Matrix I I F :=
  m Q (∑ a, Q a i • g a)

def mΓ (g : I → I → I → F) (i j k : I) : F :=
  m3 Q (fun a => Matrix.of (g a)) i j k

def v2 (g : I → I → F) (i : I) : I → F :=
  Qᵀ *ᵥ ∑ a, Q a i • g a

variable (e : Q * Qᵀ = 1)
include e

private lemma cancel (i j) :
    ∑ k, Q i k * Q j k = if i = j then 1 else 0 := by
  rw [← Matrix.one_apply, ← e]; rfl

variable [Algebra ℚ F]
variable (u g h : Matrix I I F) (dg : I → Matrix I I F)
variable (Γ : I → I → I → F) (X : I → F) (dX : I → I → F)

local macro "open_components" : tactic =>
  `(tactic| simp only [m, mΓ, m3, v2, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.of_apply, Matrix.sum_apply, Finset.sum_apply, Matrix.transpose_apply,
    Matrix.smul_apply, Pi.smul_apply, smul_eq_mul])

private lemma r_pair : EE.pair (m Q u) (m Q g) = EE.pair u g := by
  unfold EE.pair
  open_components
  tensor_ring over ℚ [cancel Q e]

private lemma r_rev : EE.rev (m Q g) (m Q u) (m Q h) = m Q (EE.rev g u h) := by
  unfold EE.rev
  rw [r_pair Q e]
  simp only [m, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]

private lemma r_christ :
    EE.christ (m Q u) (m3 Q dg) = mΓ Q (EE.christ u dg) := by
  funext i j k
  unfold EE.christ
  open_components
  tensor_ring over ℚ [cancel Q e]

private lemma r_lie :
    EE.lieCov (Qᵀ *ᵥ X) (v2 Q dX) (m Q g) (m3 Q dg) =
      m Q (EE.lieCov X dX g dg) := by
  ext i j
  unfold EE.lieCov
  open_components
  tensor_ring over ℚ [cancel Q e]

private lemma r_div :
    EE.divCov (m Q u) (mΓ Q Γ) (m Q g) (m3 Q dg) =
      Qᵀ *ᵥ EE.divCov u Γ g dg := by
  funext i
  unfold EE.divCov EE.nabla
  open_components
  tensor_ring over ℚ [cancel Q e]

def symD (Γ : I → I → I → F) (X : I → F) (dX : I → I → F) : Matrix I I F :=
  Matrix.of fun i j => EE.half * (EE.nablaCov Γ X dX i j + EE.nablaCov Γ X dX j i)

private lemma r_symD :
    symD (mΓ Q Γ) (Qᵀ *ᵥ X) (v2 Q dX) = m Q (symD Γ X dX) := by
  ext i j
  unfold symD EE.nablaCov
  open_components
  tensor_ring over ℚ [cancel Q e]

end Algebra

variable [Zoom]
variable {p : Pilot} {w : ℝ}
variable {f : Vec} {Q : KMat 4 4} {x : KV 4}
variable {h h' : Ten} {v v' : Vec}

/-! ## Germ at one point -/

section Point
variable [Cal.ZoomTheory]

private theorem A_point [EE.Theory] (hf : niceV f x) (hj : ∀ x, Jac f x = Q)
    (hd : Q.det ≠ 0) (hg : IsMetricAt p.g (f x))
    (eg : p.g =ᶠ[nhdsZ x] fun y => m Q (p.g (f y)))
    (hh : IsSymmAt h (f x)) (eh : h' =ᶠ[nhdsZ x] fun y => m Q (h (f y))) :
    A p h' x = m Q (A p h (f x)) := by
  have hc : IsChartAt f x := ⟨hf, by rwa [hj]⟩
  let p' := {p with g := fun y => m Q (p.g (f y))}
  rw [graded_A.congr (p' := p') eg eh]
  have ha := hc.linEinstein_pull hg hh 0
  unfold EE.Spot.pull at ha
  simp only [jac_self, hj] at ha
  exact ha

private lemma nice_id : niceV (fun y => y) x :=
  fun i => Cal.nice_proj i

private lemma jac_mulVec (Q : KMat 4 4) (x : KV 4) : Jac (fun y => Q *ᵥ y) x = Q := by
  ext i j
  change dv (fun y => Q *ᵥ y) x j i = _
  rw [dv_mulVec (Cal.niceM.const Q) nice_id, dm_const]
  simp [Matrix.mulVec, dotProduct, dv_apply, Cal.D_proj]

theorem A_pull [EE.Theory]
    (hg : IsMetricAt p.g (Q *ᵥ x)) (hd : Q.det ≠ 0)
    (eg : ∀ᶠ y in nhdsZ x, Qᵀ * p.g (Q *ᵥ y) * Q = p.g y)
    (hh : HolAt h (Q *ᵥ x)) (hs : ∀ᶠ y in nhdsZ (Q *ᵥ x), (h y).IsSymm) :
    A p (fun y => Qᵀ * h (Q *ᵥ y) * Q) x = Qᵀ * A p h (Q *ᵥ x) * Q :=
  A_point ((Cal.niceM.const Q).mulVec nice_id) (jac_mulVec Q) hd hg
    (eg.mono fun _ hy => hy.symm) ⟨Cal.niceM_zoom.mpr hh, hs⟩ .rfl

omit [Cal.ZoomTheory] in
private lemma dv_jac (hj : Jac f x = Q) (i j) : dv f x i j = Q j i := by
  rw [← hj]; rfl

private lemma dm_point (hf : niceV f x) (hj : Jac f x = Q)
    (hh : niceM h (f x)) (eh : h' =ᶠ[nhdsZ x] fun y => m Q (h (f y))) :
    dm h' x = m3 Q (dm h (f x)) := by
  have nq : niceM (fun _ => Q) x := .const Q
  have ng := nq.transpose.mul (hh.comp hf)
  rw [← dm_congr (ng.mul nq) eh.symm]
  funext i
  rw [dm_mul ng nq, dm_mul nq.transpose (hh.comp hf), dm_comp hh hf, dm_const, dm_const]
  simp only [Pi.zero_apply, zero_mul, mul_zero, zero_add, add_zero, dv_jac hj]
  rfl

private lemma dv_point (hf : niceV f x) (hj : Jac f x = Q)
    (hv : niceV v (f x)) (ev : v' =ᶠ[nhdsZ x] fun y => Qᵀ *ᵥ v (f y)) :
    dv v' x = v2 Q (dv v (f x)) := by
  have nq : niceM (fun _ => Qᵀ) x := .const _
  rw [← dv_congr (nq.mulVec (hv.comp hf)) ev.symm]
  funext i
  rw [dv_mulVec nq (hv.comp hf), dv_comp hv hf, dm_const]
  simp only [Pi.zero_apply, Matrix.zero_mulVec, zero_add, dv_jac hj]
  rfl

end Point

/-! ## Covariance on the exterior -/

structure TRel (w : ℝ) (f : Vec) (Q : KMat 4 4) (h' h : Ten) : Prop where
  reg : RegAF w h
  rel {x : KV 4} : x ∈ extAF w → h' x = m Q (h (f x))

structure VRel (w : ℝ) (f : Vec) (Q : KMat 4 4) (v' v : Vec) : Prop where
  reg : RegAF w v
  rel {x : KV 4} : x ∈ extAF w → v' x = Qᵀ *ᵥ v (f x)

def Sym (w : ℝ) (h : Ten) : Prop := ∀ x ∈ extAF w, (h x).IsSymm

structure Geometry (p : Pilot) (w : ℝ) : Prop extends RegularPair p w where
  goodAt {x : KV 4} : x ∈ extAF w → IsMetricAt p.g x

structure Motion (p : Pilot) (w : ℝ) (f : Vec) (Q : KMat 4 4) : Prop
    extends Geometry p w where
  nice (x : KV 4) : niceV f x
  jac (x : KV 4) : Jac f x = Q
  ortho : Q * Qᵀ = 1
  maps : Set.MapsTo f (extAF w) (extAF w)
  isometry {x : KV 4} : x ∈ extAF w → p.g x = m Q (p.g (f x))

namespace Motion

variable (M : Motion p w f Q)
include M

private lemma det_ne : Q.det ≠ 0 := by
  intro h
  have e := congrArg Matrix.det M.ortho
  simp [h] at e

private lemma inv_rel (hx : x ∈ extAF w) :
    (p.g x)⁻¹ = m Q (p.g (f x))⁻¹ := by
  rw [M.isometry hx]
  unfold m
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.inv_eq_right_inv M.ortho, Matrix.inv_eq_left_inv M.ortho, mul_assoc]

private lemma g : TRel w f Q p.g p.g := ⟨M.metric, M.isometry⟩

private lemma rev_rel (hx : x ∈ extAF w) (eh : h' x = m Q (h (f x))) :
    reverse p h' x = m Q (reverse p h (f x)) := by
  unfold reverse
  rw [M.inv_rel hx, M.isometry hx, eh, r_rev Q M.ortho]

variable [AFTheory]

theorem rev (hh : TRel w f Q h' h) :
    TRel w f Q (reverse p h') (reverse p h) :=
  ⟨graded_reverse.reg M.toRegularPair hh.reg, fun hx => M.rev_rel hx (hh.rel hx)⟩

private lemma event (hh : TRel w f Q h' h) (hx : x ∈ extAF w) :
    h' =ᶠ[nhdsZ x] fun y => m Q (h (f y)) :=
  mem_of_superset (extAF_mem M.width hx) fun _ => hh.rel

end Motion

variable [AFTheory]

private lemma symmAt (hw : 0 ≤ w) (hh : RegAF w h) (hs : Sym w h)
    (hx : x ∈ extAF w) : IsSymmAt h x :=
  ⟨Cal.niceM_zoom.mpr (hh.holAt hx),
   mem_of_superset (extAF_mem hw hx) (fun _ => hs _)⟩

namespace Motion
variable [Cal.ZoomTheory] (M : Motion p w f Q)
include M

theorem ein [EE.Theory] (hh : TRel w f Q h' h) (hs : Sym w h) :
    TRel w f Q (A p h') (A p h) :=
  ⟨graded_A.reg M.toRegularPair hh.reg, fun hx =>
    A_point (M.nice _) M.jac M.det_ne (M.goodAt (M.maps hx)) (M.event M.g hx)
      (symmAt M.width hh.reg hs (M.maps hx)) (M.event hh hx)⟩

private lemma dm_rel (hh : TRel w f Q h' h) (hx : x ∈ extAF w) :
    dm h' x = m3 Q (dm h (f x)) :=
  dm_point (M.nice _) (M.jac _) (Cal.niceM_zoom.mpr (hh.reg.holAt (M.maps hx))) (M.event hh hx)

private lemma dv_rel (hv : VRel w f Q v' v) (hx : x ∈ extAF w) :
    dv v' x = v2 Q (dv v (f x)) :=
  dv_point (M.nice _) (M.jac _) (Cal.niceV_zoom.mpr (hv.reg.holAt (M.maps hx)))
    (mem_of_superset (extAF_mem M.width hx) fun _ => hv.rel)

private lemma christ_rel (hx : x ∈ extAF w) :
    christ p.g x = mΓ Q (christ p.g (f x)) := by
  unfold christ
  rw [M.inv_rel hx, M.dm_rel M.g hx, r_christ Q M.ortho]

theorem div (hh : TRel w f Q h' h) :
    VRel w f Q (D p h') (D p h) where
  reg := graded_D.reg M.toRegularPair hh.reg
  rel hx := by
    unfold D divCov
    rw [M.inv_rel hx, M.christ_rel hx, hh.rel hx, M.dm_rel hh hx, r_div Q M.ortho]

theorem lie (hv : VRel w f Q v' v) :
    TRel w f Q (L p v') (L p v) where
  reg := graded_L.reg M.toRegularPair hv.reg
  rel hx := by
    unfold L lieCov
    rw [hv.rel hx, M.dv_rel hv hx, M.isometry hx, M.dm_rel M.g hx, r_lie Q M.ortho]

theorem b (hh : TRel w f Q h' h) :
    VRel w f Q (B p h') (B p h) :=
  M.div (M.rev hh)

private lemma symD_rel (hv : VRel w f Q v' v) (hx : x ∈ extAF w) :
    DeT.symD p.g v' x = m Q (DeT.symD p.g v (f x)) := by
  change symD (christ p.g x) (v' x) (dv v' x) = _
  rw [M.christ_rel hx, hv.rel hx, M.dv_rel hv hx, r_symD Q M.ortho]
  rfl

theorem star (hv : VRel w f Q v' v) :
    TRel w f Q (Bstar p v') (Bstar p v) where
  reg := graded_Bstar.reg M.toRegularPair hv.reg
  rel hx := by
    rw [Bstar, Pi.neg_apply, M.rev_rel hx (M.symD_rel hv hx)]
    simp only [Bstar, Pi.neg_apply, m, mul_neg, neg_mul]

theorem app [EE.Theory] (hh : TRel w f Q h' h) (hs : Sym w h) :
    TRel w f Q (App p h') (App p h) where
  reg := graded_App.reg M.toRegularPair hh.reg
  rel hx := by
    simp only [App, Pi.add_apply, (M.ein hh hs).rel hx, (M.star (M.b hh)).rel hx,
      m, mul_add, add_mul]

theorem rough' (hv : VRel w f Q v' v) :
    VRel w f Q (rough p v') (rough p v) where
  reg := graded_rough.reg M.toRegularPair hv.reg
  rel hx := by
    simp only [rough, Pi.smul_apply, (M.div (M.star hv)).rel hx, Matrix.mulVec_smul]

end Motion

/-! ## Symmetry of tensor slots and gauge covariance -/

namespace Geometry

variable [Cal.ZoomTheory] (G : Geometry p w)
include G

theorem ein_symm (hh : RegAF w h) (hs : Sym w h) : Sym w (A p h) := by
  intro x hx
  have hg := G.goodAt hx
  exact IsSymmAt.linEinstein_isSymm ⟨hg.nice, hg.eventually_isSymm⟩ 0
    (symmAt G.width hh hs hx)

section
omit [AFTheory]

theorem lie_symm : Sym w (L p v) := by
  intro x hx
  have hg := G.goodAt hx
  have h := dm_isSymm hg.nice hg.eventually_isSymm
  ext i j
  simp only [L, lieCov, EE.lieCov, Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(h a).apply i j, hg.isSymm.apply i a, hg.isSymm.apply a j, add_right_comm]

theorem rev_symm (hs : Sym w h) : Sym w (reverse p h) :=
  fun _ hx => (hs _ hx).sub ((G.goodAt hx).isSymm.smul _)

theorem star_symm : Sym w (Bstar p v) := by
  have h : Sym w (DeT.symD p.g v) := by
    intro x _
    ext i j
    simp only [Matrix.transpose_apply, DeT.symD, Matrix.of_apply]
    rw [add_comm]
  exact fun _ hx => (G.rev_symm h _ hx).neg

end

theorem app_symm (hh : RegAF w h) (hs : Sym w h) : Sym w (App p h) :=
  fun _ hx => (G.ein_symm hh hs _ hx).add (G.star_symm _ hx)

theorem gauge [EE.Theory]
    (hg : ∀ x ∈ extAF w, ricci p.g x = 0) (hv : RegAF w v) :
    Set.EqOn (A p (L p v)) 0 (extAF w) := by
  intro x hx
  have n := G.goodAt hx
  have e : einstein 0 p.g =ᶠ[nhdsZ x] fun _ => 0 := by
    refine mem_of_superset (extAF_mem G.width hx) (fun y hy => ?_)
    have a := hg y hy
    unfold ricci at a
    simp [einstein, EE.einstein, EE.scalar, a, EE.pair]
  rw [A, L, n.linEinstein_lie _ (Cal.niceV_zoom.mpr (hv.holAt hx))]
  have dm := dm_congr (Cal.niceM.const _) e.symm
  rw [lieCov, eq_of_eventuallyEq_nhdsZ e, ← dm, dm_const]
  ext i j
  simp [EE.lieCov]

end Geometry

/-! ## Three isometries -/

structure Stable (p : Pilot) (w : ℝ) : Prop extends Geometry p w where
  time (t : K) : Motion p w (shiftT t) 1
  flip : Motion p w parity parityM
  turn (z : K) : Motion p w (rot z) (rotM z)
  vacuum : ∀ x ∈ extAF w, ricci p.g x = 0

variable [AxK.Theory]

section
omit [AFTheory]

private lemma flip_m (g : KMat 4 4) : m parityM (parityM * g * parityM) = g := by
  rw [m, transpose_parityM]
  simp only [mul_assoc, parityM_mul_self, mul_one]
  rw [← mul_assoc, parityM_mul_self, one_mul]

private lemma turn_m (z) (g : KMat 4 4) :
    m (rotM z) (rotM z * g * (rotM z)ᵀ) = g := by
  have a : (rotM z)ᵀ * rotM z = 1 := by
    rw [transpose_rotM, ← rotM_add, neg_add_cancel, rotM_zero]
  simp only [m, mul_assoc, a, mul_one]
  rw [← mul_assoc, a, one_mul]

omit [AxK.Theory] in
private lemma maps_rad (h : ∀ x, srad (f x) = srad x) : Set.MapsTo f (extAF w) (extAF w) :=
  fun _ hx => by simpa only [extAF, Set.mem_ofPred_eq, h] using hx

theorem turn_maps (z) : Set.MapsTo (rot z) (extAF w) (extAF w) :=
  maps_rad (srad_rot z)

theorem turn_motion (G : Geometry p w) (z)
    (e : ∀ x ∈ extAF w, p.g x = m (rotM z) (p.g (rot z x))) :
    Motion p w (rot z) (rotM z) where
  toGeometry := G
  nice x := Cal.niceV_zoom.mpr ⟨0, (hol_rot_const z).mono (Set.subset_univ _)⟩
  jac := jac_rot z
  ortho := by rw [transpose_rotM, ← rotM_add, add_neg_cancel, rotM_zero]
  maps := turn_maps z
  isometry := e _

end

theorem stable [KerrK.Theory] [ArcTheory] (hp : Okay p w) : Stable p w := by
  have j := extAF_mono hp.width
  have b := background hp
  have G : Geometry p w :=
    ⟨b.toRegularPair, fun hx =>
      ⟨Cal.niceM_zoom.mpr (b.metric.holAt hx),
       mem_of_superset (extAF_mem b.width hx) (fun _ hy => hp.good.symm _ (j hy)),
       (b.det hx).1.ne⟩⟩
  refine ⟨G, ?_, ?_, ?_, fun _ hx => hp.good.ricci _ (j hx)⟩
  · intro t
    refine ⟨G, ?_, jac_shiftT t, by simp, maps_rad (srad_shiftT t), ?_⟩
    · intro x
      rw [Cal.niceV_zoom, show shiftT t = _ from funext (shiftT_eq_add_smul t)]
      exact HolAt.id.add (.const _)
    · intro x hx
      rw [(hp.good.toric _ (j hx)).time t]
      simp [m]
  · refine ⟨G, fun _ => Cal.niceV_zoom.mpr ⟨0, hol_parity.mono (Set.subset_univ _)⟩,
      jac_parity, ?_, maps_rad srad_parity, ?_⟩
    · rw [transpose_parityM, parityM_mul_self]
    · intro x hx
      rw [show _ = _ from hp.good.even x (j hx), flip_m]
  · intro z
    apply turn_motion G
    intro x hx
    rw [(hp.good.toric _ (j hx)).axial, turn_m]

omit [AFTheory] in
lemma flip_turn (z) : parityM * rotM z = rotM z * parityM := by
  apply Matrix.ext_of_mulVec_single
  simp only [← Matrix.mulVec_mulVec, parityM_mulVec, rotM_mulVec, parity_rot]
  intro i; trivial

theorem flat_turn (hw : 0 ≤ w) (z) : Motion Grades.flat w (rot z) (rotM z) := by
  have b := flat_background hw
  apply turn_motion
  · exact ⟨b.toRegularPair, fun hx =>
      ⟨Cal.niceM_zoom.mpr (b.metric.holAt hx), Eventually.of_forall (fun _ => transpose_keta _),
       (b.det hx).1.ne⟩⟩
  · intro x hx
    have a := flip_turn (-z)
    rw [parityM, neg_mul, mul_neg, neg_inj] at a
    change keta 4 = m (rotM z) (keta 4)
    rw [m, transpose_rotM, ← a, mul_assoc, ← rotM_add, neg_add_cancel, rotM_zero, mul_one]

/-! ## Even and stationary -/

section
omit [AFTheory] [AxK.Theory] in
private lemma t_time (hh : TenOK w h) (t) : TRel w (shiftT t) 1 h h :=
  ⟨hh.toRegAF, fun hx => by rw [hh.sta _ hx t]; simp [m]⟩

omit [AFTheory]
private lemma t_flip (hh : TenOK w h) : TRel w parity parityM h h :=
  ⟨hh.toRegAF, fun hx => by rw [show _ = _ from hh.even _ hx, flip_m]⟩

omit [AxK.Theory] in
private lemma v_time (hv : VecOK w v) (t) : VRel w (shiftT t) 1 v v :=
  ⟨hv.toRegAF, fun hx => by rw [hv.sta _ hx t]; simp⟩

private lemma v_flip (hv : VecOK w v) : VRel w parity parityM v v :=
  ⟨hv.toRegAF, fun hx => by rw [hv.even _ hx, transpose_parityM, parityM_mulVec, parity_parity]⟩

private lemma ten (hs : Sym w h) (ht : ∀ t, TRel w (shiftT t) 1 h h)
    (hf : TRel w parity parityM h h) : TenOK w h where
  toRegAF := hf.reg
  sta _ hx t := by simpa [m] using ((ht t).rel hx).symm
  symm := hs
  even x hx := by
    rw [EvenAt, hf.rel hx, m, transpose_parityM]
    simp only [mul_assoc, parityM_mul_self, mul_one]
    rw [← mul_assoc, parityM_mul_self, one_mul]

private lemma vec (ht : ∀ t, VRel w (shiftT t) 1 v v) (hf : VRel w parity parityM v v) :
    VecOK w v where
  toRegAF := hf.reg
  sta _ hx t := by simpa using ((ht t).rel hx).symm
  even _ hx := by rw [hf.rel hx, transpose_parityM, parityM_mulVec, parity_parity]

end

namespace Stable

variable [Cal.ZoomTheory] (s : Stable p w)
include s

theorem A_ok [EE.Theory] (hh : TenOK w h) : TenOK w (A p h) :=
  ten (s.ein_symm hh.toRegAF hh.symm)
    (fun t => (s.time t).ein (t_time hh t) hh.symm)
    (s.flip.ein (t_flip hh) hh.symm)

theorem App_ok [EE.Theory] (hh : TenOK w h) : TenOK w (App p h) :=
  ten (s.app_symm hh.toRegAF hh.symm)
    (fun t => (s.time t).app (t_time hh t) hh.symm)
    (s.flip.app (t_flip hh) hh.symm)

theorem D_ok (hh : TenOK w h) : VecOK w (D p h) :=
  vec (fun t => (s.time t).div (t_time hh t)) (s.flip.div (t_flip hh))

theorem L_ok (hv : VecOK w v) : TenOK w (L p v) :=
  ten s.lie_symm (fun t => (s.time t).lie (v_time hv t)) (s.flip.lie (v_flip hv))

theorem B_ok (hh : TenOK w h) : VecOK w (B p h) :=
  vec (fun t => (s.time t).b (t_time hh t)) (s.flip.b (t_flip hh))

theorem star_ok (hv : VecOK w v) : TenOK w (Bstar p v) :=
  ten s.star_symm (fun t => (s.time t).star (v_time hv t)) (s.flip.star (v_flip hv))

theorem rough_ok (hv : VecOK w v) : VecOK w (rough p v) :=
  vec (fun t => (s.time t).rough' (v_time hv t)) (s.flip.rough' (v_flip hv))

end Stable

/-! ## Turns -/

section
omit [AFTheory] [AxK.Theory]

theorem trel (hh : RegAF w h) (z) : TRel w (rot z) (rotM z) (turnTen z h) h :=
  ⟨hh, fun _ => rfl⟩

theorem vrel (hv : RegAF w v) (z) : VRel w (rot z) (rotM z) (turnVec z v) v :=
  ⟨hv, fun _ => rfl⟩

end

omit [AFTheory] in
private lemma turn_disc (z) : Set.MapsTo (rot z) (discAF w x) (discAF w (rot z x)) := by
  rintro y ⟨q,hq,hy⟩
  refine ⟨q,hq,?_⟩
  rw [srad_rot, ← rotM_mulVec, ← rotM_mulVec, ← Matrix.mulVec_sub, ← Matrix.mulVec_smul,
    rotM_mulVec]
  exact price_rot _ hy

variable {k : ℕ} {d q : ℝ}

section
variable {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  [AddCommGroup R] [Module ℝ R] [Reps E R] [RepsCart E R]

omit [AFTheory] in
private lemma turn_linear (z) (P : E →ₗ[K] E) :
    AFLinear w (fun h y => P (h (rot z y))) := by
  have hl := model_rot.lifts
  refine ⟨?_, fun e _ hx => congrArg P (e (turn_maps _ hx)),
    fun _ _ _ _ => map_add P _ _, fun _ _ _ _ => map_smul P _ _,
    fun _ _ _ _ => map_sub P _ _, fun _ _ => map_zero P, fun _ _ _ => map_neg P _, ?_, ?_⟩
  · intro h hh
    exact ⟨(hh.lifts.comp (((LiftsOn.const z).pair .id).post hl) (turn_maps _)).linear P,
      fun _ hx => ((hh.hol _ (turn_maps z hx)).comp
        ((hol_rot_const z).mono (Set.subset_univ _)) (turn_disc z)).linear P⟩
  · intro I T _ s h _ hh
    exact (hh.comp (LiftsOn.id.fst.pair (((LiftsOn.const z).pair LiftsOn.id.snd).post hl))
      (fun _ hx => ⟨hx.1, turn_maps z hx.2⟩)).linear P
  · exact fun _ hh _ hx => (hh _ (turn_maps z hx)).linear P

private lemma turn_bound [ArcTheory] (z) (P : E →ₗ[K] E)
    (hp : ∀ ⦃e⦄, Price 0 e → Price 0 (P e)) {h}
    (hr : RegAF w h) (hh : BoundAF w k d q h) :
    BoundAF w k d q (fun y => P (h (rot z y))) := by
  intro x hx s hs n hn v hv
  have hy := turn_maps z hx
  have a : SafeJet k (- -s) (q+d*s) h (rot z x) := by
    rw [neg_neg]
    exact ⟨hr.holAt hy, hh.jet hy (by rwa [srad_rot])⟩
  have b : SafeJet k s (-s) (fun y => rot z y - rot z x) x := by
    simp only [← rotM_mulVec, ← Matrix.mulVec_sub]
    have c := (SafeJet.const (price_rotM z)).mulVec
      (SafeJet.id_center (x := x) (s := s) (k := k))
    rwa [zero_add] at c
  rw [add_mul, ← add_assoc]
  exact ((a.comp_center b).linear P hp).bound n hn v hv

end

private def turnT (z : K) : KMat 4 4 →ₗ[K] KMat 4 4 where
  toFun := m (rotM z)
  map_add' _ _ := by rw [m,m,m, mul_add, add_mul]
  map_smul' _ _ := by rw [m,m, Matrix.mul_smul, Matrix.smul_mul]; rfl

private def turnV (z : K) : KV 4 →ₗ[K] KV 4 where
  toFun x := (rotM z)ᵀ *ᵥ x
  map_add' _ _ := Matrix.mulVec_add _ _ _
  map_smul' _ _ := Matrix.mulVec_smul _ _ _

omit [AFTheory] in
theorem turnT_lin (z) : AFLinear w (turnTen z) := turn_linear z (turnT z)

omit [AFTheory] in
theorem turnV_lin (z) : AFLinear w (turnVec z) := turn_linear z (turnV z)

theorem turnT_bound [ArcTheory] (hr : RegAF w h) (hh : BoundAF w k d q h) (z) :
    BoundAF w k d q (turnTen z h) := by
  refine turn_bound z (turnT z) ?_ hr hh
  intro e he
  have p := ((price_rotM z).transposeZ.mul he).mul (price_rotM z)
  rw [add_zero, add_zero] at p
  exact p

theorem turnV_bound [ArcTheory] (hr : RegAF w v) (hv : BoundAF w k d q v) (z) :
    BoundAF w k d q (turnVec z v) := by
  refine turn_bound z (turnV z) ?_ hr hv
  intro e he
  have p := (price_rotM z).transposeZ.mulVec he
  rw [add_zero] at p
  exact p

omit [AFTheory] in
theorem turnT_ok (hh : TenOK w h) (z) : TenOK w (turnTen z h) where
  toRegAF := (turnT_lin z).reg hh.toRegAF
  sta _ hx t := by rw [turnTen, turnTen, rot_shiftT, hh.sta _ (turn_maps z hx) t]
  symm _ hx := by
    rw [Matrix.IsSymm, turnTen, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, (hh.symm _ (turn_maps z hx)).eq, mul_assoc]
  even _ hx := by
    rw [EvenAt, turnTen, turnTen, ← parity_rot, show _ = _ from hh.even _ (turn_maps z hx),
      transpose_rotM]
    simp only [mul_assoc]
    rw [flip_turn z, ← mul_assoc, ← flip_turn, mul_assoc]

omit [AFTheory] in
theorem turnV_ok (hv : VecOK w v) (z) : VecOK w (turnVec z v) where
  toRegAF := (turnV_lin z).reg hv.toRegAF
  sta _ hx t := by rw [turnVec, turnVec, rot_shiftT, hv.sta _ (turn_maps z hx) t]
  even _ hx := by
    rw [turnVec, turnVec, ← parity_rot, hv.even _ (turn_maps z hx), transpose_rotM,
      rotM_mulVec, rotM_mulVec, parity_rot]

end Cov
end

/-! ## Tools providers -/

section
namespace Grades

open ZoomCalc Cov

section
variable [Zoom]

-- Separating out these equalities for rewriting avoids expensive
-- defeq through large differential expressions.

lemma AFlat_eq : AFlat = A flat := rfl
lemma DFlat_eq : DFlat = D flat := rfl
lemma LFlat_eq : LFlat = L flat := rfl
end

variable [ArcTheory] [AFTheory]

section

variable [Zoom]
variable {w : ℝ} {p p' : Pilot} {gain fee d q : ℝ}

section
variable {E F R : Type}
  [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Cart F]
  [AddCommGroup R] [Module ℝ R] [Reps E R] [RepsCart E R]
variable {L : Pilot → (KV 4 → E) → KV 4 → F} {f : KV 4 → E} {k : ℕ}

private lemma Graded.diff2 (h : Graded 2 L) (hp : Pairing p p' w gain fee)
    (hr : RegAF w f) (hb : BoundAF w 2 d q f) :
    BoundAF w 0 (d+2+gain) (q+fee) (L p f - L p' f) := by
  simpa using h.diff (j := 0) hp hr hb le_rfl

private lemma Graded.diff1 (h : Graded 1 L) (hp : Pairing p p' w gain fee)
    (hr : RegAF w f) (hb : BoundAF w (k+1) d q f) (hk : k ≤ 1) :
    BoundAF w k (d+1+gain) (q+fee) (L p f - L p' f) := by
  simpa using h.diff hp hr hb (Nat.succ_le_succ hk)

private lemma Graded.bound2 (h : Graded 2 L) (hp : Background p w)
    (hr : RegAF w f) (hb : BoundAF w 2 d q f) : BoundAF w 0 (d+2) q (L p f) := by
  simpa using h.bound (j := 0) hp hr hb le_rfl

private lemma Graded.bound1 (h : Graded 1 L) (hp : Background p w)
    (hr : RegAF w f) (hb : BoundAF w (k+1) d q f) (hk : k ≤ 1) :
    BoundAF w k (d+1) q (L p f) := by
  simpa using h.bound hp hr hb (Nat.succ_le_succ hk)

private lemma Graded.flat1 (h : Graded 1 L) (hp : Pairing p p' w 1 0)
    (hr : RegAF w f) (hb : BoundAF w (k+1) d q f) (hk : k ≤ 1) :
    BoundAF w k (d+2) q (L p f - L p' f) := by
  simpa only [add_assoc, add_zero, one_add_one_eq_two] using h.diff1 hp hr hb hk

end

private theorem toCompare (hp : Pairing p p' w gain fee) : Compare p p' w gain fee where
  A_diff := graded_A.diff2 hp
  App_diff := graded_App.diff2 hp
  rough_diff := graded_rough.diff2 hp
  D_diff := graded_D.diff1 hp
  B_diff := graded_B.diff1 hp
  L_diff := graded_L.diff1 hp

variable [ElemTheory]

private theorem toCompareExtra (hp : Pairing p p' w gain fee) : CompareExtra p p' w gain fee where
  Bstar_diff := graded_Bstar.diff1 hp
  inv_diff := hp.inv.2
  vol_diff := hp.vol.2

private theorem toFacts [AxK.Theory] [Cal.ZoomTheory] [Ext.EE.Theory]
    (s : Stable p w) (hp : Pairing p flat w 1 0) : Facts p w where
  width := s.width
  reg := s.metric
  metric := s.goodAt
  det := hp.here.det
  g := hp.here.bound
  g_flat := hp.diff
  inv_reg := s.inv
  inv := hp.inv.1
  inv_flat := by
    have h := hp.inv.2
    rw [inv_flat] at h
    exact h
  vol_reg := hp.here.vol_reg
  vol := hp.vol.1
  vol_flat := by rw [← vol_flat]; exact hp.vol.2
  vol_inv := hp.here.vol_inv
  jetA {x h t q} hx ht ho hj := by
    have a := graded_A.pairing (j := 0) (q := q) hp le_rfl hx ht ⟨ho, hj⟩
    rw [Nat.cast_ofNat, zero_add, one_mul] at a
    rw [AFlat_eq, show q+3*t = q+2*t+t by ring]
    exact ⟨a.here.val, a.diff.val⟩
  A_reg := graded_A.reg s.toRegularPair
  D_reg := graded_D.reg s.toRegularPair
  L_reg := graded_L.reg s.toRegularPair
  App_reg := graded_App.reg s.toRegularPair
  rough_reg := graded_rough.reg s.toRegularPair
  B_reg := graded_B.reg s.toRegularPair
  Bstar_reg := graded_Bstar.reg s.toRegularPair
  reverse_reg := graded_reverse.reg s.toRegularPair
  A_bound := graded_A.bound2 hp.here
  A_flat hr hb := by
    rw [AFlat_eq]
    have h := graded_A.diff2 hp hr hb
    rw [add_assoc, add_zero, show (2:ℝ)+1 = 3 by norm_num] at h
    exact h
  D_bound := graded_D.bound1 hp.here
  D_flat hr hb hk := by rw [DFlat_eq]; exact graded_D.flat1 hp hr hb hk
  L_bound := graded_L.bound1 hp.here
  L_flat hr hb hk := by rw [LFlat_eq]; exact graded_L.flat1 hp hr hb hk
  App_bound := graded_App.bound2 hp.here
  rough_bound := graded_rough.bound2 hp.here
  B_bound := graded_B.bound1 hp.here
  Bstar_bound := graded_Bstar.bound1 hp.here
  reverse_bound {h k d q} hr hb hk := by
    simpa using graded_reverse.bound (j := k) hp.here hr hb hk
  A_ok := s.A_ok
  D_ok := s.D_ok
  L_ok := s.L_ok
  App_ok := s.App_ok
  rough_ok := s.rough_ok
  B_ok := s.B_ok
  Bstar_ok := s.star_ok

end

variable [AxK.Theory] [Cal.ZoomTheory] [Ext.EE.Theory] [ElemTheory] [KerrK.Theory]

theorem tools : ToolsTheory where
  schwarz_eq := Reference.eq_bl
  schwarz_okay := Reference.okay
  facts hp := toFacts (stable hp) (pair_flat hp)
  compare hp hp' hd := toCompare ⟨background hp, background hp', hd⟩
  jetA_diff hp hp' := by
    intro x h s q fee hx hs ho hj hd
    have a := graded_A.jet (j := 0) (q := q)
      (background hp) (background hp') le_rfl hx hs hd ⟨ho, hj⟩
    rw [Nat.cast_ofNat] at a
    rw [add_right_comm]
    exact a.diff.val

variable [FilterTheory] [TransferTheory]

omit [AxK.Theory] [ElemTheory] [KerrK.Theory] in
private theorem toLinear [Zoom] {p : Pilot} {w : ℝ} (s : Stable p w) :
    LinearOps p w where
  turn_A hh hs z _ hx := ((s.turn z).ein (trel hh z) hs).rel hx
  turn_D hh z _ hx := ((s.turn z).div (trel hh z)).rel hx
  turn_L hv z _ hx := ((s.turn z).lie (vrel hv z)).rel hx
  turn_B hh z _ hx := ((s.turn z).b (trel hh z)).rel hx
  turn_Bstar hv z _ hx := ((s.turn z).star (vrel hv z)).rel hx
  turn_reverse hh z _ hx := ((s.turn z).rev (trel hh z)).rel hx
  turn_App hh hs z _ hx := ((s.turn z).app (trel hh z) hs).rel hx
  turn_rough hv z _ hx := ((s.turn z).rough' (vrel hv z)).rel hx
  A_pull hd _ hx := Cov.A_pull (s.goodAt hx) hd
  A_L_zero := s.gauge s.vacuum
  A := graded_A.linear s.toRegularPair
  D := graded_D.linear s.toRegularPair
  L := graded_L.linear s.toRegularPair
  B := graded_B.linear s.toRegularPair
  Bstar := graded_Bstar.linear s.toRegularPair
  reverse := graded_reverse.linear s.toRegularPair
  App := graded_App.linear s.toRegularPair
  rough := graded_rough.linear s.toRegularPair

theorem linear : LinearTheory where
  linear hp := toLinear (stable hp)
  AFlat_linear hw := by rw [AFlat_eq]; exact graded_A.linear (flat_background hw).toRegularPair
  DFlat_linear hw := by rw [DFlat_eq]; exact graded_D.linear (flat_background hw).toRegularPair
  LFlat_linear hw := by rw [LFlat_eq]; exact graded_L.linear (flat_background hw).toRegularPair
  AFlat_turn hw hh hs z _ hx := by
    rw [AFlat_eq]
    exact ((flat_turn hw z).ein (trel hh z) hs).rel hx
  turnTen_linear _ := turnT_lin
  turnVec_linear _ := turnV_lin
  turnTen_bound _ := turnT_bound
  turnVec_bound _ := turnV_bound
  turnTen_ok _ := turnT_ok
  turnVec_ok _ := turnV_ok
  compare_extra hp hp' hd := toCompareExtra ⟨background hp, background hp', hd⟩

end Grades
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Screen.SS.Grades.tools SmoothBranching.ADS.Screen.SS.Grades.linear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS
