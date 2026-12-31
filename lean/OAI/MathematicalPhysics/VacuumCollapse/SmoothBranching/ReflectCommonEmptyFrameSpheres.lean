module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyRotation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolar

/-!
# The two spherical frames

Our generators on S³ are the right-invariant fields of the group;
on S², infinitesimal rotations. Both actions are normalized using
the usual cross product (factor 2 for spin to vector representation).

We prove frame properties, brackets and covariance, including the
relation via spin, and give useful flow formulas. The integral
identities will be developed separately.

For Leibniz, iteration, C^k and other generalities use the API of
`Frame` directly. (`Qderiv` and `Rderiv` are abbreviations for
`frD`.) Frame instances here: `S3.isDFrame` and `S2.isDFrame`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter Matrix
open scoped ContDiff Matrix.Norms.Elementwise Topology

sb_fix_matrix

variable {m n : ℕ} {M : Mfd m} {x : M} {k r : ℕ∞ω}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace sph

lemma cm_incl : Cm (sph n) k incl := (cd_incl k).cm

lemma mderiv_incl (p : sph n) (v : V n) :
    mderiv (sph n) incl p v = frame p *ᵥ v :=
  (jac_mulVec_flat v).symm

lemma mderiv_incl_injective (p : sph n) : Function.Injective (mderiv (sph n) incl p) := by
  intro v w h
  rw [mderiv_incl, mderiv_incl] at h
  exact frame_injective p h

variable {P : M → sph n}

lemma cdAt_iff_cm_incl : CdAt M (sph n) k P x ↔ CmAt M k (incl ∘ P) x :=
  cdAt_iff_incl.trans (cdAt_iff_cmAt _)

lemma cd_iff_cm_incl : Cd M (sph n) k P ↔ Cm M k (incl ∘ P) :=
  cd_iff_incl.trans (cd_iff_cm _)

lemma frame_jac (hP : CdAt M (sph n) 1 P x) (v : V m) :
    frame (P x) *ᵥ (jac M (sph n) P x *ᵥ v) = mderiv M (incl ∘ P) x v :=
  (mderiv_incl ..).symm.trans (mderiv_comp x cm_incl.cmAt hP v).symm

lemma jac_via_incl (hP : CdAt M (sph n) 1 P x) (v : V m) :
    jac M (sph n) P x *ᵥ v = coframe (P x) *ᵥ mderiv M (incl ∘ P) x v := by
  rw [← frame_jac hP, coframe_frame]

lemma frame_jac_clm {P : sph m → sph n}
    (L : V (m+1) →L[ℝ] V (n+1)) (he : ∀ p, incl (P p) = L (incl p))
    (p : sph m) (v : V m) :
    frame (P p) *ᵥ (jac (sph m) (sph n) P p *ᵥ v) = L (frame p *ᵥ v) := by
  have hf : incl ∘ P = fun p => L (incl p) := funext he
  have hP : Cd (sph m) (sph n) 1 P := by
    rw [cd_iff_cm_incl, hf]
    exact cm_incl.postcomp L.contDiff
  rw [frame_jac (hP p), hf, mderiv_clm cm_incl.cmAt, mderiv_incl]

variable {p : sph n} {f : sph n → E}

lemma hasFDerivAt_toSph (hf : CmAt (sph n) 1 f p) :
    HasFDerivAt (f ∘ toSph) ((mderiv (sph n) f p).comp (matCL _ _ (coframe p))) (incl p) := by
  have h : HasMDerivAt (sph n) f (mderiv (sph n) f p) (toSph (incl p)) := by
    rw [toSph_incl]
    exact hf.hasMDerivAt le_rfl
  exact hasMDerivAt_flat.mp (h.comp _ (hasJacAt_toSph_incl p))

lemma hasDerivAt_curve {c : ℝ → sph n} {t : ℝ} {v : V (n+1)}
    (hf : CmAt (sph n) 1 f (c t)) (hc : HasDerivAt (fun t => incl (c t)) v t) :
    HasDerivAt (fun t => f (c t)) (mderiv (sph n) f (c t) (coframe (c t) *ᵥ v)) t := by
  have h := (hasFDerivAt_toSph hf).comp_hasDerivAt t hc
  exact h.congr_of_eventuallyEq
    (Eventually.of_forall fun s => congrArg f (toSph_incl (c s)).symm)

end sph
namespace ADS

/-! ### Quaternion calculus -/

/-- Pure quaternion inclusion. -/
def pureQL : V 3 →L[ℝ] V 4 :=
  (show V 3 →ₗ[ℝ] V 4 from {
    toFun := fun v => packQ v 0
    map_add' := fun x y => by rw [← packQ_add, add_zero]
    map_smul' := fun r v => by
      change _ = r • packQ v 0
      rw [← packQ_smul, mul_zero]
  }).toContinuousLinearMap

def imQL : V 4 →L[ℝ] V 3 :=
  (show V 4 →ₗ[ℝ] V 3 from ⟨⟨imQ, imQ_add⟩, fun r v => imQ_smul v r⟩).toContinuousLinearMap

def mulQL : V 4 →L[ℝ] V 4 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap <|
  LinearMap.toContinuousLinearMap.toLinearMap.comp <|
  LinearMap.mk₂ ℝ mulQ add_mulQ (fun _ _ _ => smul_mulQ ..) mulQ_add
    (fun _ _ _ => mulQ_smul ..)

def cross3L : V 3 →L[ℝ] V 3 →L[ℝ] V 3 :=
  LinearMap.toContinuousLinearMap <|
  LinearMap.toContinuousLinearMap.toLinearMap.comp <|
  LinearMap.mk₂ ℝ cross3 add_cross3 (fun _ _ _ => smul_cross3 ..) cross3_add
    (fun _ _ _ => cross3_smul ..)

section
variable (p q : V 4) (v w : V 3)

lemma pureQL_apply : pureQL v = packQ v 0 := rfl
lemma imQL_apply : imQL p = imQ p := rfl
lemma mulQL_apply : mulQL p q = mulQ p q := rfl
lemma cross3L_apply : cross3L v w = cross3 v w := rfl

lemma conjQ_pure : conjQ (packQ v 0) = -packQ v 0 := by
  rw [conjQ, imQ_packQ, reQ_packQ, ← packQ_neg, neg_zero]

lemma conjQ_mulQ : conjQ (mulQ p q) = mulQ (conjQ q) (conjQ p) := by
  simp only [conjQ, mulQ_im, mulQ_re]
  rw [mulQ]
  simp only [imQ_packQ, reQ_packQ, neg_dotProduct, dotProduct_neg, neg_cross3, cross3_neg,
    neg_neg]
  rw [mul_comm, dotProduct_comm, neg_add, neg_add, smul_neg, smul_neg,
    cross3_swap, neg_neg, add_comm (-(reQ p • imQ q))]

lemma mulQ_pure_comm :
    mulQ (packQ v 0) (packQ w 0) - mulQ (packQ w 0) (packQ v 0) =
    packQ ((2 : ℝ) • cross3 v w) 0 := by
  rw [mulQ_mul_pure, mulQ_mul_pure, sub_eq_add_neg, ← packQ_neg, ← packQ_add,
    cross3_swap w, dotProduct_comm w, neg_neg, neg_neg, neg_add_cancel, two_smul]

lemma sub_mulQ (r : V 4) : mulQ (p-q) r = mulQ p r - mulQ q r :=
  map_sub (rightQ r) p q

lemma mulQ_sub (r : V 4) : mulQ p (q-r) = mulQ p q - mulQ p r :=
  map_sub (leftQ p) q r

end

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CmAt.mulQ {p q : M → V 4} (hp : CmAt M k p x) (hq : CmAt M k q x) :
    CmAt M k (fun x => mulQ (p x) (q x)) x :=
  hp.bilin hq mulQL

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CmAt.cross3 {p q : M → V 3} (hp : CmAt M k p x) (hq : CmAt M k q x) :
    CmAt M k (fun x => cross3 (p x) (q x)) x :=
  hp.bilin hq cross3L

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CdAt.mulS3 {p q : M → S3} (hp : CdAt M S3 k p x) (hq : CdAt M S3 k q x) :
    CdAt M S3 k (fun x => p x * q x) x :=
  sph.cdAt_iff_cm_incl.mpr ((sph.cdAt_iff_cm_incl.mp hp).mulQ (sph.cdAt_iff_cm_incl.mp hq))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cd.mulS3 {p q : M → S3} (hp : Cd M S3 k p) (hq : Cd M S3 k q) :
    Cd M S3 k (fun x => p x * q x) :=
  fun x => (hp x).mulS3 (hq x)

lemma cd_sph_neg : Cd (sph n) (sph n) k (fun x => -x) :=
  sph.cd_iff_cm_incl.mpr sph.cm_incl.neg

namespace S3
variable (q : S3)

lemma reg : Reg S3 k := sph.reg _ _

lemma cd_neg : Cd S3 S3 k (fun p => -p) := cd_sph_neg

lemma cd_mul : Cd (S3 ×ᵐ S3) S3 k (fun p => p.1 * p.2) :=
  (cd_fst reg).mulS3 (cd_snd reg)

lemma cd_mul_const : Cd S3 S3 k (· * q) := reg.id.mulS3 cd_const
lemma cd_const_mul : Cd S3 S3 k (q * ·) := cd_const.mulS3 reg.id

lemma cd_inv : Cd S3 S3 k (fun p => p⁻¹) :=
  sph.cd_iff_cm_incl.mpr (sph.cm_incl.postcomp conjQL.toContinuousLinearMap.contDiff)

lemma cd_mirror : Cd S3 S3 k mirror := cd_neg.comp cd_inv

lemma cd_equator : Cd S2 S3 k equator :=
  sph.cd_iff_cm_incl.mpr (sph.cm_incl.postcomp pureQL.contDiff)

lemma cm_adj (p : V 4) : Cm S3 k (fun q => adj q p) :=
  fun _ => (sph.cm_incl.cmAt.mulQ cmAt_const).mulQ
    (sph.cd_iff_cm_incl.mp cd_inv).cmAt

lemma cm_rotate : Cm S3 k rotate :=
  cm_matrix.mpr fun i j =>
    ((cm_adj (packQ (Pi.single j 1) 0)).postcomp imQL.contDiff).apply i

/-! ### Right-invariant frame -/

variable (v w : V 3)

def basisMat (q : S3) : Mat 4 3 :=
  Matrix.of fun i j => basisAt q (Pi.single j 1) i

lemma frame_def : frame q = sph.coframe q * basisMat q := rfl
lemma coframe_def : coframe q = (basisMat q)ᵀ * sph.frame q := rfl

lemma basis_add : basisAt q (v+w) = basisAt q v + basisAt q w :=
  map_add ((mulQL.flip q.1).comp pureQL) v w

lemma basis_smul (c : ℝ) : basisAt q (c • v) = c • basisAt q v :=
  map_smul ((mulQL.flip q.1).comp pureQL) c v

lemma basis_mulVec : basisMat q *ᵥ v = basisAt q v :=
  mulVec_of_cols _ (basis_add q) (fun _ _ => basis_smul ..) v

lemma basis_dot : basisAt q v ⬝ᵥ basisAt q w = v ⬝ᵥ w := by
  rw [basisAt, basisAt, dot_mulQ_right, q.2, mul_one, dot_packQ, zero_mul, add_zero]

lemma mulQ_inv_basis : mulQ (basisAt q v) q⁻¹.1 = packQ v 0 := by
  rw [basisAt, mulQ_assoc, mulQ_inv_right, mulQ_one]

lemma dot_basis : q.1 ⬝ᵥ basisAt q v = 0 := by
  rw [dotProduct_comm, ← re_mulQ_conj, ← val_inv, mulQ_inv_basis, reQ_packQ]

lemma transpose_basis_mulVec (v : V 4) :
    (basisMat q)ᵀ *ᵥ v = imQ (mulQ v q⁻¹.1) := by
  have h (w : V 3) : basisAt q w ⬝ᵥ v = w ⬝ᵥ imQ (mulQ v q⁻¹.1) := by
    have he := dot_mulQ_right (basisAt q w) v q⁻¹.1
    rw [q⁻¹.2, mul_one, mulQ_inv_basis, dot_Q, reQ_packQ, imQ_packQ,
      zero_mul, add_zero] at he
    exact he.symm
  funext i
  change basisAt q (Pi.single i 1) ⬝ᵥ v = _
  rw [h, single_dotProduct, one_mul]

lemma transpose_basis : (basisMat q)ᵀ * basisMat q = 1 := by
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, basis_mulVec, transpose_basis_mulVec, mulQ_inv_basis, imQ_packQ,
    one_mulVec]

lemma sph_frame_mulVec : sph.frame q *ᵥ (frame q *ᵥ v) = basisAt q v := by
  rw [frame_def, ← mulVec_mulVec, basis_mulVec]
  exact sph.frame_coframe_of_ortho q (dot_basis q v)

lemma sph_frame_mul : sph.frame q * frame q = basisMat q := by
  exact ext_of_mulVec_single fun _ => by rw [← mulVec_mulVec, sph_frame_mulVec, basis_mulVec]

lemma coframe_mulVec : coframe q *ᵥ v = imQ (mulQ (sph.frame q *ᵥ v) q⁻¹.1) := by
  rw [coframe_def, ← mulVec_mulVec, transpose_basis_mulVec]

lemma coframe_mul_frame : coframe q * frame q = 1 := by
  rw [coframe_def, Matrix.mul_assoc, sph_frame_mul, transpose_basis]

lemma frame_mul_coframe : frame q * coframe q = 1 :=
  mul_eq_one_comm.mp (coframe_mul_frame q)

lemma cm_basisAt : Cm S3 k (fun q => basisAt q v) :=
  sph.cm_incl.postcomp (mulQL (packQ v 0)).contDiff

lemma cm_basisMat : Cm S3 k basisMat :=
  cm_matrix.mpr fun i j => (cm_basisAt (Pi.single j 1)).apply i

lemma isDFrame : IsDFrame S3 frame coframe :=
  (isDFrame_sph 3).modify cm_basisMat cm_basisMat.matrix_transpose frame_mul_coframe

lemma coframe_frame : coframe q *ᵥ (frame q *ᵥ v) = v :=
  isDFrame.co_fr_mulVec q v
lemma frame_coframe : frame q *ᵥ (coframe q *ᵥ v) = v :=
  isDFrame.fr_co_mulVec q v

lemma sph_frame_col (i : Fin 3) :
    sph.frame q *ᵥ (frame q).col i = basisAt q (Pi.single i 1) := by
  rw [← mulVec_single_one, sph_frame_mulVec]

end S3

lemma Qderiv_incl (i : Fin 3) (q : S3) :
    Qderiv i sph.incl q = S3.basisAt q (Pi.single i 1) :=
  (sph.mderiv_incl ..).trans (S3.sph_frame_col q i)

lemma Qderiv_basisAt (i : Fin 3) (v : V 3) (q : S3) :
    Qderiv i (fun q => S3.basisAt q v) q =
    mulQ (packQ v 0) (S3.basisAt q (Pi.single i 1)) :=
  (frD_clm S3.frame sph.cm_incl.cmAt (mulQL (packQ v 0)) i).trans
    (congrArg (mulQ _) (Qderiv_incl i q))

lemma Qderiv_z (i : Fin 3) (q : S3) :
    Qderiv i S3.z q = -S3.xyz q i := by
  calc
    _ = reQ (Qderiv i sph.incl q) := frD_apply _ sph.cm_incl.cmAt 3 i
    _ = _ := by
      rw [Qderiv_incl, S3.basisAt, mulQ_re, reQ_packQ, imQ_packQ,
        zero_mul, zero_sub, single_dotProduct, one_mul]
      rfl

lemma Qderiv_xyz (i : Fin 3) (q : S3) :
    Qderiv i S3.xyz q = S3.z q • (Pi.single i 1 : V 3) + cross3 (Pi.single i 1) (S3.xyz q) := by
  calc
    _ = imQ (Qderiv i sph.incl q) := frD_clm _ sph.cm_incl.cmAt imQL i
    _ = _ := by
      rw [Qderiv_incl, S3.basisAt, mulQ_im, reQ_packQ, imQ_packQ, zero_smul, zero_add]
      rfl

namespace S3
variable (q : S3)

lemma frBracket_formula (i j : Fin 3) :
    frBracket S3 frame i j q = frame q *ᵥ fun k => -2 * eps3 i j k := by
  apply sph.mderiv_incl_injective q
  rw [← isDFrame.commutator sph.cm_incl.cmAt, sph.mderiv_incl, sph_frame_mulVec]
  change Qderiv i (Qderiv j sph.incl) q - Qderiv j (Qderiv i sph.incl) q =
    basisAt q ((-2 : ℝ) • cross3 (Pi.single i 1 : V 3) (Pi.single j 1))
  rw [funext (Qderiv_incl i), funext (Qderiv_incl j), Qderiv_basisAt, Qderiv_basisAt]
  unfold basisAt
  rw [← mulQ_assoc, ← mulQ_assoc, ← sub_mulQ, mulQ_pure_comm,
    cross3_swap, smul_neg, neg_smul]

end S3

section Q
variable {q : S3} {f : S3 → E}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CmAt.Qderiv (hf : CmAt S3 ∞ f q) (i : Fin 3) :
    CmAt S3 ∞ (Qderiv i f) q :=
  hf.frD S3.isDFrame i (by simp)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CmAt.Qderivs (hf : CmAt S3 ∞ f q) (is : List (Fin 3)) :
    CmAt S3 ∞ (Qderivs is f) q :=
  hf.frDs_infty S3.isDFrame is

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cm.Qderiv (hf : Cm S3 ∞ f) (i : Fin 3) :
    Cm S3 ∞ (Qderiv i f) :=
  hf.frD S3.isDFrame i (by simp)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cm.Qderivs (hf : Cm S3 ∞ f) (is : List (Fin 3)) :
    Cm S3 ∞ (Qderivs is f) :=
  hf.frDs_infty S3.isDFrame is

lemma Qderiv_bracket (hf : CmAt S3 2 f q) (i j : Fin 3) :
    Qderiv i (Qderiv j f) q - Qderiv j (Qderiv i f) q =
    ∑ k, (-2 * eps3 i j k) • Qderiv k f q :=
  S3.isDFrame.commutator_of_bracket hf (S3.frBracket_formula ..)

/-! ### Covariance -/

namespace S3
variable (q) (a : S3)

lemma jac_frame_of_clm {P : S3 → S3} (L : V 4 →L[ℝ] V 4)
    (he : ∀ p, (P p).1 = L p.1) (A : Mat 3 3)
    (h : ∀ v, L (basisAt q v) = basisAt (P q) (A *ᵥ v)) :
    jac S3 S3 P q * frame q = frame (P q) * A := by
  apply ext_of_mulVec_single
  intro i
  apply sph.frame_injective (P q)
  rw [← mulVec_mulVec, sph.frame_jac_clm L he, sph_frame_mulVec,
    ← mulVec_mulVec, sph_frame_mulVec, h]

lemma jac_mul_const :
    jac S3 S3 (· * a) q * frame q = frame (q * a) := by
  rw [← Matrix.mul_one (frame (q * a))]
  apply jac_frame_of_clm q (mulQL.flip a.1) (fun _ => rfl)
  intro v
  rw [one_mulVec]
  exact mulQ_assoc ..

lemma mulQ_adjoint (p w : V 4) :
    mulQ (adj q p) (mulQ q.1 w) = mulQ q.1 (mulQ p w) := by
  rw [adj, mulQ_assoc, ← mulQ_assoc q⁻¹.1, mulQ_inv_left, one_mulQ, mulQ_assoc]

lemma jac_const_mul :
    jac S3 S3 (a * ·) q * frame q = frame (a * q) * rotate a := by
  apply jac_frame_of_clm q (mulQL a.1) (fun _ => rfl)
  intro v
  rw [mulQL_apply, basisAt, basisAt, ← adj_pure, val_mul, mulQ_adjoint]

lemma jac_neg :
    jac S3 S3 (fun q => -q) q * frame q = frame (-q) := by
  rw [← Matrix.mul_one (frame (-q))]
  apply jac_frame_of_clm q (-ContinuousLinearMap.id ..) (fun _ => rfl)
  intro v
  rw [one_mulVec]
  exact (mulQ_neg ..).symm

lemma conj_basis (v : V 3) :
    conjQ (basisAt q v) = -mulQ q⁻¹.1 (packQ v 0) := by
  rw [basisAt, conjQ_mulQ, conjQ_pure, mulQ_neg, val_inv]

lemma jac_inv :
    jac S3 S3 (fun q => q⁻¹) q * frame q = frame q⁻¹ * (-rotate q⁻¹) := by
  apply jac_frame_of_clm q conjQL.toContinuousLinearMap (fun _ => rfl)
  intro v
  change conjQ (basisAt q v) = _
  rw [conj_basis, neg_mulVec, basisAt]
  have hn (u : V 3) : packQ (-u) (0:ℝ) = -packQ u 0 := by rw [← packQ_neg, neg_zero]
  rw [hn, ← adj_pure, neg_mulQ, adj, mulQ_assoc (mulQ _ _), inv_inv, mulQ_inv_right, mulQ_one]

lemma jac_mirror :
    jac S3 S3 mirror q * frame q = frame (mirror q) * (-rotate q⁻¹) := by
  have h := jac_comp q (cd_neg (k := 1) q⁻¹) (cd_inv q)
  rw [show mirror = (fun q => -q) ∘ (fun q => q⁻¹) from rfl, h, Matrix.mul_assoc,
    jac_inv, ← Matrix.mul_assoc, jac_neg]
  rfl

end S3

variable {a : S3}

lemma Qderiv_mul_const (hf : CmAt S3 1 f (q * a)) (i : Fin 3) :
    Qderiv i (fun q => f (q * a)) q = Qderiv i f (q * a) :=
  frD_comp_of_exact (P := fun q : S3 => q * a) hf (S3.cd_mul_const a q) (S3.jac_mul_const q a) i

lemma Qderivs_mul_const (is : List (Fin 3)) (hf : CmAt S3 is.length f (q * a)) :
    Qderivs is (fun q => f (q * a)) q = Qderivs is f (q * a) :=
  S3.isDFrame.frDs_comp_of_exact (S3.cd_mul_const a) (fun q => S3.jac_mul_const q a) is hf

lemma Qderiv_const_mul (hf : CmAt S3 1 f (a * q)) (i : Fin 3) :
    Qderiv i (fun q => f (a * q)) q =
    ∑ j, S3.rotate a j i • Qderiv j f (a * q) :=
  frD_comp_of_mat hf (S3.cd_const_mul a q) (S3.jac_const_mul q a) i

lemma Qderiv_neg_arg (hf : CmAt S3 1 f (-q)) (i : Fin 3) :
    Qderiv i (fun q => f (-q)) q = Qderiv i f (-q) :=
  frD_comp_of_exact hf (S3.cd_neg q) (S3.jac_neg q) i

lemma Qderiv_inv (hf : CmAt S3 1 f q⁻¹) (i : Fin 3) :
    Qderiv i (fun q => f q⁻¹) q =
    ∑ j, (-S3.rotate q⁻¹ j i) • Qderiv j f q⁻¹ :=
  frD_comp_of_mat hf (S3.cd_inv q) (S3.jac_inv q) i

lemma Qderiv_mirror (hf : CmAt S3 1 f (S3.mirror q)) (i : Fin 3) :
    Qderiv i (fun q => f (S3.mirror q)) q =
    ∑ j, (-S3.rotate q⁻¹ j i) • Qderiv j f (S3.mirror q) :=
  frD_comp_of_mat hf (S3.cd_mirror q) (S3.jac_mirror q) i

namespace S3

lemma Qderiv_conj (q : S3) (i : Fin 3) :
    Qderiv i (fun q : S3 => q⁻¹.1) q = -mulQ q⁻¹.1 (packQ (Pi.single i 1) 0) := by
  calc
    _ = conjQ (Qderiv i sph.incl q) :=
      frD_clm _ sph.cm_incl.cmAt conjQL.toContinuousLinearMap i
    _ = _ := by rw [Qderiv_incl, conj_basis]

lemma Qderiv_adj (q : S3) (p : V 4) (i : Fin 3) :
    Qderiv i (fun q => adj q p) q =
    mulQ (packQ (Pi.single i 1) 0) (adj q p) -
    mulQ (adj q p) (packQ (Pi.single i 1) 0) := by
  have ha : CmAt S3 1 (fun q => mulQ q.1 p) q :=
    sph.cm_incl.cmAt.mulQ cmAt_const
  have hb : CmAt S3 1 (fun q => q⁻¹.1) q :=
    (sph.cd_iff_cm_incl.mp cd_inv).cmAt
  have he : Qderiv i (fun q => mulQ q.1 p) q = mulQ (Qderiv i sph.incl q) p :=
    frD_clm _ sph.cm_incl.cmAt (mulQL.flip p) i
  calc
    _ = mulQ (Qderiv i (fun q => mulQ q.1 p) q) q⁻¹.1 +
        mulQ (mulQ q.1 p) (Qderiv i (fun q => q⁻¹.1) q) := frD_bilin ha hb mulQL i
    _ = _ := by
      rw [he, Qderiv_incl, Qderiv_conj, basisAt, mulQ_neg, adj]
      simp only [mulQ_assoc, sub_eq_add_neg]

end S3

lemma Qderiv_rotate_mulVec (q : S3) (i : Fin 3) (v : V 3) :
    Qderiv i (fun q => S3.rotate q *ᵥ v) q =
    (2 : ℝ) • cross3 (Pi.single i 1) (S3.rotate q *ᵥ v) := by
  calc
    _ = Qderiv i (fun q => imQ (S3.adj q (packQ v 0))) q := by
      simp_rw [S3.rotate_mulVec]
    _ = imQ (Qderiv i (fun q => S3.adj q (packQ v 0)) q) :=
      frD_clm _ (S3.cm_adj (packQ v 0)).cmAt imQL i
    _ = _ := by rw [S3.Qderiv_adj, S3.adj_pure, mulQ_pure_comm, imQ_packQ]

lemma Qderiv_rotate_col (q : S3) (i j : Fin 3) :
    Qderiv i (fun q => (S3.rotate q).col j) q =
    (2 : ℝ) • cross3 (Pi.single i 1) ((S3.rotate q).col j) := by
  simpa only [mulVec_single_one] using Qderiv_rotate_mulVec q i (Pi.single j 1)

lemma Qderiv_rotate_entry (q : S3) (i j k : Fin 3) :
    Qderiv i (fun q => S3.rotate q j k) q =
    2 * cross3 (Pi.single i 1) ((S3.rotate q).col k) j := by
  calc
    _ = Qderiv i (fun q => (S3.rotate q).col k) q j :=
      frD_apply _ (S3.cm_rotate.cmAt.matrix_col k) j i
    _ = _ := by rw [Qderiv_rotate_col]; rfl

lemma dot_cross3_self (v w : V 3) : v ⬝ᵥ cross3 v w = 0 := by
  rw [← cross3_dot, cross3_self, zero_dotProduct]

lemma Qderiv_rotate_self (q : S3) (i k : Fin 3) :
    Qderiv i (fun q => S3.rotate q i k) q = 0 := by
  have he : cross3 (Pi.single i 1) ((S3.rotate q).col k) i = 0 := by
    simpa only [single_dotProduct, one_mul] using
      dot_cross3_self (Pi.single i 1) ((S3.rotate q).col k)
  rw [Qderiv_rotate_entry, he, mul_zero]

/-- Criterion for a symmetry of the sum of squares. Columns have
zero derivative along their own index (true for the group actions
and inversion here). -/
lemma sum_Qderiv_Qderiv_comp {P : S3 → S3} {A : S3 → Mat 3 3}
    (hf : CmAt S3 2 f (P q)) (hP : Cd S3 S3 1 P)
    (hA : CmAt S3 1 A q)
    (hJ : ∀ q, jac S3 S3 P q * S3.frame q = S3.frame (P q) * A q)
    (hA' : ∀ i j, Qderiv i (fun q => A q j i) q = 0)
    (ho : A q * (A q)ᵀ = 1) :
    ∑ i, Qderiv i (Qderiv i (fun q => f (P q))) q =
    ∑ i, Qderiv i (Qderiv i f) (P q) := by
  have hf' := hf.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  let g (i j : Fin 3) (p : S3) := A p j i • Qderiv j f (P p)
  have he (i) : Qderiv i (fun q => f (P q)) =ᶠ[𝓝 q] fun p => ∑ j, g i j p := by
    filter_upwards [(hP q).continuousAt.eventually (hf'.eventually S3.reg (by simp))]
      with p hp
    exact frD_comp_of_mat hp (hP p) (hJ p) i
  have hd j : CmAt S3 1 (Qderiv j f) (P q) :=
    hf.frD S3.isDFrame j le_rfl
  have hd' j : CmAt S3 1 (fun p => Qderiv j f (P p)) q := (hd j).comp q (hP q)
  have hg i j : CmAt S3 1 (g i j) q := (hA.matrix_elem j i).smul (hd' j)
  calc
    _ = ∑ i, ∑ j, ∑ k, (A q j i * A q k i) • Qderiv k (Qderiv j f) (P q) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold Qderiv
      rw [frD_congr _ _ (he i), frD_sum _ (fun j _ => hg i j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hz : frD S3 S3.frame i (fun q => A q j i) q = 0 := hA' i j
      dsimp only [g]
      rw [frD_smul _ (hA.matrix_elem j i) (hd' j), hz, zero_smul, zero_add,
        frD_comp_of_mat (hd j) (hP q) (hJ q), Finset.smul_sum]
      simp only [smul_smul, Qderiv]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      have h (k : Fin 3) : ∑ i, A q j i * A q k i = if j = k then 1 else 0 := by
        change (A q * (A q)ᵀ) j k = _
        rw [ho, Matrix.one_apply]
      simp only [← Finset.sum_smul, h, ite_smul, one_smul, zero_smul]
      simp

private lemma Qderiv_rotInv_self (i j : Fin 3) (q : S3) :
    Qderiv i (fun q => (-S3.rotate q⁻¹) j i) q = 0 := by
  have h : (fun q => (-S3.rotate q⁻¹) j i) = fun q => -S3.rotate q i j := by
    funext p
    rw [S3.rotate_inv p]; rfl
  rw [h]
  exact (frD_neg S3.frame (S3.cm_rotate.cmAt.matrix_elem i j) i).trans
    ((congrArg Neg.neg (Qderiv_rotate_self q i j)).trans (neg_zero ..))

lemma sum_Qderiv_Qderiv_inv (hf : CmAt S3 2 f q⁻¹) :
    ∑ i, Qderiv i (Qderiv i (fun q => f q⁻¹)) q =
    ∑ i, Qderiv i (Qderiv i f) q⁻¹ :=
  sum_Qderiv_Qderiv_comp (A := fun q => -S3.rotate q⁻¹)
    hf S3.cd_inv ((S3.cm_rotate.comp S3.cd_inv).neg q) S3.jac_inv
    (fun i j => Qderiv_rotInv_self i j q)
    (by rw [transpose_neg, neg_mul_neg, S3.rotate_mul_transpose])

lemma sum_Qderiv_Qderiv_mirror (hf : CmAt S3 2 f (S3.mirror q)) :
    ∑ i, Qderiv i (Qderiv i (fun q => f (S3.mirror q))) q =
    ∑ i, Qderiv i (Qderiv i f) (S3.mirror q) :=
  sum_Qderiv_Qderiv_comp (A := fun q => -S3.rotate q⁻¹)
    hf S3.cd_mirror ((S3.cm_rotate.comp S3.cd_inv).neg q) S3.jac_mirror
    (fun i j => Qderiv_rotInv_self i j q)
    (by rw [transpose_neg, neg_mul_neg, S3.rotate_mul_transpose])

end Q

/-! ### Exponential flow -/

namespace S3
open scoped RealArith
open scoped Real
variable (t s : ℝ) (u : S2) (v : V 3)

lemma val_polar : (polar t u).1 = packQ (Real.sin t • u.1) (Real.cos t) := rfl

lemma polar_add : polar (t+s) u = polar t u * polar s u := by
  apply Subtype.ext
  rw [val_polar, val_mul, val_polar, val_polar, mulQ]
  rw [imQ_packQ, imQ_packQ, reQ_packQ, reQ_packQ, Real.sin_add, Real.cos_add,
    smul_cross3, cross3_smul, cross3_self, smul_zero, smul_zero, add_zero,
    smul_dotProduct, dotProduct_smul, u.2, smul_eq_mul, smul_eq_mul, mul_one,
    add_smul, ← mul_smul, ← mul_smul, mul_comm (Real.sin t) (Real.cos s),
    add_comm ((Real.cos s * Real.sin t) • u.1)]

lemma polar_exp : polar t u = exp (t • u.1) := by
  have h : Real.sinc |t| = Real.sinc t := by
    rcases abs_choice t with h|h
    · rw [h]
    · rw [h, Real.sinc_neg]
  apply ext_xyz_z
  · rw [xyz_polar, xyz_exp, rad_smul, rad_eq_one.mpr u.2, mul_one, h, smul_smul,
      sinc_mul_self]
  · rw [z_polar, z_exp, rad_smul, rad_eq_one.mpr u.2, mul_one, Real.cos_abs]

lemma exp_smul : exp (t • v) = polar (t * rad v) (sph.toSph v) := by
  rw [polar_exp, ← smul_smul]
  exact congrArg (fun v => exp (t • v)) (sph.rad_smul_incl_toSph v).symm

lemma exp_add_smul : exp ((t+s) • v) = exp (t • v) * exp (s • v) := by
  rw [exp_smul, exp_smul, exp_smul, add_mul, polar_add]

lemma exp_neg : exp (-v) = (exp v)⁻¹ := by
  have h := exp_add_smul (-1) 1 v
  rw [neg_add_cancel, zero_smul, exp_zero, neg_one_smul, one_smul] at h
  exact left_inv_eq_right_inv h.symm (mul_inv_cancel _)

lemma exp_rotate (a : S3) : exp (rotate a *ᵥ v) = a * exp v * a⁻¹ := by
  apply Subtype.ext
  change packQ _ _ = adj a (packQ (Real.sinc (rad v) • v) (Real.cos (rad v)))
  rw [adj_packQ, mulVec_smul, rotate_rad]

lemma polar_two_pi : polar (2*π) u = 1 := by
  apply ext_xyz_z
  · rw [xyz_polar, Real.sin_two_pi, zero_smul, xyz_one]
  · rw [z_polar, Real.cos_two_pi, z_one]

private lemma packQ_decomp (x y : ℝ) :
    packQ (x • u.1) y = x • packQ u.1 0 + y • oneQ := by
  rw [oneQ, ← packQ_smul, ← packQ_smul, ← packQ_add, smul_zero, add_zero, mul_zero,
    mul_one, zero_add]

lemma hasDerivAt_polar :
    HasDerivAt (fun t => (polar t u).1) (basisAt (polar t u) u.1) t := by
  have h : basisAt (polar t u) u.1 = packQ (Real.cos t • u.1) (-Real.sin t) := by
    simp only [basisAt, val_polar, mulQ, imQ_packQ, reQ_packQ, zero_smul, zero_add, zero_mul,
      zero_sub, dotProduct_smul, u.2, smul_eq_mul, mul_one]
    rw [cross3_smul, cross3_self, smul_zero, add_zero]
  simp_rw [h, val_polar, packQ_decomp]
  exact ((Real.hasDerivAt_sin t).smul_const _).add ((Real.hasDerivAt_cos t).smul_const _)

lemma hasDerivAt_exp_smul :
    HasDerivAt (fun t => (exp (t • v)).1) (basisAt (exp (t • v)) v) t := by
  have ht : HasDerivAt (fun t => t * rad v) (rad v) t := by
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const (rad v)
  have h := (hasDerivAt_polar _ (sph.toSph v)).scomp t ht
  have he : rad v • (sph.toSph v).1 = v := sph.rad_smul_incl_toSph v
  rw [← basis_smul, he] at h
  simp_rw [exp_smul]
  exact h

lemma hasDerivAt_exp_mul (q : S3) :
    HasDerivAt (fun t => (exp (t • v) * q).1) (basisAt (exp (t • v) * q) v) t := by
  rw [basisAt, val_mul, ← mulQ_assoc]
  exact (mulQL.flip q.1).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul t v)

lemma jac_exp_smul :
    jac (flat 3) S3 exp (t • v) *ᵥ v = frame (exp (t • v)) *ᵥ v := by
  apply sph.frame_injective (exp (t • v))
  rw [sph_frame_mulVec, sph.frame_jac (cd_exp _)]
  have hf := (sph.cdAt_iff_cm_incl.mp (cd_exp (k := 1) (t • v))).hasMDerivAt le_rfl
  have hv : HasDerivAt (fun t => t • v) v t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const v
  have hf2 := hasMDerivAt_flat.mp hf
  have hf3 := hf2.comp_hasDerivAt t hv
  exact hf3.unique (hasDerivAt_exp_smul t v)

lemma jac_exp_zero : jac (flat 3) S3 exp 0 = frame 1 := by
  apply ext_of_mulVec_single
  intro i
  simpa only [zero_smul, exp_zero] using jac_exp_smul 0 (Pi.single i 1)

lemma fderiv_incl_exp_zero :
    fderiv ℝ (fun v => (exp v).1) 0 v = packQ v 0 := by
  change fderiv ℝ (sph.incl ∘ exp) 0 v = _
  rw [← mderiv_flat, ← sph.frame_jac (cd_exp 0), jac_exp_zero, exp_zero,
    sph_frame_mulVec, basisAt, val_one, mulQ_one]

lemma chord_exp :
    rad ((exp v).1 - oneQ) = 2 * |Real.sin (rad v/2)| := by
  have hq (q : S3) : rad (q.1 - oneQ) ^ 2 = 2 * (1 - z q) := by
    have hz : q.1 ⬝ᵥ oneQ = z q := by
      rw [dot_Q, oneQ, imQ_packQ, reQ_packQ, dotProduct_zero, mul_one, zero_add]; rfl
    rw [rad_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub, q.2, hz,
      dotProduct_comm oneQ q.1, hz, show oneQ ⬝ᵥ oneQ = 1 from (1 : S3).2]
    ring
  apply (sq_eq_sq₀ (rad_nonneg _) (by positivity)).mp
  rw [hq, z_exp, mul_pow, sq_abs]
  have h := Real.cos_two_mul' (rad v / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  rarith [h, Real.cos_sq_add_sin_sq (rad v / 2)]

lemma chord_exp_le : rad ((exp v).1 - oneQ) ≤ rad v := by
  rw [chord_exp]
  have h := Real.abs_sin_le_abs (x := rad v / 2)
  rw [abs_of_nonneg (div_nonneg (rad_nonneg v) (show (0:ℝ) ≤ 2 by norm_num))] at h
  rarith [h]

lemma chord_exp_ge (hv : rad v ≤ π) : rad v / 2 ≤ rad ((exp v).1 - oneQ) := by
  rw [chord_exp]
  have hr := div_nonneg (rad_nonneg v) (show (0:ℝ) ≤ 2 by norm_num)
  have h := (Real.mul_le_sin hr (by linarith)).trans (le_abs_self _)
  have hπ : (1:ℝ) / 2 ≤ 2 / π := by
    rw [le_div_iff₀ Real.pi_pos]
    rarith [Real.pi_le_four]
  rarith [h, mul_le_mul_of_nonneg_right hπ hr]

lemma chord_right (p q a : S3) : rad ((p*a).1 - (q*a).1) = rad (p.1 - q.1) := by
  rw [val_mul, val_mul, ← sub_mulQ, rad, dot_mulQ, a.2, mul_one]; rfl

lemma chord_left (p q a : S3) : rad ((a*p).1 - (a*q).1) = rad (p.1 - q.1) := by
  rw [val_mul, val_mul, ← mulQ_sub, rad, dot_mulQ, a.2, one_mul]; rfl

end S3

namespace S3

variable {c : ℝ → S3} {f : S3 → E} {t : ℝ} {v : V 3}

lemma hasDerivAt_basis (hf : CmAt S3 1 f (c t))
    (hc : HasDerivAt (fun t => (c t).1) (basisAt (c t) v) t) :
    HasDerivAt (fun t => f (c t)) (∑ i, v i • Qderiv i f (c t)) t := by
  have h := sph.hasDerivAt_curve hf hc
  rw [← sph_frame_mulVec, sph.coframe_frame, mderiv_mulVec_fr] at h
  exact h

lemma hasDerivAt_basis_single {i : Fin 3} (hf : CmAt S3 1 f (c t))
    (hc : HasDerivAt (fun t => (c t).1) (basisAt (c t) (Pi.single i 1)) t) :
    HasDerivAt (fun t => f (c t)) (Qderiv i f (c t)) t := by
  have h := sph.hasDerivAt_curve hf hc
  rw [← sph_frame_col, sph.coframe_frame] at h
  exact h

lemma hasDerivAt_Qflow {q : S3} {i : Fin 3}
    (hf : CmAt S3 1 f (exp (t • (Pi.single i 1 : V 3)) * q)) :
    HasDerivAt (fun t => f (exp (t • (Pi.single i 1 : V 3)) * q))
      (Qderiv i f (exp (t • (Pi.single i 1 : V 3)) * q)) t :=
  hasDerivAt_basis_single (c := fun t => exp (t • (Pi.single i 1 : V 3)) * q) hf (hasDerivAt_exp_mul ..)

lemma hasDerivAt_Qflow_zero {q : S3} (hf : CmAt S3 1 f q) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => f (exp (t • (Pi.single i 1 : V 3)) * q)) (Qderiv i f q) 0 := by
  have he : exp ((0:ℝ) • (Pi.single i 1 : V 3)) * q = q := by
    rw [zero_smul, exp_zero, one_mul]
  have h := hasDerivAt_Qflow (t := 0) (q := q) (i := i) (f := f) (by rwa [he])
  rwa [he] at h

end S3

/-! ### Rotations of S² -/

namespace S2
variable (u : S2) (v : V 3)

lemma reg : Reg S2 k := sph.reg _ _

lemma cd_neg : Cd S2 S2 k (fun u => -u) := cd_sph_neg

def rotMat (u : S2) : Mat 3 3 :=
  Matrix.of fun i j => cross3 (Pi.single j 1) u.1 i

lemma frame_def : frame u = sph.coframe u * rotMat u := rfl
lemma coframe_def : coframe u = (rotMat u)ᵀ * sph.frame u := rfl

lemma rotMat_mulVec : rotMat u *ᵥ v = cross3 v u.1 :=
  mulVec_of_cols (fun v => cross3 v u.1) (fun _ _ => add_cross3 ..)
    (fun _ _ => smul_cross3 ..) v

lemma transpose_rotMat_mulVec : (rotMat u)ᵀ *ᵥ v = cross3 u.1 v := by
  funext i
  change cross3 (Pi.single i 1) u.1 ⬝ᵥ v = _
  rw [cross3_dot, single_dotProduct, one_mul]

lemma sph_frame_mulVec : sph.frame u *ᵥ (frame u *ᵥ v) = cross3 v u.1 := by
  rw [frame_def, ← mulVec_mulVec, rotMat_mulVec]
  apply sph.frame_coframe_of_ortho
  change u.1 ⬝ᵥ _ = 0
  rw [cross3_swap, dotProduct_neg, dot_cross3_self, neg_zero]

lemma sph_frame_mul : sph.frame u * frame u = rotMat u := by
  exact ext_of_mulVec_single fun _ => by rw [← mulVec_mulVec, sph_frame_mulVec, rotMat_mulVec]

lemma sph_frame_col (i : Fin 3) :
    sph.frame u *ᵥ (frame u).col i = cross3 (Pi.single i 1) u.1 := by
  rw [← mulVec_single_one, sph_frame_mulVec]

lemma coframe_mulVec (w : V 2) : coframe u *ᵥ w = cross3 u.1 (sph.frame u *ᵥ w) := by
  rw [coframe_def, ← mulVec_mulVec, transpose_rotMat_mulVec]

lemma frame_coframe (w : V 2) : frame u *ᵥ (coframe u *ᵥ w) = w := by
  apply sph.frame_injective u
  have h : u.1 ⬝ᵥ (sph.frame u *ᵥ w) = 0 := sph.dot_frame u w
  rw [sph_frame_mulVec, coframe_mulVec, cross3_swap, cross3_cross3, h, zero_smul,
    u.2, one_smul, zero_sub, neg_neg]

lemma coframe_frame :
    coframe u *ᵥ (frame u *ᵥ v) = v - (u.1 ⬝ᵥ v) • u.1 := by
  rw [coframe_mulVec, sph_frame_mulVec, cross3_cross3, u.2, one_smul]

lemma frame_val : frame u *ᵥ u.1 = 0 := by
  apply sph.frame_injective u
  rw [sph_frame_mulVec, cross3_self, mulVec_zero]

lemma frame_mul_coframe : frame u * coframe u = 1 := by
  exact ext_of_mulVec_single fun _ => by rw [← mulVec_mulVec, frame_coframe, one_mulVec]

lemma cm_rotMat : Cm S2 k rotMat :=
  cm_matrix.mpr fun i j =>
    (sph.cm_incl.postcomp (cross3L (Pi.single j 1)).contDiff).apply i

lemma isDFrame : IsDFrame S2 frame coframe :=
  (isDFrame_sph 2).modify cm_rotMat cm_rotMat.matrix_transpose frame_mul_coframe

end S2

lemma Rderiv_incl (i : Fin 3) (u : S2) :
    Rderiv i sph.incl u = cross3 (Pi.single i 1) u.1 :=
  (sph.mderiv_incl ..).trans (S2.sph_frame_col u i)

lemma Rderiv_basis (i : Fin 3) (v : V 3) (u : S2) :
    Rderiv i (fun u => cross3 v u.1) u = cross3 v (cross3 (Pi.single i 1) u.1) :=
  (frD_clm S2.frame sph.cm_incl.cmAt (cross3L v) i).trans
    (congrArg (cross3 v) (Rderiv_incl i u))

lemma cross3_comm (v w u : V 3) :
    cross3 v (cross3 w u) - cross3 w (cross3 v u) = cross3 (cross3 v w) u := by
  rw [cross3_cross3, cross3_cross3, cross3_swap, cross3_cross3,
    dotProduct_comm u w, dotProduct_comm u v, dotProduct_comm w v]
  abel

namespace S2

lemma frBracket_formula (u : S2) (i j : Fin 3) :
    frBracket S2 frame i j u = frame u *ᵥ fun k => -eps3 i j k := by
  apply sph.mderiv_incl_injective u
  rw [← isDFrame.commutator sph.cm_incl.cmAt, sph.mderiv_incl, sph_frame_mulVec]
  change Rderiv i (Rderiv j sph.incl) u - Rderiv j (Rderiv i sph.incl) u =
    cross3 (-cross3 (Pi.single i 1 : V 3) (Pi.single j 1)) u.1
  rw [funext (Rderiv_incl i), funext (Rderiv_incl j), Rderiv_basis, Rderiv_basis,
    cross3_comm, cross3_swap (Pi.single j 1)]

end S2

section R
variable {u : S2} {f : S2 → E}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CmAt.Rderiv (hf : CmAt S2 ∞ f u) (i : Fin 3) :
    CmAt S2 ∞ (Rderiv i f) u :=
  hf.frD S2.isDFrame i (by simp)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CmAt.Rderivs (hf : CmAt S2 ∞ f u) (is : List (Fin 3)) :
    CmAt S2 ∞ (Rderivs is f) u :=
  hf.frDs_infty S2.isDFrame is

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cm.Rderiv (hf : Cm S2 ∞ f) (i : Fin 3) :
    Cm S2 ∞ (Rderiv i f) :=
  hf.frD S2.isDFrame i (by simp)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cm.Rderivs (hf : Cm S2 ∞ f) (is : List (Fin 3)) :
    Cm S2 ∞ (Rderivs is f) :=
  hf.frDs_infty S2.isDFrame is

lemma Rderiv_bracket (hf : CmAt S2 2 f u) (i j : Fin 3) :
    Rderiv i (Rderiv j f) u - Rderiv j (Rderiv i f) u =
    ∑ k, (-eps3 i j k) • Rderiv k f u :=
  S2.isDFrame.commutator_of_bracket hf (S2.frBracket_formula ..)

lemma sum_Rderiv_val : ∑ i, u.1 i • Rderiv i f u = 0 := by
  unfold Rderiv
  rw [← mderiv_mulVec_fr, S2.frame_val, map_zero]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CdAt.rotateS2 {P : M → S3} {U : M → S2}
    (hp : CdAt M S3 k P x) (hu : CdAt M S2 k U x) :
    CdAt M S2 k (fun x => S2.rotate (P x) (U x)) x :=
  sph.cdAt_iff_cm_incl.mpr ((S3.cm_rotate.cmAt.comp x hp).matrix_mulVec
    (sph.cdAt_iff_cm_incl.mp hu))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cd.rotateS2 {P : M → S3} {U : M → S2}
    (hp : Cd M S3 k P) (hu : Cd M S2 k U) :
    Cd M S2 k (fun x => S2.rotate (P x) (U x)) :=
  fun x => (hp x).rotateS2 (hu x)

namespace S2
variable (u) (q : S3)

lemma cd_rotate : Cd S2 S2 k (rotate q) := cd_const.rotateS2 reg.id

lemma cd_spin : Cd S3 S2 k (fun q => rotate q u) := S3.reg.id.rotateS2 cd_const

lemma jac_rotate : jac S2 S2 (rotate q) u * frame u = frame (rotate q u) * S3.rotate q := by
  apply ext_of_mulVec_single
  intro i
  apply sph.frame_injective (rotate q u)
  rw [← mulVec_mulVec, sph.frame_jac_clm (P := rotate q) (matCL 3 3 (S3.rotate q))
    (fun _ => rfl), sph_frame_mulVec, ← mulVec_mulVec, sph_frame_mulVec]
  exact S3.rotate_cross3 ..

lemma jac_neg : jac S2 S2 (fun u => -u) u * frame u = frame (-u) := by
  apply ext_of_mulVec_single
  intro i
  apply sph.frame_injective (-u)
  rw [← mulVec_mulVec, sph.frame_jac_clm (P := fun u : S2 => -u)
    (-ContinuousLinearMap.id ..) (fun _ => rfl), sph_frame_mulVec, sph_frame_mulVec]
  exact (cross3_neg ..).symm

lemma jac_spin_col (i : Fin 3) :
    jac S3 S2 (fun q => rotate q u) q *ᵥ (S3.frame q).col i =
    (2 : ℝ) • (frame (rotate q u)).col i := by
  apply sph.frame_injective (rotate q u)
  rw [mulVec_smul, sph_frame_col, sph.frame_jac (cd_spin u q)]
  exact Qderiv_rotate_mulVec q i u.1

lemma jac_spin :
    jac S3 S2 (fun q => rotate q u) q * S3.frame q = (2 : ℝ) • frame (rotate q u) := by
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, smul_mulVec, mulVec_single_one, mulVec_single_one, jac_spin_col]

end S2

lemma Rderiv_rotate {q : S3} (hf : CmAt S2 1 f (S2.rotate q u)) (i : Fin 3) :
    Rderiv i (fun u => f (S2.rotate q u)) u =
    ∑ j, S3.rotate q j i • Rderiv j f (S2.rotate q u) :=
  frD_comp_of_mat hf (S2.cd_rotate q u) (S2.jac_rotate u q) i

lemma Rderiv_neg_arg (hf : CmAt S2 1 f (-u)) (i : Fin 3) :
    Rderiv i (fun u => f (-u)) u = Rderiv i f (-u) :=
  frD_comp_of_exact hf (S2.cd_neg u) (S2.jac_neg u) i

lemma Qderiv_spin {q : S3} (hf : CmAt S2 1 f (S2.rotate q u)) (i : Fin 3) :
    Qderiv i (fun q => f (S2.rotate q u)) q = (2 : ℝ) • Rderiv i f (S2.rotate q u) := by
  unfold Qderiv
  rw [frD_comp_mderiv (P := fun q => S2.rotate q u) _ hf (S2.cd_spin u q),
    S2.jac_spin_col, map_smul]
  rfl

namespace S2

variable {t : ℝ}

lemma hasDerivAt_basis {c : ℝ → S2} {v : V 3} (hf : CmAt S2 1 f (c t))
    (hc : HasDerivAt (fun t => (c t).1) (cross3 v (c t).1) t) :
    HasDerivAt (fun t => f (c t)) (∑ i, v i • Rderiv i f (c t)) t := by
  have h := sph.hasDerivAt_curve hf hc
  rw [← sph_frame_mulVec, sph.coframe_frame, mderiv_mulVec_fr] at h
  exact h

lemma hasDerivAt_basis_single {c : ℝ → S2} {i : Fin 3} (hf : CmAt S2 1 f (c t))
    (hc : HasDerivAt (fun t => (c t).1) (cross3 (Pi.single i 1) (c t).1) t) :
    HasDerivAt (fun t => f (c t)) (Rderiv i f (c t)) t := by
  have h := sph.hasDerivAt_curve hf hc
  rw [← sph_frame_col, sph.coframe_frame] at h
  exact h

lemma hasDerivAt_spin (t : ℝ) (v : V 3) (u : S2) :
    HasDerivAt (fun t => (rotate (S3.exp (t • v)) u).1)
      ((2 : ℝ) • cross3 v (rotate (S3.exp (t • v)) u).1) t := by
  have hd := cd_spin (k := 1) u (S3.exp (t • v))
  have h := sph.hasDerivAt_curve (c := fun t => S3.exp (t • v))
    (sph.cdAt_iff_cm_incl.mp hd) (S3.hasDerivAt_exp_smul t v)
  rw [← S3.sph_frame_mulVec, sph.coframe_frame, ← sph.frame_jac hd,
    mulVec_mulVec v, jac_spin, smul_mulVec, mulVec_smul, sph_frame_mulVec] at h
  exact h

lemma hasDerivAt_spin_half (t : ℝ) (v : V 3) (u : S2) :
    HasDerivAt (fun t => (rotate (S3.exp ((t/2) • v)) u).1)
      (cross3 v (rotate (S3.exp ((t/2) • v)) u).1) t := by
  have h := hasDerivAt_spin t ((2:ℝ)⁻¹ • v) u
  rw [smul_cross3, smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at h
  simpa only [smul_smul, div_eq_mul_inv] using h

lemma hasDerivAt_Rflow {i : Fin 3}
    (hf : CmAt S2 1 f (rotate (S3.exp ((t/2) • (Pi.single i 1 : V 3))) u)) :
    HasDerivAt (fun t => f (rotate (S3.exp ((t/2) • (Pi.single i 1 : V 3))) u))
      (Rderiv i f (rotate (S3.exp ((t/2) • (Pi.single i 1 : V 3))) u)) t :=
  hasDerivAt_basis_single
    (c := fun t => rotate (S3.exp ((t/2) • (Pi.single i 1 : V 3))) u)
    hf (hasDerivAt_spin_half ..)

lemma hasDerivAt_Rflow_zero (hf : CmAt S2 1 f u) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => f (rotate (S3.exp ((t/2) • (Pi.single i 1 : V 3))) u))
      (Rderiv i f u) 0 := by
  have he : rotate (S3.exp (((0:ℝ)/2) • (Pi.single i 1 : V 3))) u = u := by
    rw [zero_div, zero_smul, S3.exp_zero, rotate_one]
  have h := hasDerivAt_Rflow (t := 0) (u := u) (i := i) (f := f) (by rwa [he])
  rwa [he] at h

end S2
end R

/-! ### Chain rule into spheres -/

namespace S3

variable {P : M → S3} {f : S3 → E}

lemma coframe_jac (hP : CdAt M S3 1 P x) (v : V m) :
    coframe (P x) *ᵥ (jac M S3 P x *ᵥ v) =
    imQ (mulQ (mderiv M (fun x => (P x).1) x v) ((P x)⁻¹).1) := by
  rw [coframe_mulVec, sph.frame_jac hP]; rfl

lemma mderiv_comp_sum (hf : CmAt S3 1 f (P x)) (hP : CdAt M S3 1 P x) (v : V m) :
    mderiv M (fun x => f (P x)) x v =
    ∑ i, imQ (mulQ (mderiv M (fun x => (P x).1) x v) ((P x)⁻¹).1) i • Qderiv i f (P x) := by
  rw [← coframe_jac hP]
  exact (mderiv_comp x hf hP v).trans (isDFrame.expand _)

lemma frD_comp_sum (fr : M → Mat m n) (hf : CmAt S3 1 f (P x)) (hP : CdAt M S3 1 P x)
    (j : Fin n) :
    frD M fr j (fun x => f (P x)) x =
    ∑ i, imQ (mulQ (frD M fr j (fun x => (P x).1) x) ((P x)⁻¹).1) i • Qderiv i f (P x) :=
  mderiv_comp_sum hf hP _

end S3

namespace S2

variable {P : M → S2} {f : S2 → E}

lemma coframe_jac (hP : CdAt M S2 1 P x) (v : V m) :
    coframe (P x) *ᵥ (jac M S2 P x *ᵥ v) =
    cross3 (P x).1 (mderiv M (fun x => (P x).1) x v) := by
  rw [coframe_mulVec, sph.frame_jac hP]; rfl

lemma mderiv_comp_sum (hf : CmAt S2 1 f (P x)) (hP : CdAt M S2 1 P x) (v : V m) :
    mderiv M (fun x => f (P x)) x v =
    ∑ i, cross3 (P x).1 (mderiv M (fun x => (P x).1) x v) i • Rderiv i f (P x) := by
  rw [← coframe_jac hP]
  exact (mderiv_comp x hf hP v).trans (isDFrame.expand _)

lemma frD_comp_sum (fr : M → Mat m n) (hf : CmAt S2 1 f (P x)) (hP : CdAt M S2 1 P x)
    (j : Fin n) :
    frD M fr j (fun x => f (P x)) x =
    ∑ i, cross3 (P x).1 (frD M fr j (fun x => (P x).1) x) i • Rderiv i f (P x) :=
  mderiv_comp_sum hf hP _

end S2
end ADS

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
