module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Plane.Plane
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.WaveFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Plane profile calculations

* `kData`: linear second-form readout and wave response.
* Correction of frame by rotation: explicit coframe and connection amplitudes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Plane.Calc

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix TensorRing.Gen

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open _root_.Matrix
open CEFE CEFE.Wave

/-! ## Positive branch -/

variable {G : Mat 4 4}

lemma pull₁_cov (m : Mat 4 4) (l : V 4) : pull₁ m l = mᵀ *ᵥ l := by
  funext i
  simp [pull₁, push, sum4_eq, mulVec, dotProduct]

lemma sp_cov (G : Mat 4 4) (l : V 4) :
    sp ((sliceCoframe G)ᵀ *ᵥ l) = (cholesky (sliceMetric G))ᵀ *ᵥ sp l := by
  funext i
  change (sliceCoframe G).col i.succ ⬝ᵥ l = _
  rw [sliceCoframe_spatial, dotProduct_comm, Bichar.dot_tx_zero, dotProduct_comm]
  rfl

lemma wav_space (hg : Sliced G) (η : V 3) :
    Bichar.wav G η = (sliceCoframe G)ᵀ *ᵥ tx (size (sliceMetric G) η)
      (co (sliceMetric G) η) := by
  have hf : Bichar.WaveFrame G (eta 4) (sliceCoframe G) :=
    ⟨hg, sliced_eta _, ⟨1, one_pos, by rw [hg.sliceCoframe_pull, one_smul]⟩,
      sliceNormal G, hg.sliceNormal_time, by simp [hg.sliceCoframe_normal]⟩
  have e := hf.wav_back (co (sliceMetric G) η)
  rw [Bichar.WaveFrame.back, Bichar.WaveFrame.wav_eta, sp_cov, sp_tx,
    co_back hg.sliceMetric_posDef] at e
  exact e

public lemma wav_eq_freq (hg : Sliced G) (η : V 3) :
    Bichar.wav G η = freq (sliceCoframe G) (size (sliceMetric G) η)
      (normal (sliceMetric G) η) := by
  rw [wav_space hg, freq, pull₁_cov, join_eq_tx, ← size_normal]
  simp [← tx_smul]

public lemma size_eq_normal (hg : Sliced G) (η : V 3) :
    size (sliceMetric G) η = Bichar.wav G η ⬝ᵥ sliceNormal G := by
  rw [wav_space hg, mulVec_transpose, ← dotProduct_mulVec, hg.sliceCoframe_normal]
  simp

/-! ## Profile decomposition -/

lemma extend_transpose {n : V 3} {v : Pol} (hv : IsTT n v) :
    (extend v)ᵀ = extend v := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [extend_zero, extend_spatial, hv.symm]

lemma eta_extend (v : Pol) : eta 4 * (extend v)ᵀ = (extend v)ᵀ := by
  ext i j
  change (eta 4 *ᵥ extend v j) i = extend v j i
  rw [eta_mulVec_apply]
  split <;> simp_all [extend_zero]

lemma legs_polForm (m : Mat 4 4) (n : V 3) (v : Pol) :
    legsMat (polForm m n v) = (2:ℝ)⁻¹ • ((extend (tt n v))ᵀ * m) := by
  rw [polForm, pull₁, legsMat_push, transpose_transpose, ← Matrix.smul_mul]
  congr 1
  generalize tt n v = w
  ext i j
  have e : ∀ {α : Type} (t : α) (x : Fin 3 → α) (k : Fin 3), join t x k.succ = x k := by
    intros _ _ _ k; fin_cases k <;> rfl
  cases j using Fin.cases
  · rw [Matrix.smul_apply, transpose_apply, (extend_zero ..).1, smul_zero]
    rfl
  next j =>
    simp [legsMat, e, join_eq_tx, extend]

lemma legs_long (ζ l : V 4) : legsMat (long4 ζ l) = vecMulVec l ζ := by
  ext i j; exact mul_comm (ζ j) (l i)

def symE : Pol →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => (2:ℝ)⁻¹ • (extend v + (extend v)ᵀ)
    map_add' := by
      intro v w
      have e : extend (v+w) = extend v + extend w := by
        ext i j
        cases i using Fin.cases <;> cases j using Fin.cases <;>
          simp [extend_zero, extend_spatial]
      rw [e, transpose_add, add_add_add_comm, smul_add]
    map_smul' := by
      intro r v
      have e : extend (r • v) = r • extend v := by
        ext i j
        cases i using Fin.cases <;> cases j using Fin.cases <;>
          simp [extend_zero, extend_spatial]
      rw [RingHom.id_apply, e, transpose_smul, ← smul_add, smul_comm _ r]
  }

lemma symE_tt {n : V 3} {v : Pol} (hv : IsTT n v) :
    symE v = extend v := by
  change (2:ℝ)⁻¹ • (extend v + (extend v)ᵀ) = _
  rw [extend_transpose hv, ← two_smul ℝ, inv_smul_smul₀ (by norm_num)]

def flat (m : Mat 4 4) (l : V 4) := mᵀ *ᵥ eta 4 *ᵥ l

lemma profile_expand (m : Mat 4 4) (ζ : V 4) (n : V 3) (v : Pol) (l : V 4) :
    profile m ζ n v l =
      pull (symE (tt n v)) m + (vecMulVec ζ (flat m l) + vecMulVec (flat m l) ζ) := by
  let f := legsMat (polForm m n v + long4 ζ l)
  let p := extend (tt n v)
  have e : mᵀ * eta 4 * f =
      (2:ℝ)⁻¹ • pull pᵀ m + vecMulVec (flat m l) ζ := by
    rw [show f = legsMat (polForm m n v) + legsMat (long4 ζ l) from rfl,
      legs_polForm, legs_long, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (eta 4), eta_extend, ← Matrix.mul_assoc, mul_vecMulVec,
      flat, mulVec_mulVec]
    rfl
  change mᵀ * eta 4 * f + fᵀ * eta 4 * m = pull ((2:ℝ)⁻¹ • (p + pᵀ)) m + _
  have h : fᵀ * eta 4 * m = (mᵀ * eta 4 * f)ᵀ := by
    simp [transpose_mul, (isSymm_eta _).eq, Matrix.mul_assoc]
  have et : (pull pᵀ m)ᵀ = pull p m := by simp [pull, transpose_mul, Matrix.mul_assoc]
  rw [h, e, transpose_add, transpose_smul, et, transpose_vecMulVec, smul_pull,
    add_pull, smul_add]
  abel

public lemma profile_eq [LiftAPI] (m : Mat 4 4) (ζ : V 4) {n : V 3}
    (hn : dot n n = 1) (v : Pol) (l : V 4) :
    profile m ζ n v l =
      let y := mᵀ *ᵥ eta 4 *ᵥ l
      pull (extend (tt n v)) m + (vecMulVec ζ y + vecMulVec y ζ) := by
  rw [profile_expand, symE_tt (LiftAPI.isTT_tt hn v)]
  rfl

public lemma linear_profile [LiftAPI] (m : Mat 4 4) (ζ : V 4) (n : V 3) :
    IsLinearMap ℝ (fun z : Pol × V 4 => profile m ζ n z.1 z.2) := by
  constructor
  · intro a b
    simp only [profile_expand, Prod.fst_add, Prod.snd_add, (LiftAPI.linear_tt n).map_add,
      flat, mulVec_add, map_add, add_pull, vecMulVec_add, add_vecMulVec]
    abel
  · intro c a
    simp only [profile_expand, Prod.smul_fst, Prod.smul_snd, (LiftAPI.linear_tt n).map_smul,
      flat, mulVec_smul, map_smul, smul_pull, vecMulVec_smul, smul_vecMulVec, smul_add]

public lemma mode_smul (G : Mat 4 4) (η : V 3) (v : Pol) (l : V 4) {r : ℝ} (hr : 0 < r) :
    mode G (r • η) v (r⁻¹ • l) = mode G η v l := by
  rw [mode, mode, Bichar.wav_smul G η hr.le, normal_smul _ _ hr]
  simp only [profile_expand, flat, mulVec_smul, smul_vecMulVec, vecMulVec_smul,
    smul_inv_smul₀ hr.ne', inv_smul_smul₀ hr.ne']

section
variable {k : ℕ∞ω} [LiftAPI]

lemma smooth_profile {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {m : X → Mat 4 4} {ζ : X → V 4} {n : X → V 3} {v : X → Pol} {l : X → V 4}
    (cm : ContDiffAt ℝ k m x) (cz : ContDiffAt ℝ k ζ x) (cn : ContDiffAt ℝ k n x)
    (cv : ContDiffAt ℝ k v x) (cl : ContDiffAt ℝ k l x) :
    ContDiffAt ℝ k (fun z => profile (m z) (ζ z) (n z) (v z) (l z)) x := by
  simp only [profile_expand]
  have cy : ContDiffAt ℝ k (fun z => flat (m z) (l z)) x :=
    cm.matrix_transpose.matrix_mulVec (contDiffAt_const.matrix_mulVec cl)
  have cp := (LiftAPI.cd_tt k).comp₂_contDiffAt cn cv
  exact ((symE.contDiff.comp_contDiffAt x cp).pull cm).add
    ((cd_vecMulVec cz cy).add (cd_vecMulVec cy cz))

public lemma cd_profile (k : ℕ∞ω) : ContDiff ℝ k
    (fun z : Mat 4 4 × V 4 × V 3 × Pol × V 4 =>
      profile z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) :=
  contDiff_iff_contDiffAt.mpr fun _ => smooth_profile
    contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd.fst
    contDiffAt_snd.snd.snd.fst contDiffAt_snd.snd.snd.snd

public lemma cd_mode {η : V 3} (hg : Sliced G) (he : η ≠ 0) (v : Pol) (l : V 4) :
    ContDiffAt ℝ k (fun z => mode z.1 z.2.1 z.2.2.1 z.2.2.2) (G,η,v,l) := by
  apply smooth_profile
  · exact hg.contDiffAt_sliceCoframe.comp (G,η,v,l) contDiffAt_fst
  · exact Bichar.WaveFrame.cd_wave contDiffAt_fst contDiffAt_snd.fst hg he
  · exact (cd_normal hg.sliceMetric_posDef he).comp (G,η,v,l)
      (f := fun z => (sliceMetric z.1, z.2.1))
      (contDiffAt_fst.sliceMetric.prodMk contDiffAt_snd.fst)
  · exact contDiffAt_snd.snd.fst
  · exact contDiffAt_snd.snd.snd

end

/-! ## Reading spatial profiles -/

lemma slice_symE (v : Pol) :
    sliceMetric (symE v) = (2:ℝ)⁻¹ • (Matrix.of v + (Matrix.of v)ᵀ) := by
  change sliceMetric ((2:ℝ)⁻¹ • (extend v + (extend v)ᵀ)) = _
  ext
  simp [sliceMetric, extend_spatial, mul_add]

lemma slice_pull (G : Mat 4 4) (p : Mat 4 4) :
    sliceMetric (pull p (sliceCoframe G)) =
      pull (sliceMetric p) (cholesky (sliceMetric G)) := by
  ext i j
  change pull p _ i.succ j.succ = _
  rw [pull_apply, pull_apply, sliceCoframe_spatial, sliceCoframe_spatial, bil_sliceMetric]

lemma sp_flat (G : Mat 4 4) (l : V 4) :
    sp (flat (sliceCoframe G) l) = (cholesky (sliceMetric G))ᵀ *ᵥ sp l := by
  rw [flat, sp_cov]
  congr 1
  exact flip_sp l

lemma slice_long (x y : V 4) :
    sliceMetric (vecMulVec x y) = vecMulVec (sp x) (sp y) := rfl

lemma slice_add (p q : Mat 4 4) :
    sliceMetric (p + q) = sliceMetric p + sliceMetric q := rfl

public lemma slice_mode (G : Mat 4 4) (η : V 3) (v : Pol) (l : V 4) :
    sliceMetric (mode G η v l) = ac (sliceMetric G) η v l := by
  rw [mode, profile_expand, slice_add, slice_add, slice_long, slice_long,
    Bichar.sp_wav, sp_flat, slice_pull, slice_symE]
  rfl

lemma normal_symE (hg : Sliced G) (v : Pol) :
    pull (symE v) (sliceCoframe G) *ᵥ sliceNormal G = 0 := by
  have e : symE v *ᵥ Pi.single 0 1 = 0 := by
    change ((2:ℝ)⁻¹ • (extend v + (extend v)ᵀ)) *ᵥ Pi.single 0 1 = 0
    funext i
    simp [mulVec, extend_zero]
  rw [pull, ← mulVec_mulVec, hg.sliceCoframe_normal, ← mulVec_mulVec, e, mulVec_zero]

lemma normal_flat (hg : Sliced G) (l : V 4) :
    flat (sliceCoframe G) l ⬝ᵥ sliceNormal G = -l 0 := by
  rw [flat, mulVec_transpose, ← dotProduct_mulVec, hg.sliceCoframe_normal]
  simp [eta_mulVec_apply]

lemma normal_mode (hg : Sliced G) (η : V 3) (v : Pol) (l : V 4) :
    mode G η v l *ᵥ sliceNormal G =
      (-l 0) • Bichar.wav G η + size (sliceMetric G) η • flat (sliceCoframe G) l := by
  rw [mode, profile_expand, add_mulVec, normal_symE hg, zero_add, add_mulVec,
    vecMulVec_mulVec, vecMulVec_mulVec, normal_flat hg, ← size_eq_normal hg]

  rw [op_smul_eq_smul, op_smul_eq_smul]

lemma kOp_apply (ν : V 4) (d : Frm (Mat 4 4)) (i j : Fin 3) :
    kOp ν d i j =
      -(2:ℝ)⁻¹ * ∑ l, ν l *
        (d i.succ j.succ l + d j.succ i.succ l - d l i.succ j.succ) := rfl

lemma kOp_long (ν ζ : V 4) (a : Mat 4 4) :
    kOp ν (long4 ζ a) =
      ((ζ ⬝ᵥ ν)/2) • sliceMetric a - (2:ℝ)⁻¹ •
        (vecMulVec (sp ζ) (sp (a *ᵥ ν)) + vecMulVec (sp (a *ᵥ ν)) (sp ζ)) := by
  ext i j
  rw [kOp_apply]
  simp only [long4, sliceMetric, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    vecMulVec_apply, sp, submatrix_apply, mulVec, dotProduct]
  tensor_ring

public lemma kData_mode (hg : Sliced G) (η : V 3) (v : Pol) (l : V 4) :
    kData G (long4 (Bichar.wav G η) (mode G η v l)) = bc (sliceMetric G) η v l := by
  rw [kData, kOp_long, ← size_eq_normal hg, normal_mode hg, sp_add, sp_smul,
    Bichar.sp_wav, sp_smul, sp_flat, slice_mode]
  simp only [ac, bc, vecMulVec_add, vecMulVec_smul, add_vecMulVec, smul_vecMulVec]
  ext
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  tensor_ring!

public lemma sliceData_eq [SecondAPI] (g : V 4 → Mat 4 4) (t : ℝ) (x : V 3)
    (hg : Sliced (g (tx t x))) :
    Coord.sliceData g t x =
      (sliceMetric (g (tx t x)), kData (g (tx t x)) (parts g (tx t x))) := by
  rw [Coord.sliceData]
  congr 1
  ext i j
  rw [Coord.second, of_apply, show Coord.acc g (tx t) x i j =
    fun a : Fin 4 => (@Coord.christ 4 g (tx t x)) a i.succ j.succ from Coord.acc_tx .., kData, kOp_apply]
  simp only [bil, dotProduct, mulVec, Coord.christ, parts]
  have h (a b) : ∑ k, g (tx t x) a k * (g (tx t x))⁻¹ k b = if a = b then 1 else 0 := by
    rw [← mul_apply, mul_nonsing_inv _ hg.det_ne.isUnit, one_apply]
  tensor_ring! [h]

/-! ## Internal normal form

In spatial orthonormal coordinates, write out metric amplitude `a`,
second form amplitude `b`, and leg correction `leg` (time row `boost`).
This will also serve for the stress calculation.
-/

section

-- Expose the normal form to the stress file.

@[expose] public section

structure Shape where
  t : ℝ
  n : V 3
  w : Mat 3 3
  q : V 3
  u : ℝ

def shape (h : Mat 3 3) (η : V 3) (v : Pol) (l : V 4) : Shape :=
  ⟨size h η, normal h η, Matrix.of (TT h η v), sp l, l 0⟩

namespace Shape
variable (s : Shape)

structure TT : Prop where
  unit : ∑ i, s.n i * s.n i = 1
  trans (j : Fin 3) : ∑ i, s.n i * s.w i j = 0
  symm (i j : Fin 3) : s.w i j = s.w j i
  tr : ∑ i, s.w i i = 0

def a : Mat 3 3 :=
  Matrix.of fun i j => s.w i j + s.t * (s.n i * s.q j + s.n j * s.q i)

def b : Mat 3 3 :=
  Matrix.of fun i j => s.t / 2 * s.w i j + s.t ^ 2 * s.u * s.n i * s.n j

def leg : Mat 3 3 :=
  Matrix.of fun i j => s.w i j / 2 + s.t * s.q i * s.n j

def boost : V 3 :=
  fun i => s.t * s.u * s.n i

/-- Christoffel amplitude in the internal frame. Upper index first. -/
def gamma (k i j : Fin 3) :=
  s.t / 2 * (s.n i * s.w j k + s.n j * s.w i k - s.n k * s.w i j) +
    s.t ^ 2 * s.n i * s.n j * s.q k

lemma coamp_eq (hs : s.TT) : coamp s.n s.a = s.leg := by
  ext
  simp only [coamp, a, leg, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    mul_apply, vecMulVec_apply, of_apply]
  tensor_ring [hs.symm, hs.trans, hs.unit]

lemma boost_eq (hs : s.TT) :
    (bil s.b s.n s.n / s.t) • s.n = s.boost := by
  have e : bil s.b s.n s.n = (s.t * s.u) * s.t := by
    simp only [bil, mulVec, dotProduct, b, of_apply]
    tensor_ring [hs.trans, hs.unit]
  by_cases ht : s.t = 0
  · funext; simp [ht, boost]
  · rw [e, mul_div_cancel_right₀ _ ht]
    rfl

lemma leg_sym (hs : s.TT) : s.leg + s.legᵀ = s.a := by
  ext
  simp only [leg, a, of_apply, transpose_apply, Matrix.add_apply]
  tensor_ring [hs.symm]

def cov (c : Mat 3 3) := cᵀ *ᵥ (s.t • s.n)

lemma mul_kr {c r : Mat 3 3} (h : c * r = 1) (i j : Fin 3) :
    ∑ k, c i k * r k j = if i = j then 1 else 0 := by rw [← mul_apply, h, one_apply]

lemma gamma_eq {c r h : Mat 3 3} (hcr : c * r = 1) (hi : h⁻¹ = r * rᵀ) (hs : s.TT)
    (k i j : Fin 3) :
    christSlot h (long3 (s.cov c) (pull s.a c)) i k j =
      ∑ p, ∑ d, ∑ e, r k p * c d i * c e j * s.gamma p d e := by
  simp only [christSlot, pull, long3, of_apply, hi, mul_apply, Matrix.smul_apply,
    cov, mulVec, dotProduct, Pi.smul_apply, transpose_apply, a, gamma]
  tensor_ring [mul_kr hcr, hs.symm]

end Shape

section
variable [LiftAPI] {h : Mat 3 3} {η : V 3}
  (hp : h.PosDef) (he : η ≠ 0) (v : Pol) (l : V 4)
include hp he

lemma shape_tt : (shape h η v l).TT := by
  have hv := isTT_TT hp he v
  refine ⟨?_, ?_, hv.symm, ?_⟩
  · simpa only [shape, dot_eq, dotProduct] using normal_unit hp he
  · intro j
    simpa [shape, contract3, sum3_eq, Finset.sum_apply] using congrFun hv.transverse j
  · simpa only [shape, of_apply, tracePol, sum3_eq] using hv.trace

omit [LiftAPI] he in
lemma shape_cov : (shape h η v l).cov (cholesky h) = η := by
  rw [Shape.cov, shape]
  simp only [size_normal, co_back hp]

lemma shape_transv :
    transv h η v = pull (shape h η v l).w (cholesky h) := by
  let s := shape h η v l
  have w : s.wᵀ = s.w := by ext; exact (shape_tt hp he v l).symm ..
  change pull ((2:ℝ)⁻¹ • (s.w + s.wᵀ)) _ = _
  rw [w, ← two_smul ℝ, inv_smul_smul₀ (by norm_num)]

lemma ac_shape : ac h η v l = pull (shape h η v l).a (cholesky h) := by
  let s := shape h η v l
  let c := cholesky h
  rw [ac, shape_transv hp he v l]
  change pull s.w c + (vecMulVec η (cᵀ *ᵥ s.q) + vecMulVec (cᵀ *ᵥ s.q) η) = pull s.a c
  rw [← show s.cov c = η from shape_cov hp v l]
  ext
  simp only [pull, Matrix.add_apply, vecMulVec_apply, Shape.cov, mulVec, dotProduct,
    Pi.smul_apply, mul_apply, transpose_apply, Shape.a, of_apply]
  tensor_ring

lemma bc_shape : bc h η v l = pull (shape h η v l).b (cholesky h) := by
  let s := shape h η v l
  let c := cholesky h
  rw [bc, shape_transv hp he v l]
  change (s.t/2) • pull s.w c + s.u • vecMulVec η η = pull s.b c
  rw [← show s.cov c = η from shape_cov hp v l]
  ext
  simp only [pull, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Shape.cov, mulVec,
    dotProduct, Pi.smul_apply, mul_apply, transpose_apply, Shape.b, of_apply]
  tensor_ring

end

lemma chol_inv {h : Mat 3 3} (hp : h.PosDef) :
    h⁻¹ = (cholesky h)⁻¹ * (cholesky h)⁻¹ᵀ := by
  conv_lhs => rw [← cholesky_spec hp]
  rw [Matrix.mul_inv_rev, transpose_nonsing_inv]

end
end

/-! ## Connection response -/

lemma extend_mulVec (w : Pol) (x : V 3) :
    extend w *ᵥ tx 0 x = tx 0 (Matrix.of w *ᵥ x) := by
  funext i
  cases i using Fin.cases <;>
    simp [mulVec, dotProduct, Fin.sum_univ_succ, extend_zero, extend_spatial]

def Shape.col (s : Shape) (c : Mat 3 3) (i : Fin 3) :=
  (2:ℝ)⁻¹ • (s.w *ᵥ c.col i)

lemma col_polForm [LiftAPI] {η : V 3}
    (hg : Sliced G) (he : η ≠ 0) (v : Pol) (l : V 4) (i : Fin 3) :
    let h := sliceMetric G
    polForm (sliceCoframe G) (normal h η) v i.succ =
      tx 0 ((shape h η v l).col (cholesky h) i) := by
  intro h
  have hv := LiftAPI.isTT_tt (normal_unit hg.sliceMetric_posDef he) v
  change (legsMat (polForm _ _ _)).col i.succ = _
  rw [legs_polForm, extend_transpose hv]
  change (2:ℝ)⁻¹ • (extend (tt (normal h η) v) *ᵥ (sliceCoframe G).col i.succ) = _
  rw [sliceCoframe_spatial, extend_mulVec, ← tx_smul, mul_zero]
  rfl

lemma skew_spin (x : V 3) (t : ℝ) (n : V 3) :
    skew (tx 0 x) (rayInt t n) =
      spinSlots (t • x) (t • (vecMulVec x n - vecMulVec n x)) := by
  rw [rayInt, join_eq_tx, ← tx_smul, mul_neg_one]
  rw [skew, show tail (tx 0 x) = x from sp_tx ..,
    show tail (tx (-t) (t • n)) = t • n from sp_tx ..]
  simp only [tx_zero, zero_smul, neg_smul, sub_neg_eq_add, zero_add]
  refine Prod.ext rfl ?_
  simp only [cross, spinSlots, Pi.smul_apply, Matrix.smul_apply, Matrix.sub_apply,
    vecMulVec_apply, smul_eq_mul]
  congr 1 <;> ring

lemma spinSlots_sub (p q : V 3) (a b : Mat 3 3) :
    spinSlots (p - q) (a - b) = spinSlots p a - spinSlots q b := by
  refine Prod.ext rfl ?_
  funext i; fin_cases i <;> rfl

namespace Shape
variable (s : Shape)

lemma boost_spin {c r : Mat 3 3} (hcr : c * r = 1) (hs : s.TT) (i : Fin 3) :
    rᵀ *ᵥ pull s.b c i - s.cov c i • s.boost = s.t • s.col c i := by
  funext j
  simp only [col, boost, pull, b, Pi.sub_apply, Pi.smul_apply, mulVec, dotProduct,
    mul_apply, transpose_apply, of_apply, cov, col_apply]
  tensor_ring [mul_kr hcr, hs.symm]

lemma leg_spin {c r h : Mat 3 3} (hcr : c * r = 1) (hi : h⁻¹ = r * rᵀ) (hs : s.TT)
    (i : Fin 3) :
    c * christSlot h (long3 (s.cov c) (pull s.a c)) i * r - s.cov c i • s.leg =
      s.t • (vecMulVec (s.col c i) s.n - vecMulVec s.n (s.col c i)) := by
  ext
  simp only [Matrix.sub_apply, Matrix.smul_apply, mul_apply, gamma_eq s hcr hi hs]
  simp only [leg, of_apply, gamma, vecMulVec_apply, col, cov, mulVec, dotProduct,
    transpose_apply, col_apply, Pi.smul_apply]
  tensor_ring [mul_kr hcr, hs.symm]

def turn (h : Mat 3 3) :=
  let c := cholesky h
  spinSlots s.boost (s.leg - fderiv ℝ cholesky h (pull s.a c) * c⁻¹)

lemma adm_spin {h : Mat 3 3} (hp : h.PosDef) (hs : s.TT) (i : Fin 3) :
    let c := cholesky h
    admGamma h (pull s.b c) (long3 (s.cov c) (pull s.a c)) i -
        s.cov c i • s.turn h =
      skew (tx 0 (s.col c i)) (rayInt s.t s.n) := by
  intro c
  have hcr : c * c⁻¹ = 1 := mul_nonsing_inv c (isUnit_det_cholesky hp)
  simp only [admGamma, turn, ← spinSlots_smul, ← spinSlots_sub]
  rw [boost_spin _ hcr hs, skew_spin]
  congr 1
  rw [← leg_spin _ hcr (chol_inv hp) hs,
    show long3 (s.cov c) (pull s.a c) i = s.cov c i • pull s.a c from rfl,
    map_smul, Matrix.sub_mul, Matrix.smul_mul, smul_sub]
  dsimp [c]
  abel

end Shape

lemma boostGamma_long (h k : Mat 3 3) (dh : Sp3 (Mat 3 3)) (η : V 3) (b : LorAlg)
    (i : Fin 3) :
    boostGamma h 1 k dh (long3 η b.mat) i = admGamma h k dh i - η i • b := by
  rw [boostGamma, inv_one, mul_one, one_mul, show long3 η b.mat i = η i • b.mat from rfl,
    ← LorAlg.mat_smul, ← LorAlg.mat_sub, LorAlg.ofMat_mat]

lemma rot_turn [LiftAPI] {h : Mat 3 3} {η : V 3}
    (hp : h.PosDef) (he : η ≠ 0) (v : Pol) (l : V 4) :
    rot h η v l = (shape h η v l).turn h := by
  rw [rot, rotH_apply, rotK_apply, ac_shape hp he, bc_shape hp he, ← spinSlots_add,
    zero_add, add_zero]
  have cr : cholesky h * (cholesky h)⁻¹ = 1 :=
    mul_nonsing_inv _ (isUnit_det_cholesky hp)
  rw [← pull_mul, ← pull_mul, cr, pull_one, pull_one]
  simp only [Shape.turn]
  rw [← Shape.coamp_eq _ (shape_tt hp he v l), ← Shape.boost_eq _ (shape_tt hp he v l)]
  rfl

public lemma spin_response [LiftAPI] {η : V 3}
    (hg : Sliced G) (he : η ≠ 0) (v : Pol) (l : V 4) :
    let h := sliceMetric G
    boostGamma h 1 (bc h η v l) (long3 η (ac h η v l)) (long3 η (rot h η v l).mat) =
      tail (waveA (sliceCoframe G) (size h η) (normal h η) v) := by
  intro h
  have hp : h.PosDef := hg.sliceMetric_posDef
  funext i
  rw [boostGamma_long, rot_turn hp he, ac_shape hp he, bc_shape hp he, tail, waveA,
    col_polForm hg he v l]
  have e := Shape.adm_spin _ hp (shape_tt hp he v l) i
  simp only [shape_cov hp] at e
  exact e

/-! ## Leg response -/

lemma f_cholesky {h a : Mat 3 3} (hp : h.PosDef) (ha : a.IsSymm) :
    (fderiv ℝ cholesky h a)ᵀ * cholesky h + (cholesky h)ᵀ * fderiv ℝ cholesky h a = a := by
  let s : Mat 3 3 →L[ℝ] Mat 3 3 := (2:ℝ)⁻¹ • (ContinuousLinearMap.id ℝ _ + transposeL)
  have fix {x} (hx : Matrix.IsSymm x) : s x = x := by
    change (2:ℝ)⁻¹ • (x + xᵀ) = _
    rw [hx.eq, ← two_smul ℝ, inv_smul_smul₀ (by norm_num)]
  have sym x : (s x).IsSymm := by
    change ((2:ℝ)⁻¹ • (x + xᵀ))ᵀ = (2:ℝ)⁻¹ • (x + xᵀ)
    rw [transpose_smul, transpose_add, transpose_transpose, add_comm]
  have ps : (s h).PosDef := by rwa [fix hp.isSymm]
  have dc := ((contDiffAt_cholesky (k := 1) ps).differentiableAt (by decide)).hasFDerivAt
  have dc' := dc.comp h s.hasFDerivAt
  have dt := transposeL.hasFDerivAt.comp h dc'
  have e : (fun x => (transposeL (cholesky (s x))) * (cholesky (s x))) =ᶠ[𝓝 h] s := by
    filter_upwards [s.continuous.continuousAt.tendsto.eventually_posDef ps
      (Eventually.of_forall sym)] with x hx
    exact cholesky_spec hx
  have k := isBoundedBilinearMap_matrix_mul.fderiv_comp_apply
    dt.differentiableAt dc'.differentiableAt a

  rw [dt.fderiv, dc'.fderiv] at k
  simp only [Function.comp_apply] at k
  rw [e.fderiv_eq, s.fderiv] at k
  simpa only [ContinuousLinearMap.comp_apply, fix hp.isSymm, fix ha, transposeL_apply]
    using k.symm

def acol (i : Fin 3) : Mat 3 3 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun c => tx 0 (c.col i)
    map_add' := fun _ _ => by rw [← tx_add, zero_add]; rfl
    map_smul' := fun _ _ => by rw [RingHom.id_apply, ← tx_smul, mul_zero]; rfl
  }

lemma f_leg {h : Mat 3 3} (hp : h.PosDef) (a : Mat 3 3) (B : Mat 4 4) (i : Fin 3) :
    fderiv ℝ (fun z => boostLeg z.1 z.2) (h,1) (a,B) i =
      B *ᵥ admLeg h i + tx 0 ((fderiv ℝ cholesky h a).col i) := by
  let leg (i : Fin 3) : Mat 3 3 × Mat 4 4 → V 4 :=
    acol i ∘ cholesky ∘ Prod.fst
  let F (i : Fin 3) (z : Mat 3 3 × Mat 4 4) := z.2 *ᵥ leg i z
  have dc := ((contDiffAt_cholesky (k := 1) hp).differentiableAt (by decide)).hasFDerivAt
  have dl (j) := (acol j).hasFDerivAt.comp (h,(1 : Mat 4 4))
    (dc.comp _ (hasFDerivAt_fst (𝕜 := ℝ)))
  have d (j) : DifferentiableAt ℝ (F j) (h,1) :=
    differentiableAt_snd.matrix_mulVec (dl j).differentiableAt
  change fderiv ℝ (fun z j => F j z) (h,1) (a,B) i = _
  rw [fderiv_pi d]
  change fderiv ℝ (F i) (h,1) (a,B) = _

  have e := isBoundedBilinearMap_matrix_mulVec.fderiv_comp_apply
    differentiableAt_snd (dl i).differentiableAt (a,B)
  rw [hasFDerivAt_snd.fderiv, (dl i).fderiv, one_mulVec] at e
  exact e

lemma spin_act {R : Mat 3 3} (hr : Rᵀ = -R) (b x : V 3) :
    (spinSlots b R).mat *ᵥ tx 0 x = tx (b ⬝ᵥ x) (R *ᵥ x) := by
  rw [LorAlg.mat_mulVec, LorAlg.act, show tail (tx 0 x) = x from sp_tx .., dot_eq,
    tx_zero, zero_smul, zero_add, join_eq_tx]
  congr 1
  have sk (i j : Fin 3) : R i j = -R j i := congrFun (congrFun hr j) i
  have dg (i : Fin 3) : R i i = 0 := eq_zero_of_neg_eq (sk i i).symm
  change cross (row3 (R 2 1) (R 0 2) (R 1 0)) x = _
  funext i
  simp only [cross, mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp [row3, dg, sk 0 1, sk 2 0, sk 1 2] <;> ring

lemma dc_sym {h a : Mat 3 3} (hp : h.PosDef) (ha : a.IsSymm) :
    let c := cholesky h
    let k := fderiv ℝ cholesky h (pull a c) * c⁻¹
    kᵀ + k = a := by
  intro c k
  have ec : c * c⁻¹ = 1 := mul_nonsing_inv _ (isUnit_det_cholesky hp)
  let dc := fderiv ℝ cholesky h (pull a c)
  have e : dcᵀ * c + cᵀ * dc = pull a c :=
    f_cholesky hp (ha.pull _)
  have p := congrArg (fun x => pull x c⁻¹) e
  beta_reduce at p
  rw [← pull_mul, ec, pull_one, add_pull, pull, Matrix.mul_assoc,
    Matrix.mul_assoc dcᵀ, ec, mul_one, ← transpose_mul, pull,
    ← Matrix.mul_assoc _ cᵀ, ← transpose_mul, ec, transpose_one, one_mul] at p
  exact p

lemma Shape.leg_mode (s : Shape) (hs : s.TT) {h : Mat 3 3}
    (hp : h.PosDef) (i : Fin 3) :
    let c := cholesky h
    fderiv ℝ (fun z => boostLeg z.1 z.2) (h,1) (pull s.a c, (s.turn h).mat) i =
      tx 0 (s.col c i) + s.cov c i • tx s.u s.q := by
  intro c
  let dc := fderiv ℝ cholesky h (pull s.a c)
  let k := dc * c⁻¹
  have ha : s.a.IsSymm := by
    rw [← s.leg_sym hs]
    simp [Matrix.IsSymm, add_comm]
  have kd : kᵀ + k = s.leg + s.legᵀ := (dc_sym hp ha).trans (s.leg_sym hs).symm
  have hr : (s.leg - k)ᵀ = -(s.leg - k) := by
    rw [transpose_sub, neg_sub, sub_eq_sub_iff_add_eq_add, add_comm, ← kd, add_comm]
  have kc : k * c = dc := by
    rw [show k = dc * c⁻¹ from rfl, Matrix.mul_assoc,
      nonsing_inv_mul _ (isUnit_det_cholesky hp), mul_one]
  have kc' : k *ᵥ c.col i = dc.col i := congrArg (fun d => d.col i) kc

  rw [f_leg hp]
  change (spinSlots s.boost (s.leg - k)).mat *ᵥ tx 0 (c.col i) + tx 0 (dc.col i) = _
  rw [spin_act hr, ← tx_add, sub_mulVec, kc', sub_add_cancel, ← tx_smul, ← tx_add]
  congr 1
  · simp only [boost, cov, dotProduct, col_apply, mulVec, Pi.smul_apply, transpose_apply]
    tensor_ring
  · funext j
    simp only [leg, Shape.col, cov, dotProduct, col_apply, mulVec, Pi.smul_apply,
      transpose_apply, Pi.add_apply, of_apply]
    tensor_ring

public lemma leg_response [LiftAPI] {η : V 3}
    (hg : Sliced G) (he : η ≠ 0) (v : Pol) (l : V 4) :
    let h := sliceMetric G
    fderiv ℝ (fun z => boostLeg z.1 z.2) (h,1)
        (ac h η v l, (rot h η v l).mat) =
      tail (waveE (sliceCoframe G) 1 (size h η) (normal h η) v l) := by
  intro h
  have hp : h.PosDef := hg.sliceMetric_posDef
  funext i
  rw [rot_turn hp he, ac_shape hp he]
  have e := Shape.leg_mode _ (shape_tt hp he v l) hp i
  have l_eq : tx (shape h η v l).u (shape h η v l).q = l := by simp [shape]
  simp only [shape_cov hp, l_eq] at e
  rw [e, tail, waveE, one_smul, Pi.add_apply, col_polForm hg he v l,
    ← wav_eq_freq hg, long4, Bichar.wav, tx_succ]

/-! ## Rotation chart -/

def half : LorAlg →L[ℝ] Mat 4 4 := (2:ℝ)⁻¹ • LorAlg.matCL

def left (r : LorAlg) := (1 - half r)⁻¹

lemma cd_left {k : ℕ∞ω} : ContDiffAt ℝ k left 0 :=
  (contDiffAt_const.sub half.contDiff.contDiffAt).matrix_inv (by simp)

public lemma cd_put {k : ℕ∞ω} : ContDiffAt ℝ k put 0 :=
  cd_left.matrix_mul (contDiffAt_const.add half.contDiff.contDiffAt)

lemma chart_nhds : ∀ᶠ r in 𝓝 0, IsUnit (1 - half r).det :=
  have c : ContDiffAt ℝ 1 (fun r => 1 - half r) 0 := contDiffAt_const.sub half.contDiff.contDiffAt
  (c.matrix_det.continuousAt.eventually_ne (by simp)).mono fun _ h => h.isUnit

public lemma d_put : fderiv ℝ put 0 = LorAlg.matCL := by
  have e : put =ᶠ[𝓝 0] fun r => 1 + left r * LorAlg.matCL r := by
    filter_upwards [chart_nhds] with r hr
    have h : 1 + half r = 1 - half r + LorAlg.matCL r := by
      rw [sub_add, sub_eq_add_neg, neg_sub]
      congr 1
      rw [eq_sub_iff_add_eq, half, _root_.smul_apply, ← two_smul ℝ,
        smul_inv_smul₀ (by norm_num)]
    change (1 - half r)⁻¹ * (1 + half r) = _
    rw [h, Matrix.mul_add, nonsing_inv_mul _ hr, left]

  rw [e.fderiv_eq, fderiv_const_add]
  apply ContinuousLinearMap.ext
  intro r
  rw [isBoundedBilinearMap_matrix_mul.fderiv_comp_apply
    ((cd_left (k := 1)).differentiableAt (by decide)) LorAlg.matCL.differentiableAt,
    LorAlg.matCL.fderiv]
  simp [left]

lemma put_iso (r : LorAlg) (hr : IsUnit (1 - half r).det) :
    pull (eta 4) (put r) = eta 4 := by
  let b := half r
  have sk : bᵀ * eta 4 = -(eta 4 * b) := by
    change ((2:ℝ)⁻¹ • r.mat)ᵀ * eta 4 = -(eta 4 * ((2:ℝ)⁻¹ • r.mat))
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, lorSkew_iff.mp r.lorSkew_mat, smul_neg]
  have eq : put r * (1 - b) = 1 + b := by
    have hp : (1+b) * (1-b) = (1-b) * (1+b) := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, one_mul,
        mul_one]
      abel
    change (1 - b)⁻¹ * (1 + b) * (1 - b) = 1 + b
    rw [Matrix.mul_assoc, hp, ← Matrix.mul_assoc, nonsing_inv_mul _ hr, one_mul]
  have k : pull (pull (eta 4) (put r)) (1 - b) = pull (eta 4) (1 - b) := by
    rw [← pull_mul, eq]
    simp only [pull, transpose_add, transpose_sub, transpose_one, Matrix.add_mul,
      Matrix.sub_mul, one_mul, sk]
    simp only [Matrix.mul_add, Matrix.mul_sub, mul_one, Matrix.neg_mul]
    abel

  have p := congrArg (fun x => pull x (1-b)⁻¹) k
  beta_reduce at p
  rw [← pull_mul _ (1-b), ← pull_mul _ (1-b), mul_nonsing_inv _ hr, pull_one, pull_one] at p
  exact p

public lemma put_boost : ∀ᶠ r in 𝓝 0, LorentzBoost (put r) := by
  have c := cd_put (k := 1)
  filter_upwards [chart_nhds,
    c.matrix_det.continuousAt.eventually (lt_mem_nhds (by simp [put_zero] : 0 < (put 0).det)),
    (c.matrix_elem 0 0).continuousAt.eventually
      (lt_mem_nhds (by simp [put_zero] : 0 < put 0 0 0))] with r h d e
  refine ⟨put_iso r h, ?_, e⟩
  have k := congrArg det (put_iso r h)
  rw [pull, det_mul, det_mul, det_transpose, mul_right_comm] at k
  have p : (put r).det ^ 2 = (1:ℝ) ^ 2 :=
    mul_right_cancel₀ (sliced_eta 4).det_ne (by simpa [sq] using k)
  exact (sq_eq_sq₀ d.le zero_le_one).mp p

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Plane.Calc
