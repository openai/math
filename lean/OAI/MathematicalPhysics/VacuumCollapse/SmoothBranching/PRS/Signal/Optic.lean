module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Local
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt

/-!
# Contact optics

Linear algebra for PRS III.D. Two ray coordinate systems meet at a point;
we compute the metric in the transverse plane, define the impact projection
and detuning parameter, and compute signs in the leading amplitude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothAt

open Bichar EAlg Stab.Port Ultra _root_.Filter _root_.Set MeasureTheory
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

lemma Strong.analytic {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {f : E → F} {x : E} (hf : ContDiffAt ℝ ω f x) :
    Strong k f f x :=
  fixed ((hf.eventually (by decide)).mono fun _ h ↦ h.of_le le_top)

lemma cd_abs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞ω} {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ k f x) (hne : f x ≠ 0) :
    ContDiffAt ℝ k (fun y ↦ |f y|) x := by
  rcases lt_or_gt_of_ne hne with hn | hp
  · exact hf.neg.congr_of_eventuallyEq ((hf.continuousAt.eventually
      (gt_mem_nhds hn)).mono fun _ h ↦ abs_of_neg h)
  exact hf.congr_of_eventuallyEq ((hf.continuousAt.eventually
    (lt_mem_nhds hp)).mono fun _ h ↦ abs_of_pos h)

/-- Normalized principal symbol. -/
def symbol (G : Mat 4 4) : Mat 4 4 :=
  Reduced.psym (Reduced.encode G)

section

variable {G : Mat 4 4} (h : Sliced G)

lemma symbol_form (h : Sliced G) :
    ∃ c : ℝ, 0 < c ∧ symbol G = c • G⁻¹ := by
  refine ⟨(-G⁻¹ 0 0)⁻¹, inv_pos.mpr (neg_pos.mpr h.inv_neg), ?_⟩
  rw [symbol, Reduced.psym_decode, Reduced.decode_encode_sliced h]

lemma cd_symbol (h : Sliced G) : ContDiffAt ℝ ω symbol G :=
  Reduced.psym_cd (Reduced.encode_cd contDiffAt_id (Reduced.sliced_entry h).ne')
    (Reduced.good_encode h)

/-! ## Sign of the contact coefficient -/

namespace Coeff

def velocity (G : Mat 4 4) (p : V 3) : V 4 :=
  -(G⁻¹ *ᵥ wav G p)

def read (G : Mat 4 4) (p : V 3) : Ten ℝ :=
  receive (fun _ ↦ G) (0, p)

def weight (G : Mat 4 4) (p : V 3) (offset : ℝ) : ℝ :=
  Real.exp (2 * offset) / (Real.sqrt |G.det| * |velocity G p 0|)

def sendOut (G : Mat 4 4) (p : V 3) (offset : ℝ) : Ten ℝ :=
  weight G p offset • Reduced.emit (Reduced.encode G) (wav G p)

lemma receive_eq (g : Met) (z : Sky) : receive g z = read (g z.1) z.2 := rfl

lemma send_eq (g : Met) (t : ℝ) (z : Sky) :
    send g t z = sendOut (g z.1) z.2 (t - z.t) := rfl

lemma read_eq (G : Mat 4 4) (p : V 3) :
    read G p =
    -(Real.exp (2 * Reduced.size (Reduced.encode G)) •
      ((Reduced.lift (Reduced.encode G))ᵀ *ᵥ
        ((2 * velocity G p 0)⁻¹ • dualTen (Matrix.vecMulVec (velocity G p) (velocity G p))))) :=
  rfl

variable {p : V 3} (hp : p ≠ 0)
include h hp

lemma velocity_pos : 0 < velocity G p 0 := neg_pos.mpr (wav_spec h hp).neg

lemma weight_pos (offset : ℝ) : 0 < weight G p offset :=
  div_pos (Real.exp_pos _) (mul_pos (Real.sqrt_pos.mpr (abs_pos.mpr h.det_ne))
    (abs_pos.mpr (velocity_pos h hp).ne'))

lemma cd_velocity :
    ContDiffAt ℝ ω (fun z : Mat 4 4 × V 3 ↦ velocity z.1 z.2) (G, p) := by
  unfold velocity
  smooth_at
  · exact h.det_ne
  · exact cd_wav h hp

lemma cd_read :
    ContDiffAt ℝ ω (fun z : Mat 4 4 × V 3 ↦ read z.1 z.2) (G, p) := by
  have hv := cd_velocity h hp
  have he : ContDiffAt ℝ ω (fun z : Mat 4 4 × V 3 ↦ Reduced.encode z.1) (G, p) :=
    Reduced.encode_cd contDiffAt_fst (Reduced.sliced_entry h).ne'
  simp_rw [read_eq]
  smooth_at [Reduced.lift_cd, Reduced.size_cd]
  · exact (mul_pos zero_lt_two (velocity_pos h hp)).ne'
  · unfold Matrix.vecMulVec
    smooth_at

lemma cd_send (offset : ℝ) :
    ContDiffAt ℝ ω (fun z : (Mat 4 4 × V 3) × ℝ ↦ sendOut z.1.1 z.1.2 z.2) ((G, p), offset) := by
  have hv := (cd_velocity h hp).fun_comp ((G, p), offset) contDiffAt_fst
  have hw := (cd_wav (n := ω) h hp).fun_comp ((G, p), offset) contDiffAt_fst
  have hd := abs_pos.mpr h.det_ne
  unfold sendOut weight
  smooth_at [cd_abs, Reduced.encode_cd, Reduced.emit_cd]
  · exact h.det_ne
  · exact hd.ne'
  · exact (velocity_pos h hp).ne'
  · exact (mul_pos (Real.sqrt_pos.mpr hd) (abs_pos.mpr (velocity_pos h hp).ne')).ne'
  · exact (Reduced.sliced_entry h).ne'
  · exact Reduced.good_encode h

variable {q : V 3} (hq : q ≠ 0) (hne : tang G p ≠ tang G q)
include hq hne

lemma transverse : 0 < wav G p ⬝ᵥ tang G q := by
  rw [wav_dot h hp]
  apply mul_pos_of_neg_of_neg (aff_neg h hp)
  have hi := h.bil_pos (by simp) (sub_ne_zero.mpr hne)
  rw [bil_sub_self h.isSymm, tang_null h hp, tang_null h hq, add_zero,
    sub_pos] at hi
  exact neg_of_mul_neg_right hi zero_le_two

lemma velocity_cov : 0 < wav G p ⬝ᵥ velocity G q := by
  rw [velocity, raise_wav h hq, ← neg_smul, dotProduct_smul]
  exact mul_pos (neg_pos.mpr (aff_neg h hq)) (transverse h hp hq hne)

omit h hp hq hne in
private lemma two_tensor (u v : V 4) :
    ten (Matrix.vecMulVec u u) ⬝ᵥ dualTen (Matrix.vecMulVec v v) = (u ⬝ᵥ v)^2 := by
  have ht (i j) : ten (Matrix.vecMulVec u u) (ix i j) = u i * u j := by
    change mat (ten _) i j = _
    rw [mat_ten_of_isSymm]
    · rfl
    · ext i j; exact mul_comm _ _
  rw [dotProduct_comm, dualTen_dot, sq, dotProduct, Finset.sum_mul]
  simp_rw [Finset.mul_sum, ht, Matrix.vecMulVec_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ac_rfl

/-- Favorable sign in the contact kernel (the wave source is an acceleration). -/
lemma sign (offset : ℝ) : sendOut G p offset ⬝ᵥ read G q < 0 := by
  rw [read_eq, dotProduct_neg, neg_lt_zero, dotProduct_smul]
  refine mul_pos (Real.exp_pos _) ?_
  rw [dot_transpose_mulVec, dotProduct_smul]
  refine mul_pos (inv_pos.mpr (mul_pos zero_lt_two (velocity_pos h hq))) ?_
  rw [sendOut, Matrix.mulVec_smul, smul_dotProduct]
  refine mul_pos (weight_pos h hp offset) ?_
  have hg := Reduced.good_encode h
  apply pos_of_mul_pos_right _ hg.den_pos.le
  rw [← smul_eq_mul, ← smul_dotProduct, Reduced.emit_lift hg, smul_dotProduct, two_tensor]
  exact mul_pos zero_lt_two (pow_pos (velocity_cov h hp hq hne) 2)

end Coeff

end

section

variable {m n : ℕ}

lemma det_jacmat (f : V n → V n) (x : V n) :
    (jacmat f x).det = (fderiv ℝ f x).det :=
  LinearMap.det_toMatrix' (fderiv ℝ f x).toLinearMap

lemma det_CL (A : Mat n n) :
    (matCL n n A).det = A.det := by
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using
    (show ((matCL n n).symm (matCL n n A)).det = (matCL n n A).det from
      LinearMap.det_toMatrix' (matCL n n A).toLinearMap).symm

lemma invertible_iff_det {L : V n →L[ℝ] V n} :
    L.IsInvertible ↔ L.det ≠ 0 := by
  obtain ⟨A, rfl⟩ := (matCL n n).surjective L
  rw [det_CL]
  refine ⟨fun h ↦ mulVec_injective_iff_det_ne.mp h.injective, fun h ↦ ?_⟩
  let E := LinearEquiv.ofBijective (matCL n n A).toLinearMap
    ⟨mulVec_injective_iff_det_ne.mpr h, mulVec_surjective_iff_det_ne.mpr h⟩
  exact ⟨E.toContinuousLinearEquiv, rfl⟩

lemma cd_det : ContDiff ℝ ω (ContinuousLinearMap.det : (V n →L[ℝ] V n) → ℝ) := by
  rw [show ContinuousLinearMap.det = fun L : V n →L[ℝ] V n ↦ ((matCL n n).symm L).det by
    ext L; obtain ⟨A, rfl⟩ := (matCL n n).surjective L; rw [det_CL,
      ContinuousLinearEquiv.symm_apply_apply]]
  exact (matCL n n).symm.contDiff.matrix_det

def trans (L : V m →L[ℝ] V n) : Mat m n :=
  ((matCL n m).symm L)ᵀ

lemma dot_trans (L : V m →L[ℝ] V n) (u : V n) (v : V m) :
    ((trans L) *ᵥ u) ⬝ᵥ v = u ⬝ᵥ L v := by
  rw [trans, transpose_mulVec_dot]
  exact congrArg (u ⬝ᵥ ·) (DFunLike.congr_fun ((matCL n m).apply_symm_apply L) v)

lemma tr_ext {u v : V m} (h : ∀ y, u ⬝ᵥ y = v ⬝ᵥ y) : u = v := by
  ext i; simpa using h (Pi.single i 1)

lemma dot_tx' (u : V (n+1)) (s : ℝ) (v : V n) :
    u ⬝ᵥ tx s v = u 0 * s + sp u ⬝ᵥ v := by
  rw [dotProduct, Fin.sum_univ_succ, tx_zero]
  simp_rw [tx_succ]; rfl

end

/-! ## Ray frame -/

/-- Geometry of `J`, the Jacobian of the map from (time, labels) to spacetime along rays.
`p` is spatial momentum at the point under consideration; the label time variation of
position pairs to 1 with full momentum, and the angle variations pair to 0. -/
structure Lit (G : Mat 4 4) (p : V 3) (J : V 4 →L[ℝ] V 4) : Prop where
  sliced : Sliced G
  ne : p ≠ 0
  inv : J.IsInvertible
  step : J (tx 1 0) = tang G p
  dual (y : V 4) : wav G p ⬝ᵥ J y = sp y 0

open scoped ContinuousLinearMap

def labels (J : V 4 →L[ℝ] V 4) : V 4 →L[ℝ] V 3 :=
  spCLM 3 ∘L J.inverse

def angles (J : V 4 →L[ℝ] V 4) : V 4 →L[ℝ] V 2 :=
  spCLM 2 ∘L labels J

/-- Matrix normalizing sky angles. -/
def gram (A : Mat 4 4) (J : V 4 →L[ℝ] V 4) : Mat 2 2 :=
  pull A (trans (angles J))

def stretch (A : Mat 4 4) (J : V 4 →L[ℝ] V 4) : V 2 →L[ℝ] V 2 :=
  matCL 2 2 ((cholesky (gram A J))⁻¹)ᵀ

variable {G : Mat 4 4} {p q : V 3} {J I : V 4 →L[ℝ] V 4}

namespace Lit

variable (h : Lit G p J)
include h

lemma proj (y) : labels J (J y) = sp y :=
  congrArg (spCLM 3) (h.inv.inverse_apply_eq.mpr rfl)

lemma tangent : labels J (tang G p) = 0 := by
  rw [← h.step, h.proj, sp_tx]

lemma optical (x) : labels J x 0 = wav G p ⬝ᵥ x := by
  obtain ⟨y, rfl⟩ := h.inv.surjective x
  rw [h.proj, h.dual]

lemma orth (u : V 2) :
    bil G⁻¹ ((trans (angles J)) *ᵥ u) (wav G p) = 0 := by
  rw [bil, raise_wav h.sliced h.ne, dotProduct_smul, dot_trans]
  change aff G p • (u ⬝ᵥ sp (labels J _)) = _
  rw [h.tangent, sp_zero, dotProduct_zero, smul_zero]

lemma quad (n : V 4) (c : ℝ) (u : V 2)
    (hn : ∀ x, n ⬝ᵥ x = u ⬝ᵥ sp (labels J x) + c * labels J x 0) :
    bil G⁻¹ n n = bil (gram G⁻¹ J) u u := by
  have e : n = trans (angles J) *ᵥ u + c • wav G p := tr_ext fun x ↦ by
    rw [add_dotProduct, dot_trans, smul_dotProduct, ← h.optical, hn]; rfl
  rw [e, bil_add_self h.sliced.isSymm.inv, bil_smul_smul, (wav_spec h.sliced h.ne).null,
    bil_smul_right, h.orth, gram, bil_pull]
  simp

lemma gram_pos : (gram G⁻¹ J).PosDef := by
  have lor := h.sliced.toLorentz.inv
  refine posDef_iff_bil.mpr ⟨lor.isSymm.pull _, fun u hu ↦ ?_⟩
  rw [gram, bil_pull]
  by_contra! hz
  have hw : wav G p ≠ 0 := fun e ↦ h.ne (by rw [← sp_wav G p, e, sp_zero])
  obtain ⟨c, hc⟩ := lor.collinear (wav_spec h.sliced h.ne).null.le hw hz
    ((lor.bil_comm ..).trans (h.orth u))
  refine hu (tr_ext fun v ↦ ?_)
  have e := dot_trans (angles J) u (J (tx 0 (tx 0 v)))
  rw [hc, smul_dotProduct, h.dual, sp_tx, tx_zero, smul_zero] at e
  change 0 = u ⬝ᵥ sp (labels J _) at e
  rw [h.proj, sp_tx, sp_tx] at e
  rw [zero_dotProduct, ← e]

lemma plain (ξ : V 3) (hξ : sp ξ ≠ 0) (n : V 4)
    (hn : ∀ x, n ⬝ᵥ x = ξ ⬝ᵥ labels J x) :
    0 < bil G⁻¹ n n := by
  rw [h.quad n (ξ 0) (sp ξ)]
  · exact h.gram_pos.bil_pos hξ
  intro x
  rw [hn, add_comm, ← dot_tx', tx_sp]

omit h in
lemma gram_smul (A : Mat 4 4) (J : V 4 →L[ℝ] V 4) (c : ℝ) :
    gram (c • A) J = c • gram A J :=
  smul_pull ..

lemma gram_symbol : (gram (symbol G) J).PosDef := by
  obtain ⟨c, hc, e⟩ := symbol_form h.sliced
  rw [e, gram_smul]
  exact h.gram_pos.smul hc

lemma stretch_inv : (stretch (symbol G) J).IsInvertible := by
  rw [stretch, invertible_iff_det, det_CL, Matrix.det_transpose]
  exact mat_inv_det_ne (det_cholesky_pos h.gram_symbol).ne'

lemma pull_stretch :
    pull (gram (symbol G) J) (trans (stretch (symbol G) J)) = 1 := by
  let C := cholesky (gram (symbol G) J)
  have hC : C.det ≠ 0 := (det_cholesky_pos h.gram_symbol).ne'
  have he : gram (symbol G) J = pull 1 C := by
    rw [pull, Matrix.mul_one]
    exact (cholesky_spec h.gram_symbol).symm
  rw [stretch, trans, ContinuousLinearEquiv.symm_apply_apply, Matrix.transpose_transpose]
  exact (congrArg (pull · C⁻¹) he).trans (pull_pull_inv _ hC)

end Lit

/-- Shear which will straighten the source in angle coordinates. -/
def tilt (J : V 4 →L[ℝ] V 4) (v : V 4) : V 2 :=
  (labels J v 0)⁻¹ • sp (labels J v)

/-- Normal projection for a reader with symbol `A` and a crossing source ray
with tangent `v`. -/
def lens (A : Mat 4 4) (J : V 4 →L[ℝ] V 4) (v : V 4) : V 4 →L[ℝ] V 2 :=
  stretch A J ∘L (angles J -
    (ContinuousLinearMap.proj 0 ∘L labels J).smulRight (tilt J v))

section
variable {A : Mat 4 4} {v : V 4}

lemma lens_apply (x : V 4) : lens A J v x =
    stretch A J (sp (labels J x) - labels J x 0 • tilt J v) :=
  rfl

namespace Lit

variable (h : Lit G p J)
include h

lemma normed (ξ : V 3) (n : V 4)
    (hn : ∀ x, n ⬝ᵥ x = ξ ⬝ᵥ tx (labels J x 0) (lens (symbol G) J v x)) :
    bil (symbol G) n n = sp ξ ⬝ᵥ sp ξ := by
  let u := trans (stretch (symbol G) J) *ᵥ sp ξ
  have he (x) : n ⬝ᵥ x = u ⬝ᵥ sp (labels J x) + (ξ 0 - u ⬝ᵥ tilt J v) * labels J x 0 := by
    rw [hn, dot_tx', lens_apply, ← dot_trans, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    dsimp only [u]
    ring
  have eh : bil (symbol G) n n = bil (gram (symbol G) J) u u := by
    obtain ⟨_, _, e⟩ := symbol_form h.sliced
    rw [e, smul_bil, gram_smul, smul_bil, h.quad _ _ _ he]
  rw [eh]
  dsimp only [u]
  rw [← bil_pull, h.pull_stretch, bil_one]

lemma normed_pos (ξ : V 3) (hξ : sp ξ ≠ 0) (n : V 4)
    (hn : ∀ x, n ⬝ᵥ x = ξ ⬝ᵥ tx (labels J x 0) (lens (symbol G) J v x)) :
    0 < bil G⁻¹ n n := by
  have hpos : 0 < bil (symbol G) n n := by
    rw [h.normed _ _ hn, ← rad_sq]
    exact pow_pos (rad_pos_iff.mpr hξ) _
  obtain ⟨_, hc, e⟩ := symbol_form h.sliced
  rw [e, smul_bil] at hpos
  exact pos_of_mul_pos_right hpos hc.le

lemma lens_ray : lens A J v (tang G p) = 0 := by
  rw [lens_apply, h.tangent, sp_zero, Pi.zero_apply, zero_smul, sub_zero, map_zero]

lemma lens_angle (u : V 2) :
    lens A J v (J (tx 0 (tx 0 u))) = stretch A J u := by
  rw [lens_apply, h.proj, sp_tx, sp_tx, tx_zero, zero_smul, sub_zero]

lemma lens_surj : Function.Surjective (lens (symbol G) J v) :=
  fun y ↦ let ⟨z, hz⟩ := h.stretch_inv.surjective y; ⟨_, (h.lens_angle z).trans hz⟩

lemma lens_angle_ne {u : V 2} (hu : u ≠ 0) :
    lens (symbol G) J v (J (tx 0 (tx 0 u))) ≠ 0 := by
  rw [h.lens_angle]
  exact fun hz ↦ hu (h.stretch_inv.injective (hz.trans (map_zero _).symm))

lemma lens_ker {x : V 4} (hx : lens (symbol G) J v x = 0) (hv : labels J v 0 ≠ 0) :
    ∃ c d : ℝ, x = c • tang G p + d • v := by
  rw [lens_apply, tilt, smul_smul] at hx
  let d := labels J x 0 * (labels J v 0)⁻¹
  have hd : labels J x = d • labels J v := by
    calc
      _ = tx (d * labels J v 0) (d • sp (labels J v)) := by
        unfold d
        rw [mul_assoc, inv_mul_cancel₀ hv, mul_one,
          ← sub_eq_zero.mp (h.stretch_inv.injective (hx.trans (map_zero _).symm)), tx_sp]
      _ = _ := by rw [tx_smul, tx_sp]
  obtain ⟨y, hy⟩ := h.inv.surjective (x - d • v)
  have hz : sp y = 0 := by rw [← h.proj, hy, map_sub, map_smul, hd, sub_self]
  refine ⟨y 0, d, (sub_eq_iff_eq_add).mp ?_⟩
  rw [← hy, ← h.step, ← map_smul, ← tx_smul, mul_one, smul_zero]
  congr 1
  rw [← hz, tx_sp]

lemma transverse {q : V 3} (hq : q ≠ 0) (hne : tang G p ≠ tang G q) :
    0 < labels J (tang G q) 0 := by
  rw [h.optical]
  exact Coeff.transverse h.sliced h.ne hq hne

lemma lens_cross_ne (h' : Lit G q I) (hne : tang G p ≠ tang G q)
    {u : V 2} (hu : u ≠ 0) :
    lens (symbol G) J (tang G q) (I (tx 0 (tx 0 u))) ≠ 0 := by
  intro he
  obtain ⟨c, d, hd⟩ := h.lens_ker he (h.transverse h'.ne hne).ne'
  have hl := congrArg (labels I) hd
  rw [h'.proj, sp_tx, map_add, map_smul, map_smul, h'.tangent, smul_zero, add_zero] at hl
  have hc := congrFun hl 0
  rw [tx_zero, Pi.smul_apply, smul_eq_mul] at hc
  have hz := (mul_eq_zero.mp hc.symm).resolve_right (h'.transverse h.ne hne.symm).ne'
  rw [hz, zero_smul] at hl
  exact hu (by rw [← sp_tx 0 u, hl, sp_zero])

end Lit

lemma lens_v (hv : labels J v 0 ≠ 0) : lens A J v v = 0 := by
  rw [lens_apply, tilt, smul_smul, mul_inv_cancel₀ hv, one_smul, sub_self, map_zero]

lemma cd_labels (h : J.IsInvertible) : ContDiffAt ℝ ω labels J :=
  contDiffAt_const.clm_comp h.contDiffAt_map_inverse

@[elab_without_expected_type]
lemma pipe {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k : ℕ∞ω} {f : E → F} {g : F → H} {x : E}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g (f x)) :
    ContDiffAt ℝ k (fun y ↦ g (f y)) x :=
  hg.comp x hf

lemma cd_gram (h : J.IsInvertible) (A : Mat 4 4) :
    ContDiffAt ℝ ω (fun z ↦ gram z.1 z.2) (A, J) := by
  have hl := pipe (contDiffAt_snd (p := (A, J))) (cd_labels h)
  unfold gram trans angles pull
  smooth_at

lemma cd_stretch (h : Lit G p J) :
    ContDiffAt ℝ ω (fun z ↦ stretch z.1 z.2) (symbol G, J) := by
  have hc := pipe (cd_gram h.inv (symbol G)) (contDiffAt_cholesky h.gram_symbol)
  have hi := hc.matrix_inv (det_cholesky_pos h.gram_symbol).ne'
  exact pipe hi.matrix_transpose (matCL 2 2).contDiff.contDiffAt

lemma cd_lens (h : Lit G p J) (hv : labels J v 0 ≠ 0) :
    ContDiffAt ℝ ω (fun z ↦ lens z.1.1 z.1.2 z.2) ((symbol G, J), v) := by
  have hf := contDiffAt_fst (𝕜 := ℝ) (p := ((symbol G, J), v)) (n := ω)
  have hl := pipe hf.snd (cd_labels h.inv)
  have hvv := hl.clm_apply contDiffAt_snd
  unfold lens angles tilt
  apply (pipe hf (cd_stretch h)).clm_comp
  smooth_at [ContDiffAt.smulRight]
  exact hv

end

def complex : V 2 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := asComplex
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ by apply Complex.ext <;> simp [asComplex] }

lemma complex_norm (x : V 2) : ‖complex x‖ = rad x := by
  apply (sq_eq_sq₀ (norm_nonneg _) (rad_nonneg _)).mp
  rw [rad_sq, dotProduct, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
  rfl

lemma complex_ne {x : V 2} (h : x ≠ 0) : complex x ≠ 0 :=
  norm_pos_iff.mp (by rw [complex_norm]; exact rad_pos_iff.mpr h)

/-! ## The contact prescription -/

/-- Coefficient multiplying `log |p|`, given symbol, receiver Jacobian, source tangent,
source amplitude and reading amplitude. Includes the absolute determinant of the angle
normalization. -/
def logCoef (A : Mat 4 4) (J : V 4 →L[ℝ] V 4) (v : V 4) (send read : Ten ℝ) : ℝ :=
  |(stretch A J).det| *
    (-(2 * Real.pi)⁻¹ * (((labels J v 0)⁻¹ • send) ⬝ᵥ (|J.det|⁻¹ • read)))

/-- Contact inputs: receiver (`G, p, J`), sender (`q, I`), and the time from
contact to sender start (negative). -/
structure Stats where
  G : Mat 4 4
  p : V 3
  J : V 4 →L[ℝ] V 4
  q : V 3
  I : V 4 →L[ℝ] V 4
  offset : ℝ

namespace Stats

def v (s : Stats) : V 4 := tang s.G s.q

def screen (s : Stats) : V 4 →L[ℝ] V 2 := lens (symbol s.G) s.J s.v

def spark (s : Stats) : ℝ :=
  6 * logCoef (symbol s.G) s.J s.v (Coeff.sendOut s.G s.q s.offset) (Coeff.read s.G s.p)

def span (s : Stats) (z : Pair) : V 2 :=
  s.screen (s.J (tx 0 (tx 0 z.1)) - s.I (tx 0 (tx 0 z.2)))

def aim (s : Stats) : ℂ := ∏ i, complex (s.span (beams i))

structure Good (s : Stats) : Prop where
  reader : Lit s.G s.p s.J
  sender : Lit s.G s.q s.I
  ne : tang s.G s.p ≠ s.v

namespace Good

variable {s : Stats} (h : s.Good)
include h

lemma rate : 0 < labels s.J s.v 0 := h.reader.transverse h.sender.ne h.ne

lemma spark_pos : 0 < s.spark := by
  apply mul_pos (by norm_num)
  have hs := Coeff.sign h.reader.sliced h.sender.ne h.reader.ne h.ne.symm s.offset
  unfold logCoef
  apply mul_pos (abs_pos.mpr (invertible_iff_det.mp h.reader.stretch_inv))
  rw [smul_dotProduct, dotProduct_smul]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity))
    (mul_neg_of_pos_of_neg (inv_pos.mpr h.rate)
      (mul_neg_of_pos_of_neg (inv_pos.mpr (abs_pos.mpr
        (invertible_iff_det.mp h.reader.inv))) hs))

lemma frame :
    Function.Surjective s.screen ∧ s.screen s.v = 0 ∧ s.screen (tang s.G s.p) = 0 :=
  ⟨h.reader.lens_surj, lens_v h.rate.ne', h.reader.lens_ray⟩

lemma aim_ne : s.aim ≠ 0 := by
  have hb (i) : basis i ≠ 0 := by simp [basis]
  have hl (i) : s.span (basis i, 0) ≠ 0 := by
    simp only [span, tx_zero_zero, map_zero, sub_zero]
    exact h.reader.lens_angle_ne (hb i)
  have hr (i) : s.span (0, basis i) ≠ 0 := by
    simp only [span, tx_zero_zero, map_zero, zero_sub, map_neg]
    exact neg_ne_zero.mpr (h.reader.lens_cross_ne h.sender h.ne (hb i))
  refine Finset.prod_ne_zero_iff.mpr (fun i _ ↦ complex_ne ?_)
  fin_cases i
  · exact hl 0
  · exact hl 1
  · exact hr 0
  · exact hr 1

lemma stable {s' : Hy Stats} (hG : Near (𝓝 s.G) s'.G)
    (hp : Near (𝓝 s.p) s'.p) (hq : Near (𝓝 s.q) s'.q)
    (hJ : Near (𝓝 s.J) s'.J) (hI : Near (𝓝 s.I) s'.I) (ho : Near (𝓝 s.offset) s'.offset) :
    Near (𝓝 s.spark) s'.spark ∧ Near (𝓝 s.screen) s'.screen ∧ Near (𝓝 s.aim) s'.aim := by
  have hA := hG.map_nhds (cd_symbol h.reader.sliced).continuousAt
  have hv : Near (𝓝 s.v) s'.v :=
    (hG.prodMk hq).map_nhds (cd_tang (n := ω) h.reader.sliced h.sender.ne).continuousAt
  have hP : Near (𝓝 s.screen) s'.screen :=
    ((hA.prodMk hJ).prodMk hv).map_nhds (cd_lens h.reader h.rate.ne').continuousAt
  refine ⟨?_, hP, ?_⟩
  · have hl := hJ.map_nhds (cd_labels h.reader.inv).continuousAt
    have hS := (hA.prodMk hJ).map_nhds (cd_stretch h.reader).continuousAt
    have hs := ((hG.prodMk hq).prodMk ho).map_nhds
      (Coeff.cd_send h.reader.sliced h.sender.ne _).continuousAt
    have hr := (hG.prodMk hp).map_nhds (Coeff.cd_read h.reader.sliced h.reader.ne).continuousAt
    have hs' := ((((hl.clm_apply hv).apply 0).inv h.rate.ne').smul hs)
    have hr' := ((hJ.map_nhds cd_det.continuous.continuousAt).norm.inv
      (norm_ne_zero_iff.mpr (invertible_iff_det.mp h.reader.inv))).smul hr
    have hd := (hs'.prodMk hr').map_nhds (continuous_fst.dotProduct continuous_snd).continuousAt
    exact (Near.const _).mul (((hS.map_nhds cd_det.continuous.continuousAt).norm).mul
      ((Near.const _).mul hd))
  · unfold aim
    apply tendsto_finsetProd
    intro i _
    have hi : Near (𝓝 (s.span (beams i))) (s'.span (beams i)) :=
      hP.clm_apply ((hJ.clm_apply (.const _)).sub (hI.clm_apply (.const _)))
    exact hi.map_nhds complex.continuous.continuousAt

end Good

end Stats

/-! ## Local inversion of parameterized maps

Convenient for coordinate changes to optical labels.
-/

section

variable {Θ E : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a point on the graph of a diffeomorphism. -/
structure Unwind (f g : E → E) (x y : E) : Prop where
  forward : f x = y
  backward : g y = x
  fd : DifferentiableAt ℝ f x
  gd : DifferentiableAt ℝ g y
  left : ∀ᶠ z in 𝓝 x, g (f z) = z
  right : ∀ᶠ z in 𝓝 y, f (g z) = z

namespace Unwind

variable {f g : E → E} {x y : E}

lemma rev (h : Unwind f g x y) : Unwind g f y x :=
  ⟨h.backward, h.forward, h.gd, h.fd, h.right, h.left⟩

lemma chain (h : Unwind f g x y) (v : E) : fderiv ℝ g y (fderiv ℝ f x v) = v := by
  obtain rfl := h.forward
  have e : (g ∘ f) =ᶠ[𝓝 x] id := h.left
  exact DFunLike.congr_fun (by rw [← fderiv_comp x h.gd h.fd, e.fderiv_eq, fderiv_id] :
    (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = .id ℝ E) v

lemma inv (h : Unwind f g x y) : (fderiv ℝ f x).IsInvertible :=
  ⟨{ (fderiv ℝ f x) with
      invFun := fderiv ℝ g y
      left_inv := h.chain
      right_inv := h.rev.chain
      continuous_invFun := (fderiv ℝ g y).continuous }, rfl⟩

lemma inverse (h : Unwind f g x y) : fderiv ℝ g y = (fderiv ℝ f x).inverse := by
  ext v
  exact (h.inv.inverse_apply_eq.mpr (h.rev.chain v).symm).symm

end Unwind

/-- An inverse choice, near a center, for maps depending on a parameter. -/
def undo (f : Θ → E → E) (c : E → E) (θ : Θ) (y : E) : E :=
  (back (fun z ↦ (z.1, f z.1 z.2)) (fun z ↦ (z.1, c z.2)) (θ, y)).2

open Function (uncurry)

structure Warp (k : ℕ) (f : Hy (Θ → E → E)) (f₀ : Θ → E → E)
    (g : Hy (Θ → E → E)) (g₀ : Θ → E → E) (θ : Θ) (x y : E) : Prop where
  pair : Unwind (f₀ θ) (g₀ θ) x y
  forth : Strong k (uncurry f) (uncurry f₀) (θ, x)
  motion : Cloud (θ, x) (fun z ↦ Unwind (f z.1) (g z.1) z.2 (f z.1 z.2))
  motion₀ : ∀ᶠ z : Θ × E in 𝓝 (θ, x), Unwind (f₀ z.1) (g₀ z.1) z.2 (f₀ z.1 z.2)

variable {k : ℕ} {f g : Hy (Θ → E → E)} {f₀ g₀ : Θ → E → E} {θ : Θ} {x y : E}

/-- Information from both sides. -/
def Duplex (k : ℕ) (f : Hy (Θ → E → E)) (f₀ : Θ → E → E)
    (g : Hy (Θ → E → E)) (g₀ : Θ → E → E) (θ : Θ) (x y : E) : Prop :=
  Warp k f f₀ g g₀ θ x y ∧ Warp k g g₀ f f₀ θ y x

private lemma make_unwind {u v : Θ → E → E} {x : Θ × E}
    (hf : DifferentiableAt ℝ (uncurry u) x)
    (hg : DifferentiableAt ℝ (uncurry v) (x.1, u x.1 x.2))
    (hl : ∀ᶠ z in 𝓝 x, v z.1 (u z.1 z.2) = z.2)
    (hr : ∀ᶠ z in 𝓝 (x.1, u x.1 x.2), u z.1 (v z.1 z.2) = z.2) :
    Unwind (u x.1) (v x.1) x.2 (u x.1 x.2) := by
  have hs (a : E) : DifferentiableAt ℝ (fun t ↦ (x.1, t)) a :=
    (differentiableAt_const _).prodMk differentiableAt_id
  exact ⟨rfl, hl.self_of_nhds,
    hf.comp (f := fun t ↦ (x.1, t)) x.2 (hs _), hg.comp (f := fun t ↦ (x.1, t)) (u x.1 x.2) (hs _),
    (hs x.2).continuousAt.eventually hl, (hs _).continuousAt.eventually hr⟩

private lemma make_warp (hk : 1 ≤ k)
    (hf : Strong k (uncurry f) (uncurry f₀) (θ, x))
    (hg : Strong k (uncurry g) (uncurry g₀) (θ, y)) (he : f₀ θ x = y)
    (hl : Cloud (θ, x) (fun z ↦ g z.1 (f z.1 z.2) = z.2))
    (hr : Cloud (θ, y) (fun z ↦ f z.1 (g z.1 z.2) = z.2))
    (hl₀ : ∀ᶠ z in 𝓝 (θ, x), g₀ z.1 (f₀ z.1 z.2) = z.2)
    (hr₀ : ∀ᶠ z in 𝓝 (θ, y), f₀ z.1 (g₀ z.1 z.2) = z.2) :
    Warp k f f₀ g g₀ θ x y := by
  subst y
  have hn : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.ne_zero_iff_zero_lt.mpr hk
  have hc := continuousAt_fst.prodMk_nhds hf.cd₀.continuousAt
  have hc₀ : ∀ᶠ z in 𝓝 (θ, x), Unwind (f₀ z.1) (g₀ z.1) z.2 (f₀ z.1 z.2) := by
    filter_upwards [hf.eventually, hc.eventually hg.eventually,
      eventually_eventually_nhds.mpr hl₀, hc.eventually (eventually_eventually_nhds.mpr hr₀)]
      with z a b c d
    exact make_unwind (x := z) (a.cd₀.differentiableAt hn) (b.cd₀.differentiableAt hn) c d
  refine ⟨hc₀.self_of_nhds, hf, fun z hz ↦ ?_, hc₀⟩
  have hz' := hz.fst.prodMk (hf.near hz)
  filter_upwards [hf.cd hz, hg.cd hz', hl.germ hz, hr.germ hz'] with i a b c d
  exact make_unwind (x := z) (a.differentiableAt (by decide))
    (b.differentiableAt (by decide)) c d

lemma duplex_undo [CompleteSpace Θ] [CompleteSpace E] {c : E → E}
    (hf : Strong k (uncurry f) (uncurry f₀) (θ, x)) (he : f₀ θ x = y) (hk : 1 ≤ k)
    (hd : (fderiv ℝ (f₀ θ) x).IsInvertible) (hc : Tendsto c (𝓝 y) (𝓝 x)) :
    Duplex k f f₀ (undo f c) (undo f₀ c) θ x y := by
  subst y
  have hd' : (fderiv ℝ (fun z ↦ (z.1, uncurry f₀ z)) (θ, x)).IsInvertible := by
    have hd₀ := (hf.of_le hk).cd₀.differentiableAt (by simp)
    rw [differentiableAt_fst.fderiv_prodMk hd₀, fderiv_fst]
    refine invertible_triangular ?_
    rw [← fderiv_slice2 hd₀]
    exact hd
  have h := (Strong.id.fst.pair hf).inverse_back hk hd' (c := fun z ↦ (z.1, c z.2))
    (continuousAt_fst.prodMk_nhds (hc.comp continuousAt_snd))
  have hg : Strong k (uncurry (undo f c)) (uncurry (undo f₀ c)) (θ, f₀ θ x) :=
    h.strong.snd
  have hl : Cloud (θ, x) (fun z ↦ undo f c z.1 (f z.1 z.2) = z.2) :=
    fun _ hz ↦ (h.left hz).mono fun he ↦ congrArg Prod.snd he
  have hl₀ : ∀ᶠ z in 𝓝 (θ, x), undo f₀ c z.1 (f₀ z.1 z.2) = z.2 :=
    h.left₀.mono fun _ he ↦ congrArg Prod.snd he
  have aux {z w : Θ × E} {f : Θ → E → E} (he : (w.1, uncurry f w) = z) :
      f z.1 w.2 = z.2 := by subst z; rfl
  have hr : Cloud (θ, f₀ θ x) (fun z ↦ f z.1 (undo f c z.1 z.2) = z.2) :=
    fun _ hz ↦ (h.right hz).mono aux
  have hr₀ : ∀ᶠ z in 𝓝 (θ, f₀ θ x), f₀ z.1 (undo f₀ c z.1 z.2) = z.2 :=
    h.right₀.mono fun _ ↦ aux
  exact ⟨make_warp hk hf hg rfl hl hr hl₀ hr₀,
    make_warp hk hg hf hl₀.self_of_nhds hr hl hr₀ hl₀⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal
