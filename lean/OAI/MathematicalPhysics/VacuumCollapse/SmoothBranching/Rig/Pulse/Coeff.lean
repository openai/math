module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Synthetic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated

/-!
# Linear coefficients in the synthetic coordinates

We write the operator with symmetric principal coefficients, in
non-divergence form. `first_sym` is the key self-adjointness identity
at subprincipal level, with the factor of the coordinate volume.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open EAlg WJ Render Render.Gravity Cyl _root_.Matrix _root_.Filter
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4
local notation "M" => Mat 4 4
local notation "D" => Mat 10 10

namespace Coef

def slots (S : Co) (x : X) : D :=
  action (S x)

def box (S : Co) : BlockField :=
  rawBlock (ground S) (up S)

def ca (S : Co) (i j : Ix) (x : X) : D :=
  linA (ground S x) (box S x) i j

def cas (S : Co) (i j : Ix) (x : X) : D := ca S i j x + ca S j i x

def cb (S : Co) (i : Ix) (x : X) : D :=
  linB (j1 (ground S) x) (j1 (box S) x) i

def cc (S : Co) (x : X) : D :=
  linC 0 (j2 (ground S) x) (j2 (box S) x)

end Coef

open Coef

def density (S : M) : ℝ := |S.det|

def lowerOne (S : Co) (i : Ix) (x : X) : D :=
  decode (S x) * (cb S i x * slots S x + ∑ j, cas S j i x * pd j (slots S) x)

def lowerZero (S : Co) (x : X) : D :=
  decode (S x) * (
    (∑ i, ∑ j, ca S i j x * pd i (pd j (slots S)) x) +
    (∑ i, cb S i x * pd i (slots S) x) +
    cc S x * slots S x)

variable {S T : Co} {x : X} {f : Fabric}

namespace Coef

lemma principal_decoded (hd : (S x).det ≠ 0) (i j : Ix) :
    principal (S x) i j = (2 : ℝ)⁻¹ •
      (decode (S x) * cas S i j x * slots S x) := by
  rw [cas, Matrix.mul_add, Matrix.add_mul]
  exact principal_eq (principal_witness hd (j1 (ground S) x).2) i j

lemma slots_cd (hs : Sound S x) : ContDiffAt ℝ 2 (slots S) x :=
  action_cd hs.two

lemma box_cd (hs : Sound S x) : ContDiffAt ℝ 2 (box S) x :=
  rawBlock_cd hs.g_cd hs.ready.cdY hs.ready.lor hs.ready.time

lemma ca_cd (hs : Sound S x) (i j : Ix) : ContDiffAt ℝ 2 (ca S i j) x := by
  have h := linA_cd hs.ready.cd (box_cd hs) hs.ready.det
  exact contDiffAt_pi.mp (contDiffAt_pi.mp h i) j

lemma cas_cd (hs : Sound S x) (i j : Ix) : ContDiffAt ℝ 2 (cas S i j) x :=
  (ca_cd hs i j).add (ca_cd hs j i)

lemma cas_sym (hs : Sound S x) (i j : Ix) : (cas S i j x)ᵀ = cas S i j x := by
  rw [cas,ca,ca,transpose_add,transpose_linA hs.ready.det,transpose_linA hs.ready.det,add_comm]

lemma pd_dress (hs : Sound S x) (hf : ContDiffAt ℝ 2 f x) (i : Ix) :
    pd i (dress S f) x =
      pd i (slots S) x *ᵥ f x + slots S x *ᵥ pd i f x :=
  pd_matrix_mulVec ((slots_cd hs).differentiableAt (by decide)) (hf.differentiableAt (by decide))

lemma pd2_dress (hs : Sound S x) (hf : ContDiffAt ℝ 2 f x) (i j : Ix) :
    pd i (pd j (dress S f)) x =
      pd i (pd j (slots S)) x *ᵥ f x + pd j (slots S) x *ᵥ pd i f x +
      (pd i (slots S) x *ᵥ pd j f x + slots S x *ᵥ pd i (pd j f) x) := by
  have hu := (slots_cd hs).differentiableAt (by decide)
  have hu' := ((slots_cd hs).pd j le_rfl).differentiableAt one_ne_zero
  have hv := hf.differentiableAt (by decide)
  have hv' := (hf.pd j le_rfl).differentiableAt one_ne_zero
  rw [← pd_matrix_mulVec hu' hv, ← pd_matrix_mulVec hu hv',
    ← pd_add (hu'.matrix_mulVec hv) (hu.matrix_mulVec hv')]
  apply Filter.EventuallyEq.pd_eq
  filter_upwards [hs.nhds,hf.eventually (by decide)] with y hs hf using pd_dress hs hf j

lemma principal_hess (hd : (S x).det ≠ 0) (hf : ContDiffAt ℝ 2 f x) :
    decode (S x) *ᵥ (∑ i, ∑ j, ca S i j x *ᵥ slots S x *ᵥ pd i (pd j f) x) =
      ∑ i, ∑ j, principal (S x) i j *ᵥ pd i (pd j f) x := by
  simp only [principal_decoded hd,smul_mulVec, ← mulVec_mulVec,← Finset.smul_sum,
    ← mulVec_sum,cas,add_mulVec,Finset.sum_add_distrib]
  have h : (∑ i, ∑ j, ca S j i x *ᵥ slots S x *ᵥ pd i (pd j f) x) =
      ∑ i, ∑ j, ca S i j x *ᵥ slots S x *ᵥ pd i (pd j f) x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [pd_comm hf]
  rw [h,mulVec_add,← two_smul ℝ,inv_smul_smul₀ two_ne_zero]

lemma before [Gravity.API] (hs : Sound S x) (hf : ContDiffAt ℝ 2 f x) :
    Lin S f x =
      decode (S x) *ᵥ (
        -(∑ i, ∑ j, ca S i j x *ᵥ pd i (pd j (dress S f)) x) -
        (∑ i, cb S i x *ᵥ pd i (dress S f) x) -
        cc S x *ᵥ slots S x *ᵥ f x) := by
  rw [Lin,raw_expand hs.ready (box_cd hs) (dress_cd hs.two hf)]
  rfl

end Coef

lemma lin_expand [Gravity.API] (hs : Sound S x) (hf : ContDiffAt ℝ 2 f x) :
    Lin S f x =
      -(∑ i, ∑ j, principal (S x) i j *ᵥ pd i (pd j f) x) -
      (∑ i, lowerOne S i x *ᵥ pd i f x) -
      lowerZero S x *ᵥ f x := by
  rw [before hs hf, ← principal_hess hs.det hf]
  have h : (∑ i, ∑ j, ca S i j x *ᵥ pd i (slots S) x *ᵥ pd j f x) =
      ∑ i, ∑ j, ca S j i x *ᵥ pd j (slots S) x *ᵥ pd i f x := Finset.sum_comm
  simp only [pd2_dress hs hf,pd_dress hs hf,lowerOne,lowerZero,cas,
    ← mulVec_mulVec,add_mulVec,sum_mulVec]
  simp only [← mulVec_sum,← mulVec_neg,← mulVec_sub]
  refine congrArg _ ?_
  simp only [mulVec_add, Finset.sum_add_distrib]
  rw [h]
  abel

lemma density_decode {S : M} (hd : S.det ≠ 0) :
    density S • W * decode S = (action S)ᵀ := by
  rw [density,Matrix.smul_mul,W_decode hd,smul_inv_smul₀ (abs_ne_zero.mpr hd)]

def current (S : M) (i j : Ix) : D :=
  (2 : ℝ) • (density S • W * principal S i j)

namespace Coef

lemma current_eq (hd : (S x).det ≠ 0) (i j : Ix) :
    current (S x) i j = (slots S x)ᵀ * cas S i j x * slots S x := by
  rw [current,principal_decoded hd, Matrix.mul_smul, smul_inv_smul₀ two_ne_zero,
    ← mul_assoc, ← mul_assoc, density_decode hd]; rfl

lemma pd_current (hs : Sound S x) (i j k : Ix) :
    pd k (fun y => current (S y) i j) x =
      (pd k (slots S) x)ᵀ * cas S i j x * slots S x +
      (slots S x)ᵀ * pd k (cas S i j) x * slots S x +
      (slots S x)ᵀ * cas S i j x * pd k (slots S) x := by
  have hd := (slots_cd hs).differentiableAt (by decide)
  have hd' := (cas_cd hs i j).differentiableAt (by decide)
  have he : (fun y => current (S y) i j) =ᶠ[𝓝 x]
      (fun y => (slots S y)ᵀ * cas S i j y * slots S y) :=
    hs.nhds.mono fun _ h => current_eq h.det i j
  rw [he.pd_eq, pd_matrix_mul (hd.matrix_transpose.matrix_mul hd') hd,
    pd_matrix_mul hd.matrix_transpose hd',pd_matrix_transpose hd, Matrix.add_mul]

lemma cb_sym [Gravity.API] (hs : Sound S x) (i : Ix) :
    cb S i x + (cb S i x)ᵀ = ∑ j, pd j (cas S j i) x :=
  Gravity.API.linB_sym_physical hs.ready.det (hs.g_cd.differentiableAt (by decide))
    ((box_cd hs).differentiableAt (by decide)) i

end Coef

lemma first_sym [Gravity.API] (hs : Sound S x) (i : Ix) :
    density (S x) • W * lowerOne S i x + (density (S x) • W * lowerOne S i x)ᵀ =
      ∑ j, pd j (fun y => current (S y) j i) x := by
  simp only [pd_current hs, Finset.sum_add_distrib]
  rw [lowerOne, ← mul_assoc, density_decode hs.det,
    show action (S x) = slots S x from rfl]
  have h : (∑ j, (slots S x)ᵀ * pd j (cas S j i) x * slots S x) =
      (slots S x)ᵀ * (cb S i x + (cb S i x)ᵀ) * slots S x := by
    rw [cb_sym hs,Matrix.mul_sum,Matrix.sum_mul]
  rw [h]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sum,transpose_add,transpose_mul,
    transpose_sum,transpose_transpose,cas_sym hs,mul_assoc]
  abel

section
variable [Gravity.API]

lemma lin_const (hs : Sound S x) (h : H) :
    Lin S (fun _ => h) x = -(lowerZero S x *ᵥ h) := by
  have he (i : Ix) : pd i (fun _ : X => h) = (fun _ => (0 : H)) :=
    funext fun _ => pd_const _
  rw [lin_expand hs contDiffAt_const]
  simp only [he,pd_const,mulVec_zero,Finset.sum_const_zero,neg_zero,sub_self,zero_sub]

lemma lin_probe (hs : Sound S x) (k : Ix) (h : H) :
    Lin S (fun y => (y k - x k) • h) x = -(lowerOne S k x *ᵥ h) := by
  have he (i : Ix) : pd i (fun y : X => (y k - x k) • h) =
      fun _ => if i = k then h else 0 := by
    funext y
    rw [pd_fun_smul (by fun_prop) (by fun_prop),pd_const,smul_zero,add_zero,
      pd_fun_sub (by fun_prop) (by fun_prop),pd_const,sub_zero,pd_proj]
    simp [eq_comm,ite_smul]
  rw [lin_expand hs (by fun_prop)]
  simp only [sub_self,zero_smul,he,pd_const,mulVec_zero,Finset.sum_const_zero,neg_zero,
    zero_sub,sub_zero]
  simp [apply_ite]

variable [CovarianceAPI] {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0)
  (he : S =ᶠ[𝓝 x] (fun y => a • T (c • y)))
  (hs : Sound S x) (ht : Sound T (c • x))
include ha hc he hs ht

lemma lowerZero_rescale :
    lowerZero S x = (c/a)^2 • lowerZero T (c • x) := by
  refine ext_mulVec fun h => ?_
  have e := lin_rescale ha hc he (h := fun _ => h) .rfl ht contDiffAt_const
  rw [lin_const hs,lin_const ht,smul_neg,neg_inj] at e
  rw [smul_mulVec,e]

lemma lowerOne_rescale (k : Ix) :
    lowerOne S k x = (c / a^2) • lowerOne T k (c • x) := by
  refine ext_mulVec fun h => ?_
  have e := lin_rescale ha hc he (f := fun y => (y k - x k) • h)
    (h := fun y => (y k - (c • x) k) • (c⁻¹ • h)) (Eventually.of_forall fun y => by
      simp only [Pi.smul_apply,smul_eq_mul,smul_smul,← mul_sub]
      rw [mul_right_comm, mul_inv_cancel₀ hc, one_mul])
    ht (by fun_prop)
  rw [lin_probe hs,lin_probe ht,mulVec_smul,smul_neg,neg_inj,smul_smul] at e
  rw [smul_mulVec,e]
  congr 1
  field_simp

end
section
private lemma jac_center (x y : X) :
    jacmat (fun z => (2 : ℝ) • z - x) y = (2 : ℝ) • 1 := by
  refine ext_mulVec fun v => ?_
  rw [jacmat_mulVec,fderiv_sub_const,
    ← jacmat_mulVec, jac_rescale]

variable [CovarianceAPI]

private lemma flat_factor (x : X) {p : Fabric} (hp : ContDiffAt ℝ 2 p x)
    {a : ℝ} (hne : a ≠ 4) (h : ∀ z, p ((2 : ℝ) • z - x) = a • p z) :
    Lin 1 p x = 0 := by
  let φ : VField := fun z => (2 : ℝ) • z - x
  have hx : φ x = x := by simp [φ,two_smul ℝ]
  have hw : Warp 1 1 1 2⁻¹ φ x := by
    constructor
    · constructor
      · exact inv_ne_zero two_ne_zero
      · unfold φ; fun_prop
      · rw [jac_center,det_smul,det_one]; positivity
    · refine Eventually.of_forall fun y => ⟨Spatial.one,?_⟩
      rw [jac_center]
      simp only [Pi.one_apply,one_mul]
      rw [inv_smul_smul₀ two_ne_zero]
  have hm : Matches φ 1 x (a • p) p :=
    Eventually.of_forall fun z => by
      simp only [Pi.one_apply, action_one, one_mulVec, Pi.smul_apply]
      exact (h z).symm
  have e := hw.lin hm (sound_one _) (hx.symm ▸ hp)
  rw [lin_smul,hx,Pi.one_apply,action_one,one_mulVec,show ((2:ℝ)⁻¹^2)⁻¹ = 4 by norm_num] at e
  exact (smul_eq_zero_iff_right (sub_ne_zero.mpr hne)).mp (by rw [sub_smul]; exact sub_eq_zero.mpr e)

variable [Gravity.API]

lemma lowerZero_one (x : X) : lowerZero 1 x = 0 := by
  refine ext_mulVec fun h => ?_
  rw [zero_mulVec,← neg_eq_zero,← lin_const (sound_one x)]
  exact flat_factor x contDiffAt_const (a := 1) (by norm_num) (by simp)

lemma lowerOne_one (x : X) (i : Ix) : lowerOne 1 i x = 0 := by
  refine ext_mulVec fun h => ?_
  rw [zero_mulVec,← neg_eq_zero,← lin_probe (sound_one x)]
  refine flat_factor x (by fun_prop) (a := 2) (by norm_num) ?_
  intro z
  rw [Pi.sub_apply,Pi.smul_apply,smul_smul,smul_eq_mul]
  congr 1
  ring

lemma lin_flat (hf : ContDiffAt ℝ 2 f x) :
    Lin 1 f x = -(∑ i, ∑ j, principal 1 i j *ᵥ pd i (pd j f) x) := by
  rw [lin_expand (sound_one x) hf]
  simp only [Pi.one_apply,lowerOne_one,lowerZero_one,zero_mulVec,Finset.sum_const_zero,sub_zero]

end

/-! ### Phase expansion and transport current -/

def covector (s : X → ℝ) (x : X) : X := fun i => pd i s x

def sublead (S : Co) (s : X → ℝ) (x : X) : D :=
  -(∑ i, ∑ j, pd i (pd j s) x • principal (S x) i j) -
    ∑ i, pd i s x • lowerOne S i x

/-- Commutator `[Lin, s]`, the transport operator. -/
def TOp (S : Co) (s : X → ℝ) (f : Fabric) : Fabric :=
  fun x => (∑ i, flux (S x) (covector s x) i *ᵥ pd i f x) + sublead S s x *ᵥ f x

variable {s : X → ℝ}

section
variable (hs : ContDiffAt ℝ 2 s x) (hf : ContDiffAt ℝ 2 f x)
  {p p' p'' : ℝ → ℝ} (hp : ∀ t, HasDerivAt p (p' t) t)
  (hp' : ∀ t, HasDerivAt p' (p'' t) t)
include hp

private lemma phase_d (hd : DifferentiableAt ℝ s x) (df : DifferentiableAt ℝ f x) (i : Ix) :
    pd i ((p ∘ s) • f) x =
      p' (s x) • pd i s x • f x + p (s x) • pd i f x := by
  rw [pd_smul ((hp _).differentiableAt.comp x hd) df,
    pd_comp (hp _).differentiableAt hd,
    (hp _).hasFDerivAt.fderiv]
  change ((pd i s x) * p' (s x)) • _ + _ = _
  rw [mul_comm,mul_smul]; rfl

include hs hf hp'

private lemma phase_d2 (i j : Ix) :
    pd i (pd j ((p ∘ s) • f)) x =
      p'' (s x) • pd i s x • pd j s x • f x +
      p' (s x) • (pd j s x • pd i f x + pd i s x • pd j f x +
        pd i (pd j s) x • f x) +
      p (s x) • pd i (pd j f) x := by
  have he : pd j ((p ∘ s) • f) =ᶠ[𝓝 x]
      (p' ∘ s) • (pd j s • f) + (p ∘ s) • pd j f := by
    filter_upwards [hs.eventually (by decide),hf.eventually (by decide)] with y hs hf using
      phase_d hp (hs.differentiableAt (by decide)) (hf.differentiableAt (by decide)) j
  have hs' := ((hs.pd j le_rfl).differentiableAt one_ne_zero)
  have hf' := ((hf.pd j le_rfl).differentiableAt one_ne_zero)
  have hs := hs.differentiableAt (by decide)
  have hf := hf.differentiableAt (by decide)
  rw [he.pd_eq,pd_add (((hp' _).differentiableAt.comp x hs).smul (hs'.smul hf))
    (((hp _).differentiableAt.comp x hs).smul hf'),
    phase_d hp' hs (hs'.smul hf),phase_d hp hs hf',pd_smul hs' hf,
    show (pd j s • f) x = pd j s x • f x from rfl]
  simp only [smul_add]; abel

lemma lin_phase [Gravity.API] (pc : ContDiffAt ℝ 2 p (s x)) (ht : Sound S x) :
    Lin S ((p ∘ s) • f) x =
      -(p'' (s x) • (lead (S x) (covector s x) *ᵥ f x)) +
      p' (s x) • TOp S s f x + p (s x) • Lin S f x := by
  have h :
      (∑ i, ∑ j, pd i s x • (principal (S x) i j *ᵥ pd j f x)) =
       ∑ i, ∑ j, pd j s x • (principal (S x) i j *ᵥ pd i f x) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [principal_symm]
  rw [lin_expand ht ((pc.comp x hs).smul hf),lin_expand ht hf,← principal_sum ht.det]
  simp only [phase_d2 hs hf hp hp', phase_d hp (hs.differentiableAt (by decide))
    (hf.differentiableAt (by decide)),TOp,flux,sublead,covector,
    show ((p ∘ s) • f) x = p (s x) • f x from rfl,
    sum_mulVec,smul_mulVec,sub_mulVec,neg_mulVec,mulVec_add,mulVec_smul,mul_smul]
  simp only [smul_add, smul_sub,smul_neg, Finset.sum_add_distrib, ← Finset.smul_sum]
  simp only [← Finset.smul_sum] at h
  rw [h, neg_smul, two_smul ℝ]
  simp only [smul_add,smul_neg]; abel

end

lemma lin_product [Gravity.API] (ht : Sound S x) (hs : ContDiffAt ℝ 2 s x)
    (hf : ContDiffAt ℝ 2 f x) :
    Lin S (s • f) x = TOp S s f x + s x • Lin S f x := by
  simpa only [Function.id_comp,id_eq,zero_smul,one_smul,neg_zero,zero_add] using
    lin_phase hs hf hasDerivAt_id (fun _ => hasDerivAt_const _ _) contDiffAt_id ht

lemma principal_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : E → M} {x : E} {n : ℕ∞ω}
    (hc : ContDiffAt ℝ n S x) (hd : (S x).det ≠ 0) (i j : Ix) :
    ContDiffAt ℝ n (fun y => principal (S y) i j) x := by
  have h (ξ : X) : ContDiffAt ℝ n (fun y => lead (S y) ξ) x :=
    Λ_cd contDiffAt_const
      ((hc.matrix_inv hd).matrix_transpose.matrix_mulVec contDiffAt_const) det_mink_add_zero
  exact (contDiffAt_const (c := (2:ℝ)⁻¹)).smul (((h _).sub (h _)).sub (h _))

def weight (S : M) : D := density S • W

def weightedFlux (S : Co) (s : X → ℝ) (i : Ix) (x : X) : D :=
  weight (S x) * flux (S x) (covector s x) i

lemma current_cd (hs : Sound S x) (i j : Ix) :
    ContDiffAt ℝ 2 (fun y => current (S y) i j) x := by
  have hd : ContDiffAt ℝ 2 (fun y => density (S y)) x :=
    smooth_abs hs.two.matrix_det hs.det
  exact (contDiffAt_const (c := (2:ℝ))).smul
    ((hd.smul contDiffAt_const).matrix_mul (principal_cd hs.two hs.det i j))

lemma weightedFlux_eq (S : Co) (s : X → ℝ) (i : Ix) :
    weightedFlux S s i = -(∑ j, pd j s • (fun y => current (S y) i j)) := by
  funext x
  rw [Pi.neg_apply,Finset.sum_apply,weightedFlux,flux,Matrix.mul_smul,neg_smul,
    Matrix.mul_sum,Finset.smul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [Matrix.mul_smul, smul_comm]; rfl

lemma weight_symmetric (S : M) : (weight S)ᵀ = weight S := by
  rw [weight,transpose_smul,transpose_W]

lemma weightedFlux_symmetric (S : Co) (s : X → ℝ) (i : Ix) (x : X) :
    (weightedFlux S s i x)ᵀ = weightedFlux S s i x := by
  rw [weightedFlux,transpose_mul,weight_symmetric,weight,Matrix.mul_smul,Matrix.smul_mul,
    flux_adjoint]

lemma weightedFlux_cd (ht : Sound S x) (hs : ContDiffAt ℝ 2 s x) (i : Ix) :
    ContDiffAt ℝ 1 (weightedFlux S s i) x := by
  rw [weightedFlux_eq]
  apply ContDiffAt.neg
  rw [Finset.sum_fn]
  exact ContDiffAt.sum fun j _ => (hs.pd (m := 1) j le_rfl).smul
    ((current_cd ht i j).of_le (by decide))

lemma pd_weightedFlux (ht : Sound S x) (hs : ContDiffAt ℝ 2 s x) (i : Ix) :
    pd i (weightedFlux S s i) x =
      -((∑ j, pd i (pd j s) x • current (S x) i j) +
        ∑ j, pd j s x • pd i (fun y => current (S y) i j) x) := by
  have hc (j) := (current_cd ht i j).differentiableAt (by decide)
  have hd (j) := (hs.pd j le_rfl).differentiableAt one_ne_zero
  rw [weightedFlux_eq,pd_neg,pd_sum (fun j _ => (hd j).smul (hc j)),
    ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => pd_smul (hd j) (hc j))

private def bothSides (S : M) : D →ₗ[ℝ] D where
  toFun H₀ := weight S * H₀ + (weight S * H₀)ᵀ
  map_add' _ _ := by rw [Matrix.mul_add,transpose_add,add_add_add_comm]
  map_smul' _ _ := by rw [Matrix.mul_smul,transpose_smul,← smul_add]; rfl

private lemma both_principal (S : M) (i j : Ix) :
    bothSides S (principal S i j) = current S i j := by
  change weight S * principal S i j + (weight S * principal S i j)ᵀ = _
  rw [transpose_mul,weight_symmetric,weight,Matrix.mul_smul,principal_adjoint, Matrix.smul_mul,
    ← two_smul ℝ,current,Matrix.smul_mul]

lemma sublead_sym [Gravity.API] (ht : Sound S x) (hs : ContDiffAt ℝ 2 s x) :
    weight (S x) * sublead S s x + (weight (S x) * sublead S s x)ᵀ =
      ∑ i, pd i (weightedFlux S s i) x := by
  have h (j) : bothSides (S x) (lowerOne S j x) =
      ∑ i, pd i (fun y => current (S y) i j) x := first_sym ht j
  change bothSides (S x) (sublead S s x) = _
  simp only [sublead,map_sub,map_neg,map_sum,map_smul,both_principal,h,
    Finset.smul_sum,pd_weightedFlux ht hs, Finset.sum_neg_distrib,Finset.sum_add_distrib]
  rw [neg_add,sub_eq_add_neg]
  exact congrArg (fun t => -_ + -t) Finset.sum_comm

private lemma form_t (U : D) (v : H) : bil Uᵀ v v = bil U v v := by
  rw [bil,dot_mv,transpose_transpose,dotProduct_comm]; rfl

private lemma pd_form {A : X → D} (ha : DifferentiableAt ℝ A x) (he : (A x)ᵀ = A x)
    (hf : DifferentiableAt ℝ f x) (i : Ix) :
    pd i (fun y => bil (A y) (f y) (f y)) x =
      2 * bil (A x) (f x) (pd i f x) + bil (pd i A x) (f x) (f x) := by
  simp only [bil]
  rw [pd_dotProduct hf (ha.matrix_mulVec hf), pd_matrix_mulVec ha hf,dot_mv,he,
    dotProduct_comm _ (f x),dotProduct_add]
  ring

lemma continuity_flux [Gravity.API] (ht : Sound S x) (hs : ContDiffAt ℝ 2 s x)
    (hf : DifferentiableAt ℝ f x) :
    (∑ i, pd i (fun y => bil (weightedFlux S s i y) (f y) (f y)) x) =
      2 * bil (weight (S x)) (f x) (TOp S s f x) := by
  simp only [pd_form ((weightedFlux_cd ht hs _).differentiableAt one_ne_zero)
    (weightedFlux_symmetric S s _ x) hf, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [bil, ← dotProduct_sum, ← sum_mulVec]
  rw [← sublead_sym ht hs,add_mulVec,dotProduct_add]
  have ht' := form_t (weight (S x) * sublead S s x) (f x)
  simp only [bil] at ht'
  rw [ht',← two_mul]
  simp only [weightedFlux, TOp, ← mulVec_mulVec, ← mulVec_sum,
    mulVec_add, dotProduct_add,mul_add]

attribute [irreducible] lowerOne lowerZero TOp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse
