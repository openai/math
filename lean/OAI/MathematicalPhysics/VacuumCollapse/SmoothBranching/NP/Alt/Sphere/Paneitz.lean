module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsModelSphereSky
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereArea
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# The trace-free Hessian complex

Angular divergence, Laplacian and HH (twice trace-free Hessian).
Adjunction properties, Paneitz operator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Sphere

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped SmoothAt TangentTactic TensorLinear TensorRing.Gen

open _root_.Filter _root_.Set MeasureTheory
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open News

local notation "I" => Fin 3
local notation "Scalar" => V 3 → ℝ
local notation "μ" => sph.prob 2

/-! ## Mean over the sphere -/

abbrev incl : sph 2 → V 3 := sph.incl

lemma sky_incl (x) : incl x ∈ sky := sph.rad_incl x
lemma sky_surj {n} (h : n ∈ sky) : ∃ x, incl x = n := ⟨⟨n, rad_eq_one.mp h⟩, rfl⟩
lemma cont_incl : Continuous incl := continuous_subtype_val

variable {f g : Scalar} {n : V 3}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma integ {f : sph 2 → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

-- A linear extension to simplify bookkeeping in linear combinations.

lemma exists_mean : ∃ M : (Scalar) →ₗ[ℝ] ℝ,
    ∀ f, ContinuousOn f sky → M f = ∫ x, f (incl x) ∂μ := by
  let p : Submodule ℝ (Scalar) :=
    { carrier := {f | ContinuousOn f sky}
      add_mem' := fun hf hg => ContinuousOn.add hf hg
      zero_mem' := continuousOn_const
      smul_mem' := fun _ _ hf => continuousOn_const.smul hf }
  have hi (f : p) : Integrable (fun x => f.val (incl x)) μ :=
    integ ((show ContinuousOn _ sky from f.property).comp_continuous cont_incl sky_incl)
  let m : p →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, f.val (incl x) ∂μ
      map_add' := fun f g => integral_add (hi f) (hi g)
      map_smul' := fun a f => integral_smul a (fun x => f.val (incl x)) }
  obtain ⟨M, h⟩ := m.exists_extend
  exact ⟨M, fun f hf => DFunLike.congr_fun h ⟨f, hf⟩⟩

def M : (Scalar) →ₗ[ℝ] ℝ := exists_mean.choose

lemma M_eq (h : ContinuousOn f sky) : M f = ∫ x, f (incl x) ∂μ :=
  exists_mean.choose_spec f h

lemma M_add (f g : Scalar) : M (fun n => f n + g n) = M f + M g := map_add M f g
lemma M_sub (f g : Scalar) : M (fun n => f n - g n) = M f - M g := map_sub M f g
lemma M_smul (a : ℝ) (f : Scalar) : M (fun n => a * f n) = a * M f := map_smul M a f
lemma M_const (a : ℝ) : M (fun _ => a) = a := by
  rw [M_eq continuousOn_const, integral_const]
  simp

lemma M_sum {ι : Type*} [Fintype ι] (f : ι → Scalar) :
    M (fun n => ∑ i, f i n) = ∑ i, M (f i) := by
  simpa only [← Finset.sum_apply] using map_sum M f Finset.univ

lemma M_congr (h : ∀ n ∈ sky, f n = g n) : M f = M g := by
  have z : ContinuousOn (fun n => f n - g n) sky :=
    continuousOn_const.congr (fun _ hn => sub_eq_zero.mpr (h _ hn))
  rw [← sub_eq_zero, ← M_sub, M_eq z]
  simp [fun x => h _ (sky_incl x)]

lemma M_nonneg (h : ContinuousOn f sky) (h0 : ∀ n ∈ sky, 0 ≤ f n) : 0 ≤ M f := by
  rw [M_eq h]; exact integral_nonneg fun _ => h0 _ (sky_incl _)

lemma M_pos (h : ContinuousOn f sky) (h0 : ∀ n ∈ sky, 0 ≤ f n)
    (hn : n ∈ sky) (hp : 0 < f n) : 0 < M f := by
  obtain ⟨x, rfl⟩ := sky_surj hn
  rw [M_eq h]
  have c := h.comp_continuous cont_incl sky_incl
  exact integral_pos_of_integrable_nonneg_nonzero c (integ c)
    (fun _ => h0 _ (sky_incl _)) (x := x) hp.ne'

lemma M_test_zero (h : ContinuousOn f sky) (z : M (fun n => f n * f n) = 0)
    (hn : n ∈ sky) : f n = 0 := by
  by_contra hne
  exact (M_pos (h.mul h) (fun _ _ => mul_self_nonneg _) hn
    (mul_self_pos.mpr hne)).ne' z

/-! ## Angular operators -/

def Sm (f : V 3 → E) := ∀ n ∈ sky, ContDiffAt ℝ ∞ f n

namespace Sm

variable {f : V 3 → E}

lemma co (hf : Sm f) : ContinuousOn f sky :=
  fun _ hn => (hf _ hn).continuousAt.continuousWithinAt

lemma df (hf : Sm f) (hn : n ∈ sky) : DifferentiableAt ℝ f n :=
  (hf _ hn).differentiableAt (by decide)

lemma da (hf : Sm f) (i) : Sm (da3 i f) := fun _ hn => cd_da3 _ (hf _ hn)

end Sm

def grad (f : Scalar) (n : V 3) : V 3 := fun i => da3 i f n
def Div (X : V 3 → V 3) (n : V 3) := ∑ i, da3 i X n i
def lap (f : Scalar) : Scalar := Div (grad f)
def shifted (f : Scalar) (n) := lap f n + 2 * f n
def paneitz (f : Scalar) : Scalar := lap (shifted f)

/-- Twice tracefree Hessian. -/
def HH (f : Scalar) (n : V 3) : Mat 3 3 :=
  Matrix.of fun i j => 2 * (da3 i (grad f) n j + n j * grad f n i) - proj n i j * lap f n

def Tan (X : V 3 → V 3) := ∀ n ∈ sky, n ⬝ᵥ X n = 0

lemma tan_grad (f) : Tan (grad f) := fun _ hn => da3_tangent f hn

variable {X Y : V 3 → V 3} {A : V 3 → Mat 3 3}

lemma Sm.grad (hf : Sm f) : Sm (grad f) := by
  intro n hn; unfold Sphere.grad; smooth_at; exact hf.da _ _ hn

lemma Sm.div (h : Sm X) : Sm (Div X) := by
  intro n hn; unfold Div; smooth_at; exact h.da _ _ hn

lemma Sm.divQ (h : Sm A) : Sm (divQ A) := fun _ hn => cd_divQ (h _ hn)
lemma Sm.dd (h : Sm A) : Sm (dd A) := h.divQ.div

lemma Sm.lap (hf : Sm f) : Sm (lap f) := hf.grad.div

lemma Sm.shift (hf : Sm f) : Sm (shifted f) :=
  fun _ hn => (hf.lap _ hn).add (contDiffAt_const.mul (hf _ hn))

lemma Sm.paneitz (hf : Sm f) : Sm (paneitz f) := hf.shift.lap

lemma Sm.hh (hf : Sm f) : Sm (HH f) := by
  intro n hn
  have := hf.lap _ hn
  have := hf.grad _ hn
  unfold HH; smooth_at
  · exact hf.grad.da _ _ hn
  · exact cd_proj _

lemma smTT (h : Plane.TT ∞ A) : Sm A := h.cd

lemma grad_congr (hf : Sm f) (hg : Sm g) (h : EqOn f g sky) :
    EqOn (grad f) (grad g) sky := by
  intro n hn; funext i
  exact da3_congr hn (eventually_mem_nhdsWithin.mono h) (hf.df hn) (hg.df hn) i

lemma div_congr (hX : Sm X) (hY : Sm Y) (h : EqOn X Y sky) :
    EqOn (Div X) (Div Y) sky := by
  intro n hn; unfold Div
  simp_rw [da3_congr hn (eventually_mem_nhdsWithin.mono h) (hX.df hn) (hY.df hn)]

lemma lap_congr (hf : Sm f) (hg : Sm g) (h : EqOn f g sky) : EqOn (lap f) (lap g) sky :=
  div_congr hf.grad hg.grad (grad_congr hf hg h)

lemma M_Div (h : Sm X) (ht : Tan X) : M (Div X) = 0 := by
  rw [M_eq h.div.co, sph.prob, integral_smul_measure,
    sph.mp_incl.integral_comp sph.me_incl (Div X)]
  apply smul_eq_zero_of_right
  exact integral_div (fun _ hn => (h _ hn).of_le (by decide)) ht

lemma M_lap (h : Sm f) : M (lap f) = 0 := M_Div h.grad (tan_grad f)

lemma M_parts (h : Sm X) (ht : Tan X) (hf : Sm f) :
    M (fun n => f n * Div X n) = -M (fun n => grad f n ⬝ᵥ X n) := by
  let Y n := f n • X n
  have s : Sm Y := fun _ hn => (hf _ hn).smul (h _ hn)
  have t : Tan Y := fun _ hn => by simp [Y, dotProduct_smul, ht _ hn]
  rw [eq_neg_iff_add_eq_zero, ← M_add, ← M_Div s t]
  apply M_congr; intro n hn
  unfold Div Y
  tangent_deriv (along := da3) (disch := exact Sm.df (by assumption) hn)
  tensor_linear unfolding [grad]

lemma da_grad (hf : Sm f) (hn : n ∈ sky) (i j) :
    da3 i (grad f) n j = da3 i (da3 j f) n := by
  unfold grad
  tangent_deriv (along := da3) (disch := intros; exact hf.da _ |>.df hn)
  rfl

lemma da_grad_symm (hf : Sm f) (hn : n ∈ sky) (i j) :
    da3 i (grad f) n j + n j * grad f n i =
      da3 j (grad f) n i + n i * grad f n j := by
  rw [da_grad hf hn, da_grad hf hn]
  exact da3_comm ((hf _ hn).of_le (by decide)) i j

lemma curl_grad (hf : Sm f) (hn : n ∈ sky) : curlQ (grad f) n = 0 := by
  ext i j; exact sub_eq_zero.mpr (da_grad_symm hf hn i j)

lemma tt_HH (hf : Sm f) : Plane.TT ∞ (HH f) := by
  have sym (n) (hn : n ∈ sky) (i j) : HH f n i j = HH f n j i := by
    tensor_linear unfolding [HH] [da_grad_symm hf hn, proj_symm n]
  refine ⟨hf.hh, fun n hn => Matrix.IsSymm.ext (fun i j => sym n hn j i), ?_, ?_⟩
  · intro n hn
    change ∑ i, HH f n i i = 0
    tensor_linear unfolding [HH, lap, Div] [tan_grad f _ hn, proj_trace hn]
  · intro n hn; funext i
    trans ∑ j, HH f n j i * n j
    · tensor_linear [sym n hn]
    tensor_linear unfolding [HH]
      [tan_grad f _ hn, proj_tan hn, da3_tangent (grad f) hn]

/-- Derivative of an angular tensor inherits the symmetry. -/
lemma da_symm (ha : Plane.TT ∞ A) (hn : n ∈ sky) (i j k) :
    da3 i A n j k = da3 i A n k j := by
  have h : EqOn A (fun n => (A n)ᵀ) sky := fun _ hm => (ha.symm _ hm).eq.symm
  have d := (smTT ha).df hn
  nth_rw 1 [da3_congr hn (eventually_mem_nhdsWithin.mono h) d d.matrix_transpose]
  tangent_deriv (along := da3) (disch := assumption)
  rfl

lemma tan_da (h : Sm X) (ht : Tan X) (hn : n ∈ sky) (i) :
    n ⬝ᵥ da3 i X n = -X n i := by
  rw [eq_neg_iff_add_eq_zero]
  apply da3_congr_tan hn (f := fun n => n ⬝ᵥ X n) (g := fun _ => 0) ht i
    _ (HasTan.const ..)
  unfold da3
  tangent_deriv (disch := exact h.df hn)
  tensor_linear [proj_def n, ht n hn]

lemma div_HH (hf : Sm f) (hn : n ∈ sky) :
    divQ (HH f) n = grad (shifted f) n := by
  let X := grad f
  have lap_def : lap f = fun n => ∑ i, da3 i X n i := rfl
  have dX := hf.grad
  have D := dX.df hn
  have D' (i) := (dX.da i).df hn
  have dl (j) : da3 j (lap f) n = ∑ i, da3 j (da3 i X) n i := by
    rw [lap_def]
    tangent_deriv (along := da3) (disch := exact D')
    rfl
  funext j
  change ∑ i, da3 i (HH f) n i j = da3 j (shifted f) n
  simp_rw [fun i => da_symm (tt_HH hf) hn i i j]
  unfold HH shifted
  tangent_deriv (along := da3)
  · dsimp [X] at dl
    have tr : lap f n = ∑ i, da3 i (grad f) n i := rfl
    rw [show da3 j f n = grad f n j from rfl]
    tensor_linear [
      da3_proj n, proj_symm n, proj_tan hn, proj_trace hn, proj_def n,
      tan_da dX (tan_grad _) hn, da3_tangent (lap f) hn,
      da3_tangent (grad f) hn, da3_comm ((dX _ hn).of_le (by decide)), tr, dl]
  · exact D'
  · exact D
  · exact (cd_proj _).differentiableAt one_ne_zero
  · exact hf.lap.df hn
  · exact hf.df hn

lemma dd_HH (hf : Sm f) (hn : n ∈ sky) : dd (HH f) n = paneitz f n :=
  div_congr hf.hh.divQ hf.shift.grad (fun _ => div_HH hf) hn

lemma M_HH (hf : Sm f) (ha : Plane.TT ∞ A) :
    M (fun n => ∑ i, ∑ j, HH f n i j * A n i j) =
      -2 * M (fun n => grad f n ⬝ᵥ divQ A n) := by
  let X n := A n *ᵥ grad f n
  have h : Sm X := by
    intro n hn
    have := hf.grad n hn
    have := ha.cd n hn
    unfold X
    smooth_at
  have t : Tan X := by
    intro n hn
    unfold X
    tensor_linear [ha.tangent n hn, (ha.symm n hn).apply]
  rw [neg_mul, eq_neg_iff_add_eq_zero, ← M_smul, ← M_add]
  trans 2 * M (Div X)
  · rw [← M_smul]
    apply M_congr; intro n hn
    unfold Div X
    tangent_deriv (along := da3)
    · have tr : ∑ i, A n i i = 0 := ha.trace _ hn
      tensor_linear unfolding [HH, divQ] [ha.tangent n hn, tr, proj_def n]
    · exact (smTT ha).df hn
    · exact hf.grad.df hn
  rw [M_Div h t, mul_zero]

lemma M_dd (hf : Sm f) (ha : Plane.TT ∞ A) :
    M (fun n => f n * dd A n) =
      M (fun n => ∑ i, ∑ j, HH f n i j * A n i j) / 2 := by
  change M (fun n => f n * Div (divQ A) n) = _
  rw [M_HH hf ha, M_parts (smTT ha).divQ
    (fun _ hn => ha.div_tangent (by decide) hn) hf]
  ring

lemma M_paneitz (hf : Sm f) (hg : Sm g) :
    M (fun n => f n * paneitz g n) = M (fun n => g n * paneitz f n) := by
  have changeP {f g : Scalar} (h : Sm g) :
      M (fun n => f n * paneitz g n) = M (fun n => f n * dd (HH g) n) :=
    M_congr fun n hn => by rw [dd_HH h hn]
  rw [changeP hg, changeP hf, M_dd hf (tt_HH hg), M_dd hg (tt_HH hf)]
  congr 1
  apply M_congr
  intro n hn
  tensor_ring

/-! ## Low modes -/

/-- A positive affine function on the sky will shortly be used to build kernels. -/
def aff (s : ℝ) (b n : V 3) := s - b ⬝ᵥ n

lemma sm_aff (s b) : Sm (aff s b) := by
  intro n _
  unfold aff dotProduct
  smooth_at

lemma grad_aff (s b n) : grad (aff s b) n = -(proj n *ᵥ b) := by
  funext i; unfold grad aff
  tangent_deriv (along := da3)
  tensor_linear [proj_symm n]

lemma da_grad_aff (s b n i j) :
    da3 i (grad (aff s b)) n j =
      proj n i j * (b ⬝ᵥ n) + n j * (proj n *ᵥ b) i := by
  rw [show grad (aff s b) = _ from funext (grad_aff s b)]
  tangent_deriv (along := da3)
  · tensor_linear [da3_proj n, proj_symm n]
  · exact (cd_proj _).differentiableAt one_ne_zero

lemma lap_aff (s b) (hn : n ∈ sky) : lap (aff s b) n = 2 * (b ⬝ᵥ n) := by
  unfold lap Div
  simp_rw [da_grad_aff]
  tensor_linear [proj_trace hn, proj_tan hn]

lemma grad_aff_sq (s b) (hn : n ∈ sky) :
    grad (aff s b) n ⬝ᵥ grad (aff s b) n = b ⬝ᵥ b - (b ⬝ᵥ n) ^ 2 := by
  rw [grad_aff]
  tensor_linear [proj_mul hn, proj_symm n, proj_def n]

lemma hh_aff (s b) (hn : n ∈ sky) : HH (aff s b) n = 0 := by
  ext i j
  simp only [HH, Matrix.of_apply, Matrix.zero_apply, lap_aff s b hn,
    da_grad_aff, grad_aff, Pi.neg_apply]
  ring

lemma M_aff (s b) : M (aff s b) = s := by
  have h : 2 * M (aff s b) + M (lap (aff s b)) = M (fun _ => 2 * s) := by
    rw [← M_smul, ← M_add]; apply M_congr; intro n hn
    rw [lap_aff s b hn]; unfold aff; ring
  rw [M_const, M_lap (sm_aff s b)] at h; linarith

def ray (n : V 3) := tx 1 n

def mom (f : Scalar) : V 4 := fun i => M (fun n => ray n i * f n)

lemma mom_time (f) : mom f 0 = M f := by simp [mom, ray]
lemma mom_sp (f) (i) : sp (mom f) i = M (fun n => n i * f n) := by
  simp [sp, mom, ray]

lemma M_aff_mul (s b f) :
    M (fun n => aff s b n * f n) = s * M f - b ⬝ᵥ sp (mom f) := by
  simp only [dotProduct, mom_sp, ← M_smul, ← M_sum, ← M_sub]
  apply M_congr
  intro n _
  tensor_linear unfolding [aff]

lemma M_aff_zero (h : mom f = 0) (s b) : M (fun n => aff s b n * f n) = 0 := by
  rw [M_aff_mul, ← mom_time, h]; simp

lemma ray_aff (i) : ∃ s b, (fun n => ray n i) = aff s b := by
  induction i using Fin.cases with
  | zero => exact ⟨1, 0, by funext; simp [ray, aff]⟩
  | succ i => exact ⟨0, -Pi.single i 1, by funext; simp [ray, aff]⟩

lemma mom_dd (ha : Plane.TT ∞ A) : mom (dd A) = 0 := by
  funext i
  obtain ⟨s, b, h⟩ := ray_aff i
  change M (fun n => ray n i * dd A n) = 0
  simp_rw [congrFun h]
  rw [M_dd (sm_aff s b) ha]
  apply div_eq_zero_iff.mpr
  left
  rw [← M_const 0]
  apply M_congr
  intro n hn
  simp [hh_aff s b hn]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Sphere
