module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoRealAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoScalarAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.Disk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.TractorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Covariance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.RealFactor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyJetIntegral

/-!
# Lift of compatible forcing for the secular solver

First part of the construction for `RealTheory` (ADS Chapter Q,
secular response). Also collects general tools used in later steps,
including canonical extension through the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Response

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
# Tools for the secular response construction

Shifted linear combinations, bounded smooth families of fields
and canonical extension through the wall. We usually build operators
with these two features:

* Preserve linear combinations of two fields, one shifted in time
  (see `Blend`).
* On families with locally bounded jets, produce families with locally
  bounded jets (see `Good`). Our eventual norm estimates on
  periodic fields can all be obtained this way.
-/

section

open Matrix Set Filter RSec
open Collar (z border radius)
open scoped ContDiff Matrix.Norms.Elementwise Real ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Disk basics -/

section
variable (s : ℝ) (O : Mat 3 3) (x : V 4)

/-- Time shift. -/
def τ (s : ℝ) (x : V 4) := tx (x 0 + s) (sp x)

@[scoped simp] lemma time_τ : τ s x 0 = x 0 + s := rfl

@[scoped simp] lemma sp_τ : sp (τ s x) = sp x := by simp [τ]

@[scoped simp] lemma τ_zero : τ 0 x = x := by simp [τ]

lemma τ_add : τ s x = x + tx s 0 := by rw [τ, ← tx_sp x, ← tx_add]; simp

lemma sm_τ : ContDiff ℝ ∞ (τ s) := by
  rw [show τ s = _ from funext (τ_add s)]
  exact contDiff_id.add contDiff_const

@[scoped simp] lemma τ_mem : τ s x ∈ tube ↔ x ∈ tube := by simp [tube]

lemma τ_τ (t) : τ t (τ s x) = τ (s + t) x := by simp [τ, add_assoc]

@[scoped simp] lemma z_τ : z (τ s x) = z x := by
  change Collar.factor (sp (τ s x)) - 1 = _
  rw [sp_τ]
  rfl

@[scoped simp] lemma base_τ : baseB (τ s x) = baseB x := by
  have h : Collar.tail (τ s x) = Collar.tail x := sp_τ ..
  simp [baseB, FG.base, Collar.g, h]

lemma transform_one : Hyp.transform s 1 x = τ s x := by
  rw [Hyp.transform, one_mulVec]
  rfl

@[scoped simp] lemma time_transform : Hyp.transform s O x 0 = x 0 + s := rfl

@[scoped simp] lemma sp_transform : sp (Hyp.transform s O x) = O *ᵥ sp x :=
  Collar.tail_put ..

lemma transform_zero : Hyp.transform 0 O x = border O *ᵥ x := by
  conv_rhs => rw [← Collar.put_tail x, border, Collar.block_mulVec]
  simp [Hyp.transform]

lemma transform_linear : Hyp.transform s O x = border O *ᵥ x + tx s 0 := by
  rw [← transform_zero, ← τ_add, τ, time_transform, sp_transform, add_zero]
  rfl

lemma tube_iff : x ∈ tube ↔ 0 ≤ z x := by
  have h : 0 ≤ Collar.tail x ⬝ᵥ Collar.tail x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [z, Collar.factor, sub_nonneg, le_div_iff₀ (by positivity), one_mul]
  change Collar.tail x ⬝ᵥ Collar.tail x ≤ 1 ↔ _
  constructor <;> intro a <;> linarith

end

/-! ## Bounded smooth families

We use `Nice` in flat space a lot; here are some convenient rules.
-/

variable {ι E F : Type}

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth family with locally uniformly bounded jets up through order n. -/
abbrev Good (n : ℕ) (f : ι → V 4 → E) :=
  Nice (flat 4) n f univ

namespace Good

variable {n : ℕ} {f : ι → V 4 → E}

lemma sm (h : Good n f) (i : ι) : ContDiff ℝ ∞ (f i) :=
  cm_flat_iff.mp (fun _ => h.cmAt i _ trivial)

lemma fixed {f : V 4 → E} (h : ContDiff ℝ ∞ f) : Good n (fun _ : ι => f) :=
  (cm_flat_iff.mpr h).jetBound nat_le_infty

lemma one {f : V 4 → E} (h : ContDiff ℝ ∞ f) (n : ℕ) :
    Good n (fun _ : Unit => f) :=
  fixed h

lemma const (c : E) : Good n (fun (_ : ι) _ => c) :=
  JetBound.const nat_le_infty c

lemma pre (h : Good n f) {k : V 4 → V 4} (hk : ContDiff ℝ ∞ k) :
    Good n (fun i x => f i (k x)) :=
  h.comp_cd (cd_flat_iff.mpr hk) (mapsTo_univ ..)

lemma D (h : Good (n+1) f) (j) : Good n (fun i => Cal.D j (f i)) :=
  h.pd j

variable {α β : Type} [Fintype α] [Fintype β]

lemma sum {f : ι → V 4 → α → E} (h : ∀ a, Good n (fun i x => f i x a)) :
    Good n (fun i x => ∑ a, f i x a) :=
  JetBound.sum nat_le_infty (fun a _ => h a)

lemma pi {f : ι → V 4 → α → E} (h : ∀ a, Good n (fun i x => f i x a)) :
    Good n f :=
  JetBound.pi nat_le_infty h

lemma mat {f : ι → V 4 → Matrix α β E}
    (h : ∀ a b, Good n (fun i x => f i x a b)) :
    Good n f :=
  JetBound.matrix nat_le_infty h

end Good
end

/-! ## Shifted linear combinations -/

/-- One test for equivariance and linearity. -/
structure Test where
  s : ℝ
  c : ℂ
  d : ℂ

variable {p : Test}

/-- Relation among three fields, to be preserved by the operator in question. -/
def Blend [AddCommGroup E] [Module ℂ E] (p : Test) (f g h : V 4 → E) : Prop :=
  ∀ x, h x = p.c • f (τ p.s x) + p.d • g x

namespace Blend

section
variable [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {f g h f' g' h' : V 4 → E}

lemma zero : Blend p (0 : V 4 → E) 0 0 := fun _ => by simp

lemma add (a : Blend p f g h) (b : Blend p f' g' h') :
    Blend p (fun x => f x + f' x) (fun x => g x + g' x) (fun x => h x + h' x) :=
  fun x => by dsimp only; rw [a x, b x, smul_add, smul_add, add_add_add_comm]

lemma sub (a : Blend p f g h) (b : Blend p f' g' h') :
    Blend p (fun x => f x - f' x) (fun x => g x - g' x) (fun x => h x - h' x) := by
  intro x
  dsimp only
  rw [a x, b x, smul_sub, smul_sub]
  abel

lemma smul {R : Type} [DistribSMul R E] [SMulCommClass R ℂ E]
    (a : Blend p f g h) {k : V 4 → R} (hk : ∀ x, k (τ p.s x) = k x) :
    Blend p (fun x => k x • f x) (fun x => k x • g x) (fun x => k x • h x) := by
  intro x
  dsimp only
  rw [a x, smul_add, smul_comm, smul_comm _ p.d, hk]

lemma smul_const (a : Blend p f g h) (c : ℂ) :
    Blend p (fun x => c • f x) (fun x => c • g x) (fun x => c • h x) :=
  a.smul (fun _ => rfl)

lemma prod {u v w : V 4 → F} (a : Blend p f g h) (b : Blend p u v w) :
    Blend p (fun x => (f x, u x)) (fun x => (g x, v x)) (fun x => (h x, w x)) :=
  fun x => Prod.ext (a x) (b x)

variable {α β : Type}

lemma pi {f g h : V 4 → α → E}
    (a : ∀ i, Blend p (fun x => f x i) (fun x => g x i) (fun x => h x i)) :
    Blend p f g h :=
  fun x => funext fun i => a i x

lemma ap {f g h : V 4 → α → E} (a : Blend p f g h) (i) :
    Blend p (fun x => f x i) (fun x => g x i) (fun x => h x i) :=
  fun x => congrFun (a x) i

lemma mat {f g h : V 4 → Matrix α β E}
    (a : ∀ i j, Blend p (fun x => f x i j) (fun x => g x i j) (fun x => h x i j)) :
    Blend p f g h :=
  fun x => Matrix.ext fun i j => a i j x

lemma elem {f g h : V 4 → Matrix α β E} (a : Blend p f g h) (i j) :
    Blend p (fun x => f x i j) (fun x => g x i j) (fun x => h x i j) :=
  fun x => Matrix.ext_iff.mpr (a x) i j

lemma sum [Fintype α] {f g h : V 4 → α → E}
    (a : ∀ i, Blend p (fun x => f x i) (fun x => g x i) (fun x => h x i)) :
    Blend p (fun x => ∑ i, f x i) (fun x => ∑ i, g x i) (fun x => ∑ i, h x i) := by
  intro x
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => a i x

end

lemma D [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E]
    {f g h : V 4 → E} (a : Blend p f g h)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i) :
    Blend p (Cal.D i f) (Cal.D i g) (Cal.D i h) := by
  intro x
  have F : DifferentiableAt ℝ (fun y => f (τ p.s y)) x :=
    (hf.comp (sm_τ _)).differentiable (by simp) x
  have G := hg.differentiable (by simp) x
  have e : h = p.c • (fun x => f (τ p.s x)) + p.d • g := funext a
  rw [Cal.D_real, Cal.D_real, Cal.D_real, e,
    fderiv_add (F.const_smul _) (G.const_smul _), fderiv_const_smul F, fderiv_const_smul G]
  simp only [τ_add, fderiv_comp_add_right]
  rfl

end Blend

/-! ## Canonical smooth extension

Seeley in cylinder coordinates, also used in building the chiral
sources on the cylinder.
-/

local notation "σ" => ESU.stereo

lemma σ_time (p : ESU) : σ p 0 = p.1 := by rw [ESU.stereo_apply]; rfl

lemma unstereo_time (x : V 4) : ((σ).symm x).1 = x 0 := by rw [ESU.stereo_symm]

lemma unstereo_τ (s) (x : V 4) : (σ).symm (τ s x) = ESU.shift s ((σ).symm x) := by
  have h : space (τ s x) = space x := sp_τ ..
  rw [ESU.shift, ESU.stereo_symm, ESU.stereo_symm, time_τ, h]

lemma unstereo_cd : Cd (flat 4) ESU ∞ (σ).symm :=
  fun _ => ESU.isChart_stereo.symm_cdAt (by rw [ESU.stereo_target]; trivial)

section
variable [AddCommGroup E] [Module ℝ E]

def extend (f : V 4 → E) : ESU → E := halfExt (f ∘ σ)

def coat (f : V 4 → E) : V 4 → E := extend f ∘ (σ).symm

lemma coat_add (f g : V 4 → E) : coat (f+g) = coat f + coat g :=
  funext fun _ => congrFun (halfExt_linear.map_add (f ∘ σ) (g ∘ σ)) _

lemma coat_map [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (f : V 4 → E) :
    coat (L ∘ f) = L ∘ coat f :=
  funext fun _ => halfExt_map_slice (f := f ∘ σ) (fun _ => L)

lemma coat_smul [Module ℂ E] [IsScalarTower ℝ ℂ E] (c : ℂ) (f : V 4 → E) :
    coat (c • f) = c • coat f :=
  coat_map ((LinearMap.lsmul ℂ E c).restrictScalars ℝ) f

end

lemma σ_shift (s) (p : ESU) : σ (ESU.shift s p) = τ s (σ p) := by
  funext i
  cases i using Fin.cases
  · rw [σ_time, time_τ, σ_time]; rfl
  · rename_i i
    change sp (σ (ESU.shift s p)) i = sp (τ s (σ p)) i
    rw [sp_τ, ESU.stereo_apply, ESU.stereo_apply]
    simp only [sp, vecT_succ]
    rfl

lemma extend_shift [AddCommGroup E] [Module ℝ E] (s) (f : V 4 → E) :
    extend (f ∘ τ s) = extend f ∘ ESU.shift s := by
  have a : (f ∘ τ s) ∘ σ = (f ∘ σ) ∘ ESU.shift s := funext fun _ => congrArg f (σ_shift ..).symm
  rw [extend, a]
  rfl

lemma coat_shift [AddCommGroup E] [Module ℝ E] (s) (f : V 4 → E) :
    coat (f ∘ τ s) = coat f ∘ τ s := by
  funext x
  simp [coat, extend_shift]
  rw [unstereo_τ]

private def scan (x : V 4) (u : ℝ) : V 4 :=
  σ (x 0, S3.latitude (S3.foot ((σ).symm x).2) u)

private def scale (u : ℝ) : ℝ :=
  (1 + Real.cos (Real.arccos u))⁻¹ * Real.sin (Real.arccos u)

private lemma scan_sp (x : V 4) (u : ℝ) :
    sp (scan x u) = scale u • (S3.foot ((σ).symm x).2).1 := by
  rw [scan, ESU.stereo_apply]
  change space _ = _
  rw [space_vecT, sph.stereo_apply, sph.proj]
  let q := S3.latitude (S3.foot ((σ).symm x).2) u
  change (1 + 1 * Real.cos (Real.arccos u))⁻¹ • S3.xyz q = _
  rw [scale, one_mul, mul_smul]
  rw [show S3.xyz q = _ from S3.xyz_polar ..]

section
variable [Hyp.RealAPI]

private lemma scan_formula {x} (hx : z x < 0) (u) :
    scan x u = tx (x 0) ((scale u / scale (z x)) • sp x) := by
  have a : scan x (z x) = x := by
    rw [scan, ← TT.z_unstereo, ESU.z, S3.latitude_foot]
    rw [show (x 0, ((σ).symm x).2) = (σ).symm x from Prod.ext (unstereo_time _).symm rfl]
    exact TT.stereo_inv x
  have b := scan_sp x (z x)
  rw [a] at b
  have c : scale (z x) ≠ 0 := by
    intro e
    rw [e, zero_smul] at b
    exact hx.not_ge ((tube_iff x).mp (show sp x ∈ disk from by rw [b]; simp [disk]))
  conv_lhs => rw [← tx_sp (scan x u), scan_sp]
  rw [b, smul_smul, div_mul_cancel₀ _ c]
  congr 1

lemma unstereo_mem (x) : (σ).symm x ∈ ESU.half ↔ x ∈ tube := by
  rw [TT.mem_half_unstereo, tube_iff]

lemma stereo_mem : MapsTo σ ESU.half tube := by
  intro q h
  rwa [← unstereo_mem, (σ).left_inv (TT.stereo_mem h)]

section
variable [AddCommGroup E] [Module ℝ E] {f g : V 4 → E}

lemma extend_congr (h : EqOn f g tube) : extend f = extend g :=
  halfExt_congr (fun _ hx => h (stereo_mem hx))

lemma coat_congr (h : EqOn f g tube) : coat f = coat g :=
  funext fun _ => congrFun (extend_congr h) _

lemma coat_eq (f : V 4 → E) : EqOn (coat f) f tube := by
  intro x hx
  rw [coat, Function.comp_apply, extend, halfExt_half ((unstereo_mem _).mpr hx),
    Function.comp_apply, TT.stereo_inv]

private lemma coat_scan (f : V 4 → E) (x) : coat f x = Seeley.line (f ∘ scan x) (z x) := by
  rw [coat, Function.comp_apply, extend, halfExt, TT.z_unstereo, unstereo_time]
  rfl

lemma coat_transform [Hyp.API] {O : Mat 3 3} (hO : Oᵀ * O = 1)
    (s) (f : V 4 → E) :
    coat (f ∘ Hyp.transform s O) = coat f ∘ Hyp.transform s O := by
  funext x
  have zt := Hyp.z_transform hO s x
  rw [Function.comp_apply]
  rcases le_or_gt 0 (z x) with h|h
  · rw [coat_eq _ ((tube_iff x).mpr h), coat_eq _ ((tube_iff _).mpr (zt.symm ▸ h))]
    rfl
  rw [coat_scan, coat_scan, zt]
  apply Seeley.line_congr
  intro u _
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, scan_formula h,
    scan_formula (show z (Hyp.transform s O x) < 0 from zt.trans_lt h),
    sp_transform, zt, time_transform, ← mulVec_smul]
  rw [Hyp.transform]
  have a (t : ℝ) (v : V 3) : Collar.tail (tx t v) = v := Collar.tail_put ..
  rw [a]
  rfl

end

lemma coat_far [AddCommGroup E] [Module ℝ E] (f : V 4 → E)
    {x} (hx : z x < -(1/8)) : coat f x = 0 :=
  halfExt_far ((TT.z_unstereo x).trans_lt hx)

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω} {n : ℕ}
  {f : ι → V 4 → E}

lemma stereo_jets (h : JetBound (flat 4) k n f tube) :
    JetBound ESU k n (fun i => f i ∘ σ) ESU.half := by
  refine h.comp ?_ stereo_mem
  intro x hx
  filter_upwards [(σ).open_source.mem_nhds (TT.stereo_mem hx)]
    using fun _ => ESU.isChart_stereo.cdAt

omit [Hyp.RealAPI] in
lemma unstereo_good {g : ι → ESU → E} (h : Nice ESU n g univ) :
    Good n (fun i => g i ∘ (σ).symm) :=
  h.comp_cd unstereo_cd (mapsTo_univ ..)

variable [HalfTheory]

lemma extend_good (h : Good n f) : Nice ESU n (fun i => extend (f i)) univ :=
  (stereo_jets (h.mono (subset_univ _))).halfExt le_rfl

lemma coat_good (h : Good n f) : Good n (fun i => coat (f i)) :=
  unstereo_good (extend_good h)

lemma extend_sm {f : V 4 → E}
    (h : ∀ x ∈ tube, ContDiffAt ℝ ∞ f x) : Cm ESU ∞ (extend f) := by
  refine cm_halfExt le_rfl ?_
  intro y hy
  have a : CmAt ESU ∞ (f ∘ σ) y :=
    (cmAt_flat_iff.mpr (h _ (stereo_mem hy))).comp y
      (ESU.isChart_stereo.cdAt (TT.stereo_mem hy))
  exact a.cmWithinAt

lemma coat_sm {f : V 4 → E}
    (h : ∀ x ∈ tube, ContDiffAt ℝ ∞ f x) : ContDiff ℝ ∞ (coat f) :=
  cm_flat_iff.mp ((extend_sm h).comp unstereo_cd)

lemma coat_niceN (h : ∀ i x, x ∈ tube → ContDiffAt ℝ ∞ (f i) x)
    (hb : NiceN (flat 4) n f tube) : Good n (fun i => coat (f i)) := by
  apply unstereo_good
  exact ⟨nat_le_infty, fun i _ _ => .of_forall (extend_sm (h i)),
    ((stereo_jets hb).halfExt nat_le_infty).bdd⟩

end

end

/-! ## Turning `Good` results into estimates -/

/-- A periodic field vanishing at large spatial radius. -/
structure Short [Zero E] (f : V 4 → E) : Prop where
  per : shiftT (2*π) f = f
  far : ∀ x, 3 < rad (sp x) → f x = 0

lemma far_z {x} (hx : 3 < rad (sp x)) : z x < -(1/8) := by
  have hr := rad_sq (sp x)
  rw [z, Collar.factor, sub_lt_iff_lt_add]
  change 2 / (1 + sp x ⬝ᵥ sp x) < _
  rw [← hr, div_lt_iff₀ (by positivity)]
  have e := mul_self_lt_mul_self (by norm_num) hx
  linarith

lemma coat_short [Hyp.RealAPI] [AddCommGroup E] [Module ℝ E]
    {f : V 4 → E} (h : EqOn (shiftT (2*π) f) f tube) : Short (coat f) where
  per := (coat_shift _ _).symm.trans (coat_congr h)
  far _ hx := coat_far _ (far_z hx)

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : V 4 → E}

private abbrev month := Icc 0 (0 + 2 * π)
private abbrev testSet :=
  (fun p : ℝ × V 3 => tx p.1 p.2) '' (month ×ˢ {v | rad v ≤ 3})

private lemma global_of_short (h : Short f) {C : ℝ} (hC : 0 ≤ C) {n : ℕ}
    (hb : ∀ x ∈ testSet, jnorm n f x ≤ C) (x) : jnorm n f x ≤ C := by
  have p (y) : jnorm n f (τ (2*π) y) = jnorm n f y := by
    rw [τ_add, ← jnorm_comp_add_right, ← shiftT_eq, h.per]
  rcases le_or_gt (rad (sp x)) 3 with hsmall|hlarge
  · have e : Function.Periodic (fun t => jnorm n f (tx t (sp x))) (2*π) := by
      intro t
      simpa [τ] using p (tx t (sp x))
    obtain ⟨t, ht, he⟩ := e.exists_mem_Ico (by positivity) (x 0) 0
    rw [tx_sp] at he
    rw [he]
    exact hb _ ⟨(t,sp x), ⟨⟨ht.1,ht.2.le⟩,hsmall⟩, rfl⟩
  · have e : f =ᶠ[nhds x] (fun _ => 0) := by
      filter_upwards [(continuous_rad.comp continuous_sp).continuousAt
        (lt_mem_nhds hlarge)] using h.far
    rwa [jnorm_congr e, jnorm_const, norm_zero]

private lemma eNorm_repeat {w : ESU → E} {n : ℕ}
    (hw : ∀ x ∈ ESU.half, CmAt ESU n w x)
    (h : EqOn (w ∘ ESU.shift (2*π)) w ESU.half)
    (x) (hx : x ∈ ESU.half) :
    ∃ y ∈ iSlab month, eNorm n w x = eNorm n w y := by
  have ch : ContinuousOn (eNorm n w) ESU.half := fun x hx =>
    ((hw x hx).continuousAt_frNorm ESU.isDFrame).continuousWithinAt
  have shift_cont : Continuous (ESU.shift (2*π)) :=
    (continuous_fst.add continuous_const).prodMk continuous_snd
  have hp : EqOn (fun x => eNorm n w (ESU.shift (2*π) x)) (eNorm n w) ESU.phys := by
    intro x hx
    dsimp only
    rw [← eNorm_shift]
    apply frNorm_congr
    have hz : 0 < ESU.z x := hx
    filter_upwards [(ESU.cm_z (k := 1)).continuous.continuousAt (lt_mem_nhds hz)] with y hy
    exact h (show 0 ≤ ESU.z y from le_of_lt hy)
  have p : EqOn (fun x => eNorm n w (ESU.shift (2*π) x)) (eNorm n w) ESU.half :=
    hp.of_subset_closure (ch.comp shift_cont.continuousOn (fun _ hy => hy)) ch
      (fun x hy => show 0 ≤ ESU.z x from le_of_lt hy) SlabLaw.closure_phys.ge
  have t : Function.Periodic (fun t => eNorm n w (t, x.2)) (2*π) :=
    fun s => p (show (s, x.2) ∈ ESU.half from hx)
  obtain ⟨s, hs, e⟩ := t.exists_mem_Ico (by positivity) x.1 0
  exact ⟨(s, x.2), ⟨⟨hs.1,hs.2.le⟩, hx⟩, e⟩

private lemma eNorm_sup {w : ESU → E} {n : ℕ}
    (hw : ∀ x ∈ ESU.half, CmAt ESU n w x)
    (h : EqOn (w ∘ ESU.shift (2*π)) w ESU.half)
    (x) (hx : x ∈ ESU.half) :
    eNorm n w x ≤ eSup n w ESU.half := by
  refine frNorm_le_frSup ?_ hx
  apply (ESU.isDFrame.bddAbove_frNorm
    (SlabLaw.compact_half (I := month) isCompact_Icc) (fun _ hz => hw _ hz.2)).mono
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨y, hy, e⟩ := eNorm_repeat hw h z hz
  exact ⟨y, hy, e.symm⟩

private lemma bNorm_sup {w : cyl → E} {n : ℕ}
    (hw : Cm cyl n w) (h : wallShift (2*π) w = w)
    (x) : bNorm n w x ≤ bSup n w univ := by
  refine frNorm_le_frSup ?_ (mem_univ _)
  apply (BCyl.isDFrame.bddAbove_frNorm
    (show IsCompact (month ×ˢ (univ : Set S2)) from isCompact_Icc.prod isCompact_univ)
    (fun x _ => hw x)).mono
  rintro _ ⟨⟨s,v⟩, -, rfl⟩
  have p : Function.Periodic (fun t => bNorm n w (t, v)) (2*π) := fun t =>
    (bNorm_shift (2*π) n w (t,v)).symm.trans (congrArg (fun f => bNorm n f (t,v)) h)
  obtain ⟨t, ht, e⟩ := p.exists_mem_Ico (by positivity) s 0
  exact ⟨(t,v), ⟨⟨ht.1,ht.2.le⟩, trivial⟩, e.symm⟩

end

/-- To estimate an output in terms of a cost of an input, use
the family of all inputs scaled down by arbitrary positive divisors
greater than the cost. -/
structure Sample (P : ι → Prop) (cost : ι → ℝ) where
  x : ι
  ok : P x
  r : ℝ
  pos : 0 < r
  gt : cost x < r

namespace Sample
open SmoothBranching.Extensions

variable {P : ι → Prop} {cost : ι → ℝ} {n : ℕ}

private lemma descale {A : ι → ℝ} {C : ℝ}
    (nonneg : ∀ i, 0 ≤ cost i) (pos : 0 < C)
    (h : ∀ i : Sample P cost, A i.x ≤ i.r * C) :
    ∀ x, P x → A x ≤ C * cost x := by
  intro x hx
  rw [mul_comm, ← div_le_iff₀ pos]
  exact le_of_forall_gt_imp_ge_of_dense fun r hr =>
    (div_le_iff₀ pos).mpr (h ⟨x, hx, r, (nonneg _).trans_lt hr, hr⟩)

private lemma scaled (i : Sample P cost) {a : ℝ} (ha : a ≤ cost i.x) :
    ‖i.r⁻¹‖ * a ≤ 1 := by
  rw [norm_inv, Real.norm_of_nonneg i.pos.le, inv_mul_le_iff₀ i.pos, mul_one]
  exact ha.trans i.gt.le

abbrev Force (n : ℕ) := Sample TCompatible (TNorm n)
abbrev Weyl (n : ℕ) := Sample Free (fun w => eSup n w ESU.half)
abbrev Wall (n : ℕ) := Sample Drive (fun w => bSup n w univ)

lemma force_good [HalfTheory] [Hyp.RealAPI] (n : ℕ) :
    Good n (fun i : Force n => coat (i.r⁻¹ • i.x)) := by
  have sm (i : Force n) x (hx : x ∈ tube) :
      ContDiffAt ℝ ∞ (i.r⁻¹ • i.x) x :=
    (i.ok.smooth x hx).const_smul i.r⁻¹
  refine coat_niceN sm (JetBound.flat_iff.mpr ⟨le_rfl,
    fun i x hx => ((sm i x hx).of_le nat_le_infty).eventually (by simp),
    fun _ _ => ⟨1, ?_⟩⟩)
  filter_upwards [self_mem_nhdsWithin] with x hx i
  rw [jnorm_const_smul _ ((i.ok.smooth x hx).of_le nat_le_infty)]
  exact i.scaled (i.ok.jnorm_le_TNorm n x hx)

lemma wall_nice (n : ℕ) : Nice cyl n (fun i : Wall n => i.r⁻¹ • i.x) univ :=
  JetBound.of_frNorm nat_le_infty BCyl.isDFrame
    (fun i _ _ => .of_forall fun x => cmAt_const.smul (b := fun _ => i.r⁻¹) (i.ok.smooth x))
    (fun _ _ => ⟨1, .of_forall fun x i =>
      (BCyl.isDFrame.frNorm_const_smul ((i.ok.smooth x).of_le nat_le_infty) _).trans_le
        (i.scaled (bNorm_sup (i.ok.smooth.of_le nat_le_infty) i.ok.per x))⟩)

lemma weyl_good [HalfTheory] (n : ℕ) :
    Good n (fun i : Weyl n => coat (asDisk (i.r⁻¹ • i.x))) := by
  have e (w : TWeyl) : extend (asDisk w) = halfExt w :=
    halfExt_congr fun _ hx => congrArg w ((σ).left_inv (TT.stereo_mem hx))
  simp only [coat, e]
  refine unstereo_good (jetBound_halfExt nat_le_infty le_rfl
    (fun i _ hx => cmAt_const.smul (b := fun _ => i.r⁻¹) (i.ok.smooth _ hx)) ?_)
  refine fun _ _ => ⟨1, fun i => dSup_iff.mpr (fun x hx => ?_)⟩
  have h (y) (hy : y ∈ ESU.half) : CmAt ESU n i.x y :=
    (i.ok.smooth y hy).of_le nat_le_infty
  exact (ESU.isDFrame.frNorm_const_smul (h x hx.2) _).trans_le
    (i.scaled (eNorm_sup h (fun x => i.ok.per x) x hx.2))

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma bound {out : ι → V 4 → E}
    (good : Good n (fun i : Sample P cost => i.r⁻¹ • out i.x))
    (nonneg : ∀ x, 0 ≤ cost x)
    (short : ∀ x, P x → Short (out x)) :
    ∃ C > 0, ∀ x, P x → ∀ y, jnorm n (out x) y ≤ C * cost x := by
  have k : IsCompact testSet :=
    (isCompact_Icc.prod (isCompact_rad_le _)).image (continuous_fst.tx continuous_snd)
  obtain ⟨B, hB⟩ := (good.mono (subset_univ _)).compact_jnorm k
  let C := max B 1
  have pos : 0 < C := zero_lt_one.trans_le (le_max_right ..)
  refine ⟨C, pos, fun x hx => global_of_short (short x hx) (mul_nonneg pos.le (nonneg x)) ?_⟩
  intro y hy
  refine descale (A := fun z => jnorm n (out z) y) nonneg pos ?_ x hx
  intro i
  have h := jnorm_const_smul (x := y) i.r
    ((good.sm i).of_le (m := (n : ℕ∞ω)) nat_le_infty).contDiffAt
  rw [smul_inv_smul₀ i.pos.ne', Real.norm_of_nonneg i.pos.le] at h
  exact h.trans_le (mul_le_mul_of_nonneg_left
    ((hB y hy i).trans (le_max_left ..)) i.pos.le)

lemma bound_eSup {out : ι → TWeyl}
    (nice : Nice ESU n (fun i : Sample P cost => i.r⁻¹ • out i.x) ESU.half)
    (nonneg : ∀ x, 0 ≤ cost x)
    (free : ∀ x, P x → Free (out x)) :
    ∃ C > 0, ∀ x, P x → eSup n (out x) ESU.half ≤ C * cost x := by
  have k := SlabLaw.compact_half (I := month) isCompact_Icc
  obtain ⟨B, hB⟩ := (nice.mono (fun _ h => h.2)).compact_frNorm ESU.isDFrame k
  let C := max B 1
  have pos : 0 < C := zero_lt_one.trans_le (le_max_right ..)
  refine ⟨C, pos, fun x hx => frSup_le (mul_nonneg pos.le (nonneg x)) ?_⟩
  intro y hy
  obtain ⟨z, hz, e⟩ := eNorm_repeat (n := n)
    (fun _ h => ((free x hx).smooth _ h).of_le nat_le_infty)
    (fun y => (free x hx).per y) y hy
  refine e.trans_le (descale (A := fun x => eNorm n (out x) z) nonneg pos ?_ x hx)
  intro i
  have h := ESU.isDFrame.frNorm_const_smul
    (((free i.x i.ok).smooth z hz.2).of_le (nat_le_infty (n := n))) i.r⁻¹
  rw [norm_inv, Real.norm_of_nonneg i.pos.le] at h
  exact (inv_mul_le_iff₀ i.pos).mp (h.symm.trans_le ((hB z hz i).trans (le_max_left ..)))

end Sample

/-! ## Pointwise operations -/

/-- A family of linear maps smooth on constant sections
sends good families to good families. -/
lemma nice_linear [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {f : ι → V 4 → E} {s : Set (V 4)} (h : Nice (flat 4) n f s)
    {L : V 4 → E → F} (hl : ∀ x, IsLinearMap ℝ (L x))
    (hs : ∀ v, Nice (flat 4) n (fun (_ : ι) x => L x v) s) :
    Nice (flat 4) n (fun i x => L x (f i x)) s := by
  let b := Module.finBasis ℝ E
  have e : (fun i x => L x (f i x)) =
      fun i x => ∑ j, b.coord j (f i x) • L x (b j) := by
    funext i x
    let M := (hl x).mk' _
    change M _ = ∑ j, _ • M (b j)
    simp_rw [← map_smul, ← map_sum]
    exact congrArg M (b.sum_repr _).symm
  rw [e]
  exact JetBound.sum nat_le_infty fun j _ =>
    (h.clm (b.coord j).toContinuousLinearMap).smul (hs (b j))

lemma Good.linear [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {f : ι → V 4 → E} (h : Good n f)
    {L : V 4 → E → F} (hl : ∀ x, IsLinearMap ℝ (L x))
    (hs : ∀ v, ContDiff ℝ ∞ (fun x => L x v)) :
    Good n (fun i x => L x (f i x)) :=
  nice_linear h hl (fun v => Good.fixed (hs v))

/-! ## Coordinate matrix helpers

`pullM` applies a change of basis to covariant matrices.
`cc` conjugates entries. -/

section
variable {α : Type}

/-- Complex conjugation on square matrices, without transposing. -/
noncomputable def cc (A : Matrix α α ℂ) : Matrix α α ℂ := A.map (starRingEnd ℂ)

lemma cc_star {A : Matrix α α ℂ} (h : A.IsSymm) : cc A = star A :=
  Matrix.ext fun i j => congrArg star (h.apply j i)

lemma cc_cc (A : Matrix α α ℂ) : cc (cc A) = A :=
  Matrix.ext fun _ _ => star_star _

lemma cc_symm {A : Matrix α α ℂ} (h : A.IsSymm) : (cc A).IsSymm :=
  Matrix.ext fun i j => congrArg star (h.apply i j)

lemma cc_add (A B : Matrix α α ℂ) : cc (A+B) = cc A + cc B :=
  Matrix.ext fun _ _ => star_add _ _

lemma cc_smul (c : ℂ) (A : Matrix α α ℂ) : cc (c • A) = star c • cc A :=
  Matrix.ext fun _ _ => map_mul (starRingEnd ℂ) _ _

lemma cc_real (R : Matrix α α ℝ) : cc (R.map Complex.ofReal) = R.map Complex.ofReal :=
  Matrix.ext fun _ _ => Complex.conj_ofReal _

lemma cc_transpose (A : Matrix α α ℂ) : cc Aᵀ = (cc A)ᵀ := rfl

noncomputable def ccL : Matrix α α ℂ →ₗ[ℝ] Matrix α α ℂ where
  toFun := cc
  map_add' := cc_add
  map_smul' s A := Matrix.ext fun _ _ => by simp [cc]

variable [Fintype α]

lemma cc_mul (A B : Matrix α α ℂ) : cc (A*B) = cc A * cc B :=
  Matrix.map_mul ..

noncomputable def pullM (R : Matrix α α ℝ) (A : Matrix α α ℂ) : Matrix α α ℂ :=
  (R.map Complex.ofReal)ᵀ * A * R.map Complex.ofReal

lemma pullM_add (R : Matrix α α ℝ) (A B : Matrix α α ℂ) :
    pullM R (A+B) = pullM R A + pullM R B := by
  simp [pullM, mul_add, add_mul]

lemma pullM_smul (R : Matrix α α ℝ) (c : ℂ) (A : Matrix α α ℂ) :
    pullM R (c • A) = c • pullM R A := by simp [pullM]

noncomputable def pullML (R : Matrix α α ℝ) : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ where
  toFun := pullM R
  map_add' := pullM_add R
  map_smul' := pullM_smul R

lemma pullM_transpose (R : Matrix α α ℝ) (A : Matrix α α ℂ) :
    pullM R Aᵀ = (pullM R A)ᵀ := by simp [pullM, mul_assoc]

lemma pullM_symm (R : Matrix α α ℝ) {A : Matrix α α ℂ} (h : A.IsSymm) :
    (pullM R A).IsSymm := by rw [Matrix.IsSymm, ← pullM_transpose, h.eq]

lemma pullM_cc (R : Matrix α α ℝ) (A : Matrix α α ℂ) :
    pullM R (cc A) = cc (pullM R A) := by
  simp [pullM, cc_mul, cc_transpose, cc_real]

lemma pullM_one [DecidableEq α] (A : Matrix α α ℂ) : pullM 1 A = A := by
  simp [pullM, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]

lemma pullM_pullM (R S : Matrix α α ℝ) (A : Matrix α α ℂ) :
    pullM R (pullM S A) = pullM (S * R) A := by
  have e : (S * R).map Complex.ofReal = S.map Complex.ofReal * R.map Complex.ofReal := by
    change (S * R).map (algebraMap ℝ ℂ) = _
    exact Matrix.map_mul
  simp [pullM, e, mul_assoc]

end

end

/-!
# A compatible time-affine lift of sources

For the secular solve we want an aperiodic source whose backward
period difference divided by 2π is a given periodic source G.
The simple choice tG needs a compatibility correction. We get
it from the local tractor divergence primitive; the input current
is just an ordinary antiderivative in a spatial coordinate.

This construction respects linear combinations and a suitable
time shift law. In implementing the law we need to keep track
of ambient rotations in tractor space.
-/

open Matrix Set Filter RSec
open Collar (z border radius)
open scoped ContDiff Matrix.Norms.Elementwise Real ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open Tractor
open Hyp (V6 M6)

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma sm_iff {f : V 4 → E} : ContDiff ℝ ∞ f ↔ ∀ x, Cal.nice f x :=
  ⟨fun h _ => Cal.nice_real.mpr (.of_contDiff h),
   fun h => contDiff_iff_contDiffAt.mpr fun x => (Cal.nice_real.mp (h x)).contDiffAt⟩

lemma smV_iff {α : Type} [Fintype α] {f : V 4 → α → E} :
    ContDiff ℝ ∞ f ↔ ∀ x, Cal.niceV f x := by
  simp only [sm_iff, Cal.niceV_real, Cal.nice_real]

lemma smM_iff {α β : Type} [Fintype α] [Fintype β] {f : V 4 → Matrix α β E} :
    ContDiff ℝ ∞ f ↔ ∀ x, Cal.niceM f x := by
  simp only [sm_iff, Cal.niceM_real, Cal.nice_real]

lemma D_clm (L : E →L[ℝ] F) {f : V 4 → E} (hf : ContDiff ℝ ∞ f)
    (x j) : Cal.D j (fun y => L (f y)) x = L (Cal.D j f x) := by
  rw [Cal.D_real, Cal.D_real]
  change (fderiv ℝ (L ∘ f) x) _ = _
  rw [fderiv_comp _ L.differentiableAt (hf.differentiable (by simp) x), L.fderiv]
  rfl

lemma D_elem {α β : Type} [Fintype α] [Fintype β] [FiniteDimensional ℝ E]
    {f : V 4 → Matrix α β E} (hf : ContDiff ℝ ∞ f) (a b x j) :
    Cal.D j (fun y => f y a b) x = Cal.D j f x a b :=
  D_clm (entryLinearMap ℝ E a b).toContinuousLinearMap hf x j

end

lemma sm_cast {f : V 4 → ℝ} (h : ∀ x, Cal.nice f x) :
    ContDiff ℝ ∞ (fun x => algebraMap ℝ ℂ (f x)) :=
  Complex.ofRealCLM.contDiff.comp (sm_iff.mpr h)

lemma sm_base [Hyp.API] : ContDiff ℝ ∞ baseB :=
  smM_iff.mpr fun x i j => sm_iff.mp (sm_cast fun y => (Hyp.isMetric_g y).nice i j) x

namespace Driver

/-! ## Time translations and ambient rotations -/

noncomputable def R (t : ℝ) := Hyp.rot6 t 1
noncomputable def R' (t : ℝ) := (R t).map (algebraMap ℝ ℂ)

structure Moving (v : V 4 → V6 ℂ) : Prop where
  sm : ContDiff ℝ ∞ v
  shift (s x) : v (τ s x) = R' s *ᵥ v x

variable {ι : Type} {k : ℕ} {v w : V 4 → V6 ℂ}

lemma map_mv (A : M6 ℝ) (b : V6 ℝ) :
    algebraMap ℝ ℂ ∘ (A *ᵥ b) =
      A.map (algebraMap ℝ ℂ) *ᵥ (algebraMap ℝ ℂ ∘ b) := by
  funext i
  simp only [Function.comp_apply, mulVec, dotProduct, map_sum, map_mul]
  rfl

section
variable [Hyp.API]

lemma moving_n : Moving (n ℂ) where
  sm := contDiff_pi.mpr fun i => sm_cast fun x => Hyp.nice_n6 x i
  shift s x := by
    rw [n, ← transform_one, Hyp.n6_transform (by simp), map_mv]
    rfl

lemma moving_m : Moving (m ℂ) where
  sm := contDiff_pi.mpr fun i => sm_cast fun x => Hyp.nice_m6 x i
  shift s x := by
    rw [m, ← transform_one, Hyp.m6_transform (by simp), map_mv]
    rfl

lemma moving_e (j) : Moving (fun x => e ℂ x j) where
  sm := contDiff_pi.mpr fun i => sm_cast fun x => Hyp.nice_e6 x i j
  shift s x := by
    have h := Hyp.e6_transform (R := 1) (by simp) s x
    rw [Collar.border_one, Matrix.mul_one, transform_one] at h
    rw [e, h]
    exact map_mv _ ((Hyp.e6 x).col j)

lemma sm_up (i j) : ContDiff ℝ ∞ (fun x : V 4 => gUp ℂ x i j) :=
  sm_cast fun x => (Hyp.isMetric_g x).nice.inv (Hyp.isMetric_g x).det_ne i j

omit [Hyp.API] in
lemma up_τ (s x) : gUp ℂ (τ s x) = gUp ℂ x := by
  have h : Collar.tail (τ s x) = Collar.tail x := sp_τ ..
  simp [gUp, Collar.g, h]

lemma moving_r (j) : Moving (fun x => r ℂ x j) where
  sm := ContDiff.sum fun a _ => (sm_up j a).smul (moving_e a).sm
  shift s x := by
    simp only [r, up_τ, fun a => (moving_e a).shift s x]
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun _ _ => (mulVec_smul ..).symm

lemma orth (s) : (R' s)ᵀ * Hyp.η6 * R' s = Hyp.η6 := by
  have a : Hyp.η6.map (algebraMap ℝ ℂ) = Hyp.η6 := by
    rw [Hyp.η6, Hyp.η6, diagonal_map (map_zero _)]
    congr 1
    funext i
    cases i using Fin.lastCases with
    | last => exact map_one (algebraMap ℝ ℂ)
    | cast j =>
      simp only [Hyp.last, Fin.snoc_castSucc]
      cases j using Fin.cases with
      | zero => simp [Hyp.pair]
      | succ k => cases k using Fin.cases <;> simp [Hyp.pair, Collar.put_succ]
  rw [← a, R', ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul,
    R, Hyp.rot6_orth (by simp)]

lemma wedge_τ (hv : Moving v) (hw : Moving w) (s x) :
    pullM (R s) (wedge (v (τ s x)) (w (τ s x))) = wedge (v x) (w x) := by
  rw [hv.shift, hw.shift]
  change (R' s)ᵀ * _ * R' s = _
  simp only [wedge, mul_sub, sub_mul, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose,
    mulVec_mulVec, ← mul_assoc, orth]

end

/-! ## Families with blend relations

Bookkeeping for passing both estimates and blend relations through
the formulas of the tractor divergence primitive.

* `Slot`: for scalar families.
* `CS`: for families of ambient matrices. Here
  blending involves pulling back by a constant ambient rotation. -/

abbrev Tests (ι : Type) := Test → ι → ι → ι → Prop

structure Slot (k : ℕ) (S : Tests ι) (f : ι → V 4 → ℂ) : Prop where
  good : Good k f
  rel {p a b c} : S p a b c → Blend p (f a) (f b) (f c)

structure CS (k : ℕ) (S : Tests ι) (f : ι → V 4 → M6 ℂ) : Prop where
  good : Good k f
  rel {p a b c} : S p a b c → Blend p (pullM (R p.s) ∘ f a) (f b) (f c)

variable {S : Tests ι} {α : Type} [Fintype α]

namespace Slot

variable {f g : ι → V 4 → ℂ}

lemma sub (a : Slot k S f) (b : Slot k S g) : Slot k S (fun i x => f i x - g i x) :=
  ⟨a.good.sub b.good, fun h => (a.rel h).sub (b.rel h)⟩

lemma sum {f : ι → V 4 → α → ℂ} (a : ∀ j, Slot k S (fun i x => f i x j)) :
    Slot k S (fun i x => ∑ j, f i x j) :=
  ⟨Good.sum fun j => (a j).good, fun h => Blend.sum fun j => (a j).rel h⟩

lemma mul (a : Slot k S f) {q : V 4 → ℂ} (sm : ContDiff ℝ ∞ q)
    (shift : ∀ s x, q (τ s x) = q x) :
    Slot k S (fun i x => q x * f i x) :=
  ⟨(Good.fixed sm).mul a.good, fun h => (a.rel h).smul (shift _)⟩

lemma div (a : Slot k S f) (q : ℂ) : Slot k S (fun i x => f i x / q) := by
  simp only [div_eq_inv_mul]
  exact a.mul contDiff_const (fun _ _ => rfl)

lemma wedge [Hyp.API] (a : Slot k S f) (hv : Moving v) (hw : Moving w) :
    CS k S (fun i x => f i x • Tractor.wedge (v x) (w x)) where
  good := by
    refine a.good.smul ?_
    have g (u) (hu : Moving u) (j) : Good k (fun (_ : ι) x => (Hyp.η6 *ᵥ u x) j) :=
      Good.sum fun l => (Good.const _).mul ((Good.fixed hu.sm).apply l)
    exact Good.mat fun i j =>
      ((g _ hv i).mul (g _ hw j)).sub ((g _ hw i).mul (g _ hv j))
  rel h x := by
    dsimp only
    rw [Function.comp_apply, pullM_smul, wedge_τ hv hw, a.rel h x, add_smul]
    simp only [smul_assoc]

end Slot

namespace CS

variable {f g : ι → V 4 → M6 ℂ}

lemma add (a : CS k S f) (b : CS k S g) : CS k S (fun i x => f i x + g i x) where
  good := a.good.add b.good
  rel h x := by
    dsimp only
    rw [Function.comp_apply, pullM_add]
    exact ((a.rel h).add (b.rel h)) x

lemma sub (a : CS k S f) (b : CS k S g) : CS k S (fun i x => f i x - g i x) where
  good := a.good.sub b.good
  rel h x := by
    dsimp only
    change _ = _ • pullML _ (_ - _) + _
    rw [map_sub]
    exact ((a.rel h).sub (b.rel h)) x

lemma smul (a : CS k S f) (q : ℂ) : CS k S (fun i x => q • f i x) where
  good := (Good.const q).smul a.good
  rel h x := by
    dsimp only
    rw [Function.comp_apply, pullM_smul]
    exact ((a.rel h).smul_const q) x

lemma transpose (a : CS k S f) : CS k S (fun i x => (f i x)ᵀ) where
  good := Good.mat fun i j => a.good.matrix_elem j i
  rel h x := by
    dsimp only
    rw [Function.comp_apply, pullM_transpose, a.rel h x, transpose_add,
      transpose_smul, transpose_smul]
    rfl

lemma sum {f : ι → V 4 → α → M6 ℂ} (a : ∀ j, CS k S (fun i x => f i x j)) :
    CS k S (fun i x => ∑ j, f i x j) where
  good := Good.sum fun j => (a j).good
  rel h x := by
    dsimp only
    change _ = _ • pullML _ (∑ j, _) + _
    rw [map_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (a j).rel h x

lemma eval (a : CS k S f) (hv : Moving v) (hw : Moving w) :
    Slot k S (fun i x => ev (f i x) (v x) (w x)) where
  good := Good.sum fun j => ((Good.fixed hv.sm).apply j).mul (Good.sum fun l =>
    (a.good.matrix_elem j l).mul ((Good.fixed hw.sm).apply l))
  rel h x := by
    dsimp only
    rw [a.rel h x, hv.shift, hw.shift]
    simp only [ev, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
    conv_rhs => rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    rfl

lemma D (a : CS (k+1) S f) (j) : CS k S (fun i => Cal.D j (f i)) where
  good := a.good.D j
  rel {p i l m} h x := by
    let L := ((pullML (R p.s)).restrictScalars ℝ).toContinuousLinearMap
    have d : Blend p (fun y => L (f i y)) (f l) (f m) := a.rel h
    have e := d.D (L.contDiff.comp (a.good.sm _)) (a.good.sm _) j x
    exact e.trans (congrArg (fun t => p.c • t + p.d • Cal.D j (f l) x)
      (D_clm L (a.good.sm i) _ j))

lemma stage {p : ι → V 4 → Current ℂ}
    {Q : V 4 → Current ℂ → Fin 4 → Fin 4 → M6 ℂ}
    (a : Fin 4)
    (hp : CS (k+1) S (fun i x => p i x a))
    (h : ∀ b, CS (k+1) S (fun i x => Q x (p i x) a b)) :
    CS k S (fun i x => Tractor.stage Q (p i) x a) := by
  refine add ⟨hp.good.of_le (Nat.le_succ k), hp.rel⟩ (sum fun b => ?_)
  have e := (h b).D b
  refine Eq.mp (congrArg (CS k S) ?_) e
  symm
  funext i x
  exact Matrix.ext fun u v => D_elem ((h b).good.sm i) ..

end CS

section
variable [Hyp.API] {p : ι → V 4 → Current ℂ}

lemma cs_first (hp : ∀ a, CS k S (fun i x => p i x a)) (a b) :
    CS k S (fun i x => first x (p i x) a b) := by
  have h (a b) := (hp a).eval moving_n (moving_r b)
  have hu (i j) : Slot k S (fun t x => u x (p t x) i j) := by
    unfold u
    refine Slot.div ((h i j).sub (Slot.mul (Slot.div (Slot.sum fun a => Slot.sum fun b => ?_) _)
      (sm_up i j) (fun s x => by rw [up_τ]))) _
    exact (h a b).mul (sm_iff.mpr fun x => smM_iff.mp sm_base x a b)
      (fun s x => by change baseB _ _ _ = _; rw [base_τ])
  exact (CS.sum fun j => (hu a j).wedge (moving_r b) (moving_e j)).sub
    (CS.sum fun j => (hu b j).wedge (moving_r a) (moving_e j))

lemma cs_second (hp : ∀ a, CS k S (fun i x => p i x a)) (a b) :
    CS k S (fun i x => second x (p i x) a b) := by
  have h (i j l) := (hp i).eval (moving_r j) (moving_r l)
  exact CS.sum fun c => ((((h c a b).sub (h a b c)).sub (h b c a)).div _).wedge
    moving_n (moving_e c)

lemma slot_recover (hp : ∀ a, CS (k+2) S (fun i x => p i x a)) (a b) :
    Slot k S (fun i x => recover (p i) x a b) := by
  have h (j) : CS (k+2) S (fun i x => (sk ∘ p i) x j) :=
    ((hp j).sub (hp j).transpose).smul _
  have e (j) : CS (k+1) S (fun i x => stage first (sk ∘ p i) x j) :=
    CS.stage j (h j) (cs_first h j)
  exact (CS.stage a (e a) (cs_second e a)).eval moving_m (moving_r b)

end

/-! ## Antiderivative -/

open MeasureTheory

noncomputable def cut (x : V 4) (s : ℝ) : V 4 := Function.update x 1 s

noncomputable def anti (f : V 4 → M6 ℂ) (x : V 4) :=
  ∫ s in (0:ℝ)..x 1, f (cut x s)

lemma smooth_cut (x) : ContDiff ℝ ∞ (cut x) := contDiff_update ∞ x 1

lemma cd_cut : Cd (flat 4 ×ᵐ line) (flat 4) ∞
    (fun p => cut p.1 (p.1 1 * p.2)) := by
  have a := (cd_fst (N := line) (k := ∞) (M := flat 4) reg_flat).cm
  have b := (cd_snd (M := flat 4) (k := ∞) (N := line) reg_line).cm
  apply Cm.cd
  apply cm_pi.mpr
  intro i
  by_cases h : i = 1
  · subst i
    simp only [cut, Function.update_self]
    exact (a.apply 1).mul b
  · simp only [cut, Function.update_of_ne h]
    exact a.apply i

private lemma intJet {f : ι → V 4 → ℝ → M6 ℂ}
    (h : Nice (flat 4 ×ᵐ line) k (fun i => Function.uncurry (f i))
      (univ ×ˢ uIcc (0:ℝ) 1)) :
    Good k (fun i x => ∫ s in (0:ℝ)..1, f i x s) :=
  h.intervalIntegral le_rfl

lemma anti_good {f : ι → V 4 → M6 ℂ} (h : Good k f) :
    Good k (fun i => anti (f i)) := by
  have e (f) : anti f = fun x => x 1 • ∫ s in (0:ℝ)..1, f (cut x (x 1 * s)) := by
    funext x
    simpa only [anti, mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (fun s => f (cut x s)) (x 1)
        (a := 0) (b := 1)).symm
  simp only [e]
  exact (Good.fixed (contDiff_apply ℝ ℝ 1)).smul (intJet (h.comp_cd cd_cut (mapsTo_univ ..)))

lemma anti_D {f : V 4 → M6 ℂ} (h : ContDiff ℝ ∞ f) (x) :
    Cal.D 1 (anti f) x = f x := by
  have a := (anti_good (Good.one h 0)).sm ()
  have d : HasDerivAt (cut x) (Pi.single 1 1) (x 1) := by
    refine hasDerivAt_pi.mpr fun i => ?_
    by_cases e : i = 1
    · subst i
      simpa [cut] using hasDerivAt_id' (x 1)
    · simpa [cut,e] using hasDerivAt_const (x 1) (x i)
  have d' := (a.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ d
  simp only [Function.comp_def, anti, cut, Function.update_self, Function.update_idem,
    Function.update_eq_self] at d'
  have c := (h.comp (smooth_cut x)).continuous
  have b := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 (x 1))
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  rw [Cal.D_real]
  simpa [cut] using d'.unique b

lemma τ_one (s x) : τ s x 1 = x 1 :=
  congrFun (sp_τ s x) 0

lemma τ_cut (s x t) : τ s (cut x t) = cut (τ s x) t := by
  funext i
  by_cases h : i = 1
  · subst i
    simp [τ_one, cut]
  · simp [τ_add, cut, h]

lemma cs_anti {f : ι → V 4 → M6 ℂ} (h : CS k S f) :
    CS k S (fun i => anti (f i)) where
  good := anti_good h.good
  rel {p i j m} hh x := by
    let L := (pullML (R p.s)).toContinuousLinearMap
    have cont i y : Continuous (fun s => f i (cut y s)) :=
      ((h.good.sm i).comp (smooth_cut y)).continuous
    have hi := (cont i (τ p.s x)).intervalIntegrable (μ := volume) 0 (x 1)
    change anti _ _ = _ • L (anti _ _) + _
    simp only [anti, τ_one]
    erw [← L.intervalIntegral_comp_comm hi]
    rw [← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_smul, ← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr fun t _ => ?_
      rw [h.rel hh _, Function.comp_apply, τ_cut]
      rfl
    · exact ((L.continuous.comp (cont i (τ p.s x))).const_smul p.c).intervalIntegrable ..
    · exact ((cont j x).const_smul p.d).intervalIntegrable ..

/-! ## The correction -/

abbrev VecField := V 4 → Fin 4 → ℂ

noncomputable def J (f : VecField) (x : V 4) := source x (f x)

noncomputable def B (f : VecField) (x : V 4) : Current ℂ :=
  fun a => (if a = 1 then (1:ℂ) else 0) • anti (J f) x

noncomputable def correct (f : VecField) := recover (B f)

variable [Hyp.API]

lemma J_cs {f : ι → VecField} (h : ∀ a, Slot k S (fun i x => f i x a)) :
    CS k S (fun i => J (f i)) :=
  CS.sum fun a => (h a).wedge moving_n (moving_e a)

lemma B_cs {f : ι → VecField} (h : ∀ a, Slot k S (fun i x => f i x a)) (b) :
    CS k S (fun i x => B (f i) x b) :=
  (cs_anti (J_cs h)).smul _

omit [Hyp.API] in
lemma empty {f : ι → VecField} (h : Good k f) (a) :
    Slot k (fun _ _ _ _ => False) (fun i x => f i x a) :=
  ⟨h.apply a, fun hh => hh.elim⟩

lemma correct_good {f : ι → VecField} (h : Good (k+2) f) :
    Good k (fun i => correct (f i)) :=
  Good.mat fun a b => (slot_recover (B_cs (empty h)) a b).good

lemma correct_sm {f} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (correct f) :=
  (correct_good (k := 0) (Good.one h _)).sm ()

omit [Hyp.API] in
lemma finite_good {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    {f : ι → V 4 → E} (h : ∀ i, ContDiff ℝ ∞ (f i)) : Good k f := by
  have e (i) := Good.one (h i) k
  refine ⟨nat_le_infty, fun i => (e i).near (), ?_⟩
  intro a x hx hx'
  obtain ⟨C, -, hC⟩ := LocBound.uniform (fun i => (e i).bdd a x hx hx')
  exact ⟨C, hC.mono fun _ hh i => hh () i⟩

lemma slot_correct {f : ι → VecField}
    (h : ∀ a, Slot (k+2) S (fun i x => f i x a)) (i j) :
    Slot k S (fun t x => correct (f t) x i j) :=
  slot_recover (B_cs h) i j

lemma correct_blend {p} {f g h : VecField}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (r : Blend p f g h) : Blend p (correct f) (correct g) (correct h) := by
  let m := ![f,g,h]
  have a : Good 2 m := finite_good (fun i => by
    fin_cases i
    · exact hf
    · exact hg
    · exact hh)
  let T : Tests (Fin 3) := fun q i j l => q = p ∧ i = 0 ∧ j = 1 ∧ l = 2
  have b (v) : Slot 2 T (fun i x => m i x v) := by
    refine ⟨a.apply v, ?_⟩
    rintro _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩
    exact r.ap v
  have t : T p 0 1 2 := ⟨rfl,rfl,rfl,rfl⟩
  rw [show f = m 0 from rfl, show g = m 1 from rfl, show h = m 2 from rfl]
  exact Blend.mat fun i j => (slot_correct (k := 0) b i j).rel t

lemma correct_solves [TractorTheory] {f} (h : ContDiff ℝ ∞ f) (x) :
    (correct f x).IsSymm ∧ WAction.divB z baseB (correct f) x = z x • f x := by
  have j := empty (Good.one h 0)
  have b (a) : ContDiff ℝ ∞ (fun x => B f x a) := (B_cs j a).good.sm ()
  refine TractorTheory.works f (B f) x (fun a => smM_iff.mp (b a) x) (.of_forall fun y => ?_)
  unfold divergence
  refine Eq.trans (b := ∑ a, Cal.D a (fun x => B f x a) y)
    (Finset.sum_congr rfl fun a _ => Matrix.ext fun _ _ => D_elem (b a) ..) ?_
  rw [Finset.sum_eq_single 1]
  · simp only [B, ↓reduceIte, one_smul]
    exact anti_D ((J_cs j).good.sm ()) y
  · intro a _ ha
    simp [B, ha, Cal.D_real]
  · simp

end Driver

/-! ## Force classes -/

open WAction (divB)

structure Force (f : TDisk) : Prop where
  sm : ContDiff ℝ ∞ f
  symm : ∀ x, (f x).IsSymm
  div : ∀ x ∈ tube, divB z baseB f x = 0

structure Loop (f : TDisk) : Prop extends Force f where
  per : ∀ x, f (τ (2*π) x) = f x

lemma Loop.zero : Loop 0 := by
  refine ⟨⟨contDiff_const, fun x => isSymm_zero, fun x _ => ?_⟩, fun _ => rfl⟩
  simpa only [zero_smul] using! divB_const_smul (z := z) (g := baseB) 0
    ((smM_iff (f := (0 : TDisk))).mp contDiff_const x)

lemma Loop.smul {f} (h : Loop f) (c : ℂ) : Loop (c • f) where
  sm := h.sm.const_smul c
  symm x := (h.symm x).smul c
  div x hx := (divB_const_smul c (smM_iff.mp h.sm x)).trans (by rw [h.div x hx, smul_zero])
  per x := congrArg (c • ·) (h.per x)

/-! ### Canonical extension of a compatible force -/

lemma coat_symmetric [Hyp.RealAPI] {f : TDisk} (h : ∀ x ∈ tube, (f x).IsSymm)
    (x) : (coat f x).IsSymm := by
  let L : CM 4 →ₗ[ℝ] CM 4 := ⟨⟨transpose, transpose_add⟩, fun _ _ => rfl⟩
  exact congrFun ((coat_map L f).symm.trans (coat_congr (g := f) (fun x hx => h x hx))) x

lemma D_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : V 4 → E}
    {x} (hx : x ∈ tube) (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (h : EqOn f g tube) (i) : Cal.D i f x = Cal.D i g x := by
  rw [Cal.D_real, Cal.D_real,
    ← fderivWithin_eq_fderiv (tube_uniqueDiffOn x hx) (hf.differentiableAt (by simp)),
    ← fderivWithin_eq_fderiv (tube_uniqueDiffOn x hx) (hg.differentiableAt (by simp)),
    fderivWithin_congr h (h hx)]

lemma elem_smAt {f : TDisk} {x} (h : ContDiffAt ℝ ∞ f x) (i j) :
    ContDiffAt ℝ ∞ (fun y => f y i j) x :=
  (entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.contDiffAt.comp x h

lemma dm_congr {f g : TDisk} {x} (hx : x ∈ tube)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (h : EqOn f g tube) :
    Ext.EE.Spot.dm f x = Ext.EE.Spot.dm g x :=
  funext fun k => Matrix.ext fun i j =>
    D_congr hx (elem_smAt hf i j) (elem_smAt hg i j)
      (fun _ hy => congrArg (fun M => M i j) (h hy)) k

lemma coat_loop [HalfTheory] [Hyp.RealAPI] {f} (h : TCompatible f) :
    Loop (coat f) where
  sm := coat_sm h.smooth
  symm := coat_symmetric h.symm
  div x hx := by
    rw [← h.div x hx]
    simp only [divB, Ext.EE.Spot.divDen, coat_eq _ hx,
      dm_congr hx (coat_sm h.smooth).contDiffAt (h.smooth x hx) (coat_eq f)]
  per x := congrFun (coat_short h.per).per x

/-! ## Affine data

On a pair of periodic compatible sources f and g, form
the affine datum `(U,g)` where `U = f + t g`. This format
will make the time shift law on such pairs very easy to express.
We lift this datum to a compatible source whose increment is
`2π g`, by subtracting a periodic corrector from U.
-/

abbrev Datum := V 4 → CM 4 × CM 4

def bottom (u : Datum) : TDisk := fun x => (u x).2

def stamp (x : V 4) : ℂ := x 0

noncomputable def pair (f g : TDisk) : Datum :=
  fun x => (f x + stamp x • g x, g x)

lemma stamp_sm : ContDiff ℝ ∞ stamp :=
  Complex.ofRealCLM.contDiff.comp (contDiff_apply ..)

lemma stamp_τ (s x) : stamp (τ s x) = stamp x + s := by simp [stamp]

variable {ι : Type} {k : ℕ} {u v w : Datum} {p : Test}

lemma Blend.bottom (h : Blend p u v w) : Blend p (bottom u) (bottom v) (bottom w) :=
  fun x => congrArg Prod.snd (h x)

lemma pair_good {f g : ι → TDisk} (a : Good k f) (b : Good k g) :
    Good k (fun i => pair (f i) (g i)) :=
  (a.add ((Good.fixed stamp_sm).smul b)).prodMk b

lemma pair_sm {f g} (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (pair f g) :=
  (a.add (stamp_sm.smul b)).prodMk b

lemma stamp_D (x) : (fun i => Cal.D i stamp x) = Pi.single 0 1 := by
  let L : V 4 →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0)
  funext i
  rw [Cal.D_real, show stamp = L from rfl, L.fderiv]
  change (((Pi.single i 1 : V 4) 0 : ℝ) : ℂ) = _
  simp [Pi.single_apply, eq_comm]
  split <;> simp

def debt (g : TDisk) : Driver.VecField := fun x => -(g x).row 0

noncomputable def raise (u : Datum) : TDisk :=
  fun x => (u x).1 + Driver.correct (debt (bottom u)) x

lemma debt_good {g : ι → TDisk} (h : Good k g) :
    Good k (fun i => debt (g i)) :=
  (Good.pi fun j => h.matrix_elem 0 j).neg

lemma debt_sm {g} (h : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (debt g) :=
  (debt_good (Good.one h 0)).sm ()

lemma Blend.debt {f g h} (b : Blend p f g h) :
    Blend p (debt f) (debt g) (debt h) := by
  refine Blend.pi fun j x => ?_
  change -(h x 0 j) = p.c • -_ + p.d • -_
  rw [smul_neg, smul_neg, ← neg_add]
  exact congrArg Neg.neg (b.elem 0 j x)

section
variable [Hyp.API]

lemma raise_good {f : ι → Datum} (h : Good (k+2) f) :
    Good k (fun i => raise (f i)) :=
  (h.fst.of_le (by omega)).add (Driver.correct_good (debt_good h.snd))

lemma raise_sm (h : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (raise u) :=
  (raise_good (k := 0) (Good.one h _)).sm ()

lemma raise_blend (a : ContDiff ℝ ∞ u) (b : ContDiff ℝ ∞ v) (c : ContDiff ℝ ∞ w)
    (r : Blend p u v w) : Blend p (raise u) (raise v) (raise w) :=
  Blend.add (fun x => congrArg Prod.fst (r x))
    (Driver.correct_blend (debt_sm a.snd) (debt_sm b.snd) (debt_sm c.snd) r.bottom.debt)

variable {f g : TDisk}

omit [Hyp.API] in
lemma pair_raise (f g) : raise (pair f g) =
    fun x => (f x + stamp x • g x) + Driver.correct (debt g) x := rfl

lemma raise_force [TractorTheory] (hf : Force f) (hg : Force g) :
    Force (raise (pair f g)) := by
  have s := Driver.correct_solves (debt_sm hg.sm)
  refine ⟨raise_sm (pair_sm hf.sm hg.sm), ?_, ?_⟩
  · rw [pair_raise]
    exact fun x => ((hf.symm x).add ((hg.symm x).smul (stamp x))).add (s x).1
  intro x hx
  have n := smM_iff.mp hf.sm x
  have m : Cal.niceM (fun y => stamp y • g y) x := smM_iff.mp (stamp_sm.smul hg.sm) x
  rw [pair_raise, divB_add (n.add m) (smM_iff.mp (Driver.correct_sm (debt_sm hg.sm)) x),
    divB_add n m, hf.div x hx,
    divB_smul (sm_iff.mp stamp_sm x) (smM_iff.mp hg.sm x)]
  rw [stamp_D, single_vecMul, one_smul, hg.div x hx, smul_zero, add_zero, zero_add,
    (s x).2, debt, smul_neg, add_neg_cancel]

lemma raise_step (hf : Loop f) (hg : Loop g) (x) :
    raise (pair f g) x - raise (pair f g) (τ (-(2*π)) x) = (2*π) • g x := by
  have b : Blend ⟨2*π, 1, 0⟩ g g g := by
    intro y
    simp [hg.per]
  have s := debt_sm hg.sm
  have h (y) : Driver.correct (debt g) y = Driver.correct (debt g) (τ (2*π) y) := by
    simpa using Driver.correct_blend s s s b.debt y
  let y := τ (-(2*π)) x
  have e : τ (2*π) y = x := by rw [τ_τ, neg_add_cancel, τ_zero]
  change raise _ x - raise _ y = _
  rw [pair_raise]
  dsimp only
  rw [h y, e, add_sub_add_right_eq_sub, ← e, stamp_τ, hf.per, hg.per,
    add_sub_add_left_eq_sub, add_smul, add_sub_cancel_left]
  rfl

end

/-! ## Converting sources

The interface to Weyl–Cartan theory uses the covariant (`dB`)
rather than density convention for compatible sources.
-/

open Ext WAction

lemma vol_eq : volB = FG.baseVol ℂ := by
  funext x
  rw [FG.baseVol, map_pow]; rfl

lemma vol_ne (x) : volB x ≠ 0 := vol_eq.symm ▸ FG.baseVol_ne x

lemma vol_τ (s x) : volB (τ s x) = volB x := by
  have h : Collar.tail (τ s x) = Collar.tail x := sp_τ ..
  simp [volB, h]

noncomputable def lower (f : TDisk) (x : V 4) :=
  (2 * volB x)⁻¹ • (baseB x * f x * baseB x)

lemma lower_zero : lower 0 = 0 := by funext x; simp [lower]

variable {f g h : TDisk}

lemma Blend.lower (r : Blend p f g h) : Blend p (lower f) (lower g) (lower h) := by
  intro x
  simp only [Response.lower, vol_τ, base_τ, r x, mul_add, add_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_comm _ p.c, smul_comm _ p.d]

lemma Good.mm {f g : ι → TDisk} (a : Good k f) (b : Good k g) :
    Good k (fun i x => f i x * g i x) :=
  Good.mat fun i j => Good.sum fun l => (a.matrix_elem i l).mul (b.matrix_elem l j)

lemma metric [Collar.Theory] (x) : EE.IsMetric (baseB x) :=
  FG.metric_base.isMetric

lemma Force.lower_symm [Collar.Theory] (a : Force f) (x) : (lower f x).IsSymm := by
  rw [Matrix.IsSymm, lower, transpose_smul, transpose_mul, transpose_mul, (a.symm x).eq,
    (metric x).isSymm.eq, mul_assoc]

lemma up_lower [Collar.Theory] (f : TDisk) (x) :
    volB x • EE.raise (baseB x)⁻¹ (lower f x) = (2:ℂ)⁻¹ • f x := by
  have m := (metric x).isUnit_det
  rw [EE.raise, lower, Matrix.mul_smul, Matrix.smul_mul, smul_smul, _root_.mul_inv_rev,
    ← mul_assoc, mul_inv_cancel₀ (vol_ne _), one_mul,
    ← mul_assoc, ← mul_assoc, nonsing_inv_mul _ m, one_mul, mul_assoc,
    mul_nonsing_inv _ m, mul_one]

variable [FG.Theory]

lemma volume_ok (x) : EE.Spot.IsVolumeAt baseB volB x :=
  vol_eq.symm ▸ FG.Theory.volume_base x

lemma vol_sm : ContDiff ℝ ∞ volB :=
  sm_iff.mpr fun _ => (volume_ok _).nice

variable [Collar.Theory]

lemma lower_good {f : ι → TDisk} (a : Good k f) : Good k (fun i => lower (f i)) := by
  have b : Good k (fun _ : ι => baseB) := Good.fixed (smM_iff.mpr fun _ => FG.metric_base.nice)
  exact (Good.fixed ((contDiff_const.mul vol_sm).inv
    (fun x => mul_ne_zero two_ne_zero (vol_ne x)))).smul ((b.mm a).mm b)

lemma lower_sm (a : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lower f) :=
  (lower_good (Good.one a 0)).sm ()

lemma Force.lower_side (a : Force f) (x) : FG.SymSide (lower f) x :=
  ⟨smM_iff.mp (lower_sm a.sm) x, .of_forall a.lower_symm⟩

lemma Force.lower_div [WAction.Theory] (a : Force f) (x) (hx : x ∈ tube) :
    divC z baseB (lower f) x = 0 := by
  have s : SymAt (lower f) x := ⟨(a.lower_side x).nice, .of_forall a.lower_symm⟩
  have h := (Theory.regular (Fintype.card_fin _) (Collar.nice_z x)
    FG.metric_base).divB_raise (volume_ok x) s
  simp only [up_lower, divB_const_smul _ (smM_iff.mp a.sm x), a.div x hx, smul_zero] at h
  have e := congrArg ((baseB x) *ᵥ ·) ((smul_eq_zero_iff_right (vol_ne x)).mp h.symm)
  rwa [mulVec_mulVec, mul_nonsing_inv _ (metric x).isUnit_det, one_mulVec, mulVec_zero] at e

lemma L_of_dB {x} (symm : (h x).IsSymm)
    (eqn : dB z baseB h x = (z x)^4 • lower f x) :
    L h x = (z x)^4 • f x := by
  have n : N z baseB x = 0 := congrFun (FG.T_base _ _) x
  have c (o μ) := convert_dT o z μ (Fintype.card_fin _) (metric x) symm n
  have e : L h x = (2 * volB x) • EE.raise (baseB x)⁻¹ (dB z baseB h x) := by
    rw [L, dS, dB, c, c]
    rfl
  rw [e, eqn, EE.raise, Matrix.mul_smul, Matrix.smul_mul, smul_comm, mul_smul,
    ← EE.raise, up_lower, smul_inv_smul₀ two_ne_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Response
