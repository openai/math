module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalGeo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Vertex

/-!
# Normalized coordinate patches

The spatial stereographic charts of RMicro are bi-Lipschitz on compact
cubes, with uniformly interchangeable frame and coordinate jets. In
fact the spatial differential is an orthogonal transformation scaled
by the expected conformal factor; at the north pole the factor is 16,
as needed for vertex microlocalization (`VertexAPI`).

This file includes abstract calculus for a `Sheet`, our coordinate
patch package; the spacetime case will just juxtapose time in a product.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Local

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix
open Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped FastInstances.Normed
open Filter MeasureTheory

open Set Matrix
open scoped Topology

variable {n : ℕ}

structure Map (M : Mfd n) (valid : M → Prop)
    (pt : V n → M) (loc : M → V n) : Prop where
  valid_pt (x) : valid (pt x)
  loc_pt (x) : loc (pt x) = x
  pt_loc {p} : valid p → pt (loc p) = p
  isOpen_valid : IsOpen {p | valid p}
  cd_pt : Cd (flat n) M ∞ pt
  cdAt_loc {p} : valid p → CdAt M (flat n) ∞ loc p

structure Sheet (M : Mfd n) (fr co : M → Mat n n) (valid : M → Prop)
    (pt : V n → M) (loc : M → V n)
    (freq cot : V n → Mat n n) : Prop extends Map M valid pt loc where
  df : IsDFrame M fr co
  jac_pt (x) : co (pt x) * jac (flat n) M pt x = (cot x)ᵀ
  jac_loc (x) : jac M (flat n) loc (pt x) * fr (pt x) = (freq x)ᵀ

private lemma lt1 : (1 : ℕ∞ω) ≤ ∞ := by simp

namespace Sheet

variable {M : Mfd n} {valid : M → Prop} {pt : V n → M} {loc : M → V n}
variable {fr co : M → Mat n n} {freq cot : V n → Mat n n}
variable (H : Sheet M fr co valid pt loc freq cot)

lemma inverse (h : Map M valid pt loc) (df : IsDFrame M fr co)
    (ht : ∀ x, co (pt x) * jac (flat n) M pt x = (cot x)ᵀ) (x) :
    (jac M (flat n) loc (pt x) * fr (pt x)) * (cot x)ᵀ = 1 := by
  rw [← ht, Matrix.mul_assoc, ← Matrix.mul_assoc (fr _), df.fr_co, Matrix.one_mul,
    ← jac_comp (M := flat n) (N := M) (P := flat n) (f := pt) (g := loc) x
      ((h.cdAt_loc (h.valid_pt x)).of_le lt1) ((h.cd_pt x).of_le lt1),
    show loc ∘ pt = id from funext h.loc_pt, jac_id]

lemma of_cot (h : Map M valid pt loc) (df : IsDFrame M fr co)
    (ht : ∀ x, co (pt x) * jac (flat n) M pt x = (cot x)ᵀ)
    (inv : ∀ x, freq x * cot x = 1) :
    Sheet M fr co valid pt loc freq cot := by
  refine ⟨h, df, ht, fun x => ?_⟩
  exact left_inv_eq_right_inv (inverse h df ht x) (by rw [← transpose_mul, inv, transpose_one])

include H

lemma cot_freq (x) : cot x * freq x = 1 := by
  apply transpose_injective
  rw [transpose_mul, transpose_one, ← H.jac_loc]
  exact inverse H.toMap H.df H.jac_pt x

lemma freq_cot (x) : freq x * cot x = 1 :=
  mul_eq_one_symm (H.cot_freq x)

def chart : OpenPartialHomeomorph M (V n) where
  toFun := loc
  invFun := pt
  source := {p | valid p}
  target := univ
  map_source' _ _ := trivial
  map_target' x _ := H.valid_pt x
  left_inv' _ := H.pt_loc
  right_inv' x _ := H.loc_pt x
  open_source := H.isOpen_valid
  open_target := isOpen_univ
  continuousOn_toFun _ hp := (H.cdAt_loc hp).continuousAt.continuousWithinAt
  continuousOn_invFun x _ := (H.cd_pt x).continuousAt.continuousWithinAt

lemma isChart : IsChart M ∞ H.chart :=
  ⟨fun _ hp => (H.cdAt_loc hp).cdWithinAt, cdOn_univ.mpr H.cd_pt⟩

lemma deriv_loc (x) (i j) : frD M fr i (fun p => loc p j) (pt x) = freq x i j := by
  rw [frD_apply _ (H.cdAt_loc (H.valid_pt x)).cmAt.one, frD, ← jac_mulVec_flat,
    ← mulVec_single_one, mulVec_mulVec, H.jac_loc, mulVec_single_one]
  rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : M → E} {x : V n}

lemma cmAt_pt {r : ℕ∞ω} (hr : r ≤ ∞) :
    CmAt M r f (pt x) ↔ ContDiffAt ℝ r (f ∘ pt) x := by
  rw [cmAt_iff (H.isChart.of_le hr) (H.valid_pt x)]
  show ContDiffAt ℝ r (f ∘ pt) (loc (pt x)) ↔ _
  rw [H.loc_pt]

lemma deriv_pt (hf : CmAt M 1 f (pt x)) (i) :
    frD M fr i f (pt x) = ∑ j, freq x i j • fderiv ℝ (f ∘ pt) x (Pi.single j 1) := by
  rw [frD_chart fr hf (H.isChart.of_le lt1) (H.valid_pt x)]
  change fderiv ℝ (f ∘ pt) (loc (pt x)) ((jac M (flat n) loc (pt x) * fr (pt x)).col i) = _
  rw [H.loc_pt, H.jac_loc]
  simp only [← map_smul, ← map_sum]
  congr 1
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

lemma fderiv_pt (hf : CmAt M 1 f (pt x)) (j) :
    fderiv ℝ (f ∘ pt) x (Pi.single j 1) = ∑ i, cot x j i • frD M fr i f (pt x) := by
  rw [← mderiv_flat, mderiv_comp (M := flat n) (N := M) (p := pt) (g := f) x
      hf ((H.cd_pt x).of_le lt1), H.df.expand,
    mulVec_mulVec, H.jac_pt, mulVec_single_one]
  rfl

lemma contDiff_cot : ContDiff ℝ ∞ cot := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  simpa only [H.jac_pt, transpose_transpose] using cmAt_flat_iff.mp
    ((H.cd_pt y).co_mat H.df (r := ∞) (by simp)).matrix_transpose

lemma contDiff_freq : ContDiff ℝ ∞ freq := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  have hj := (H.cdAt_loc (H.valid_pt y)).fr_mat H.df (r := ∞) (by simp)
  simpa only [Function.comp_apply, H.jac_loc, transpose_transpose] using
    cmAt_flat_iff.mp (hj.comp y (H.cd_pt y)).matrix_transpose

lemma compare (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ r → ∀ f : M → E, CmAt M k f (pt x) →
      frNorm M fr k f (pt x) ≤ C * jnorm k (f ∘ pt) x ∧
      jnorm k (f ∘ pt) x ≤ C * frNorm M fr k f (pt x) := by
  obtain ⟨C, hc, he⟩ := H.df.exists_frNorm_compare E (k := k)
    (H.isChart.of_le (WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top)))
    ((isCompact_closedBall 0 r).image H.cd_pt.continuous)
    (by rintro _ ⟨x, -, rfl⟩; exact H.valid_pt x)
  refine ⟨C, hc, fun y hy g hg => ?_⟩
  have hh := he _ ⟨y, by simpa [Metric.mem_closedBall] using hy, rfl⟩ g hg
  rw [show (H.chart : M → V n) = loc from rfl, H.loc_pt] at hh
  exact hh

end Sheet

namespace Stereo

open SPatch

def swapL : V 4 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => arr4 (x 0) (x 1) (x 3) (x 2)
      map_add' := by intros; ext i; fin_cases i <;> rfl
      map_smul' := by intros; ext i; fin_cases i <;> rfl }

lemma dot_swap (v w) : swapL v ⬝ᵥ swapL w = v ⬝ᵥ w := by
  simp only [dotProduct, Fin.sum_univ_four]
  rw [add_right_comm]; rfl

lemma swap_swap (p : S3) : swap (swap p) = p := by
  apply Subtype.ext
  funext i; fin_cases i <;> rfl

lemma cd_swap : Cd S3 S3 ∞ swap := by
  apply sph.cd_iff_incl.mpr
  exact (cd_flat_iff.mpr swapL.contDiff).comp (sph.cd_incl ∞)

variable (s : SPatch)
lemma sheet : Sheet S3 S3.frame S3.coframe s.valid s.pt s.loc s.freq s.cot where
  valid_pt x := by
    rw [valid, pt, swap_swap]
    exact (sph.stereo _).map_target trivial
  loc_pt x := by
    rw [loc, pt, swap_swap, (sph.stereo _).right_inv trivial, inv_smul_smul₀ (by norm_num)]
  pt_loc hp := by
    rw [pt, loc, smul_inv_smul₀ (by norm_num), (sph.stereo _).left_inv hp, swap_swap]
  isOpen_valid := (sph.stereo _).open_source.preimage cd_swap.continuous
  cd_pt := by
    have h : Cd (flat 3) (flat 3) ∞ (fun x => (16 : ℝ) • x) :=
      cd_flat_iff.mpr (contDiff_id.const_smul _)
    exact cd_swap.comp ((sph.cd_stereo_symm _ _).comp h)
  cdAt_loc {p} hp := by
    have h : Cd (flat 3) (flat 3) ∞ (fun x => (16 : ℝ)⁻¹ • x) :=
      cd_flat_iff.mpr (contDiff_id.const_smul _)
    have hc := ((sph.isChart s.plus ∞).cdAt hp).comp p (cd_swap p)
    exact (h _).comp p hc
  df := S3.isDFrame
  jac_pt _ := (transpose_transpose _).symm
  jac_loc _ := (transpose_transpose _).symm

lemma basis_cot (x v) :
    S3.basisAt (s.pt x) ((s.cot x)ᵀ *ᵥ v) =
      fderiv ℝ (sph.incl ∘ s.pt) x v := by
  rw [← S3.sph_frame_mulVec, ← (sheet s).jac_pt,
    ← mulVec_mulVec v, (sheet s).df.fr_co_mulVec,
    sph.frame_jac (((sheet s).cd_pt x).of_le lt1), mderiv_flat]

def scale (x : V 3) := 16 * sph.factor ((16 : ℝ) • x)

lemma dot_cot (x v w) :
    ((s.cot x)ᵀ *ᵥ v) ⬝ᵥ ((s.cot x)ᵀ *ᵥ w) = scale x ^ 2 * (v ⬝ᵥ w) := by
  have h := swapL.hasFDerivAt.comp x
    ((((sph.contDiff_param s.plus ∞).differentiable (by simp) ((16 : ℝ) • x)).hasFDerivAt).comp
      x ((hasFDerivAt_id x).const_smul (16 : ℝ)))
  change HasFDerivAt (sph.incl ∘ s.pt) _ _ at h
  rw [← S3.basis_dot (s.pt x), basis_cot, basis_cot, h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, dot_swap, _root_.smul_apply,
    ContinuousLinearMap.id_apply]
  rw [sph.dot_fderiv_param, dotProduct_smul, smul_dotProduct]
  simp only [scale, smul_eq_mul]
  ring

lemma orthogonal (x) :
    s.cot x * (s.cot x)ᵀ = scale x ^ 2 • (1 : Mat 3 3) := by
  apply ext_of_mulVec_single
  intro i
  funext j
  refine (single_one_dotProduct _ _).symm.trans ?_
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, dot_cot,
    smul_mulVec, one_mulVec, single_one_dotProduct]
  rfl

lemma scale_pos (x) : 0 < scale x :=
  mul_pos (by norm_num) (sph.factor_pos _)

lemma half_pos (x) : 0 < s.half x :=
  Real.sqrt_pos.mpr (pow_pos (scale_pos x) 3)

lemma half_sq (x) : s.half x ^ 2 = scale x ^ 3 :=
  Real.sq_sqrt (pow_pos (scale_pos x) 3).le

lemma contDiff_scale : ContDiff ℝ ∞ scale :=
  contDiff_const.mul ((sph.contDiff_factor _).comp (contDiff_id.const_smul (16 : ℝ)))

lemma contDiff_half : ContDiff ℝ ∞ s.half :=
  (contDiff_scale.pow 3).sqrt fun x => (pow_pos (scale_pos x) 3).ne'

lemma det_cot (x) : |(s.cot x).det| = s.half x ^ 2 := by
  apply (sq_eq_sq₀ (abs_nonneg _) (sq_nonneg _)).mp
  have h := congrArg Matrix.det (orthogonal s x)
  rw [det_mul, det_transpose, det_smul, det_one, mul_one, Fintype.card_fin] at h
  rw [half_sq, sq_abs, sq, h, ← pow_mul, mul_comm, pow_mul]

lemma scaled_freq (x) : scale x ^ 2 • s.freq x = (s.cot x)ᵀ := by
  have h := congrArg (s.freq x * ·) (orthogonal s x)
  rw [← Matrix.mul_assoc, (sheet s).freq_cot, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h
  exact h.symm

lemma factor_pt (x) :
    1 + sph.sign s.plus * (s.pt x).1 2 = sph.factor ((16 : ℝ) • x) :=
  sph.denom_param s.plus ((16 : ℝ) • x)

private lemma vanishes {p : S3} (hp : S3.z p = 1) : p.1 2 = 0 := by
  have h := p.2
  change p.1 3 = 1 at hp
  rw [dotProduct, Fin.sum_univ_four, hp] at h
  nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]

lemma freq_north {x : V 3} (h : S3.z (s.pt x) = 1) (ξ : V 3) :
    rad (s.freq x *ᵥ ξ) = rad ξ / 16 := by
  have e : scale x = 16 := by
    rw [scale, ← factor_pt s, vanishes h, mul_zero, add_zero, mul_one]
  have hd := dot_cot s x ξ ξ
  rw [← scaled_freq, smul_mulVec, dotProduct_smul, smul_dotProduct, e] at hd
  simp only [smul_eq_mul] at hd
  apply (sq_eq_sq₀ (rad_nonneg _) (div_nonneg (rad_nonneg _) (by norm_num))).mp
  rw [div_pow, rad_sq, rad_sq]
  linarith

/-! ### Rational coordinates, finite divided differences -/

def den (p : S3) := 1 + sph.sign s.plus * p.1 2

lemma den_pt (x) : 0 < den s (s.pt x) := by
  rw [den, factor_pt]
  exact sph.factor_pos _

lemma valid_iff (p : S3) : s.valid p ↔ den s p ≠ 0 := sph.mem_stereo_source _

def ind : Fin 3 → Fin 4 := arr3 0 1 3

lemma loc_app (p : S3) (j : Fin 3) :
    s.loc p j = 16⁻¹ * p.1 (ind j) / den s p := by
  have h : (swap p).1 j.castSucc = p.1 (ind j) := by fin_cases j <;> rfl
  change (16 : ℝ)⁻¹ * ((den s p)⁻¹ * (swap p).1 j.castSucc) = _
  rw [h, div_eq_mul_inv, mul_comm (den s p)⁻¹, mul_assoc]

lemma measurable_loc : Measurable s.loc := by
  apply Measurable.of_eval
  intro j
  simp only [loc_app, den]
  have h (i : Fin 4) : Measurable (fun p : S3 => p.1 i) :=
    ((continuous_apply i).comp continuous_subtype_val).measurable
  exact (measurable_const.mul (h _)).div (measurable_const.add (measurable_const.mul (h _)))

lemma z_pt (x) :
    S3.z (s.pt x) = sph.factor ((16 : ℝ) • x) * (16 * x 2) :=
  sph.param_castSucc s.plus ((16 : ℝ) • x) 2

lemma cd_pos : ContDiff ℝ ∞ (sph.incl ∘ s.pt) :=
  cd_flat_iff.mp ((sph.cd_incl _).comp (sheet s).cd_pt)

private def Res (f : V 3 → V 3 → ℝ) :=
  ∃ (n : ℕ) (u v : Fin n → V 3 → ℝ) (a : Fin n → Fin 4),
    (∀ i, ContDiff ℝ ∞ (u i) ∧ ContDiff ℝ ∞ (v i)) ∧
    ∀ x y, f x y = ∑ i, u i x * v i y * ((s.pt x).1 (a i) - (s.pt y).1 (a i))

private lemma Res.add {s} {f g} (hf : Res s f) (hg : Res s g) :
    Res s (fun x y => f x y + g x y) := by
  obtain ⟨m,u,v,a,hu,he⟩ := hf
  obtain ⟨n,w,z,b,hw,hd⟩ := hg
  refine ⟨m+n, Fin.append u w, Fin.append v z, Fin.append a b, ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · simpa using hu
    · simpa using hw
  · intro x y
    simp [Fin.sum_univ_add, he, hd]

private lemma Res.mul {s} {f} {g h : V 3 → ℝ} (hf : Res s f)
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    Res s (fun x y => g x * h y * f x y) := by
  obtain ⟨n,u,v,a,hu,he⟩ := hf
  refine ⟨n, fun i => g * u i, fun i => h * v i, a, fun i =>
    ⟨hg.mul (hu i).1, hh.mul (hu i).2⟩, ?_⟩
  intro x y
  dsimp only [Pi.mul_apply]
  rw [he, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private structure Rat (f : V 3 → ℝ) : Prop where
  cd : ContDiff ℝ ∞ f
  res : Res s (fun x y => f x - f y)

namespace Rat

variable {s} {f g : V 3 → ℝ}

private lemma lin (L : V 4 →L[ℝ] ℝ) : Rat s (fun x => L (s.pt x).1) := by
  refine ⟨L.contDiff.comp (cd_pos s), 4, (fun i _ => L (Pi.single i 1)), fun _ _ => 1,
    id, (fun _ => ⟨contDiff_const, contDiff_const⟩), fun x y => ?_⟩
  dsimp only
  rw [← map_sub, ← Finset.univ_sum_single ((s.pt x).1 - (s.pt y).1), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, id_eq, mul_one]
  rw [mul_comm, ← smul_eq_mul, ← map_smul]
  apply congrArg L
  funext j
  simp [Pi.single_apply]

private lemma const (c : ℝ) : Rat s (fun _ => c) :=
  ⟨contDiff_const, 0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩

private lemma add (hf : Rat s f) (hg : Rat s g) : Rat s (fun x => f x + g x) := by
  refine ⟨hf.cd.add hg.cd, ?_⟩
  convert hf.res.add hg.res using 1; ext; ring

private lemma mul (hf : Rat s f) (hg : Rat s g) : Rat s (fun x => f x * g x) := by
  have ho : ContDiff ℝ ∞ (fun _ : V 3 => (1 : ℝ)) := contDiff_const
  refine ⟨hf.cd.mul hg.cd, ?_⟩
  convert (hf.res.mul ho hg.cd).add (hg.res.mul hf.cd ho) using 1; ext; ring
private lemma inv (hf : Rat s f) (hn : ∀ x, f x ≠ 0) : Rat s (fun x => (f x)⁻¹) := by
  have hd : ContDiff ℝ ∞ (fun x => (f x)⁻¹) := hf.cd.inv hn
  refine ⟨hd, ?_⟩
  convert hf.res.mul hd.neg hd using 1
  ext x y
  field_simp [hn]
  ring

end Rat

private def linD (L : V 4 →L[ℝ] ℝ) (p : S3) := L (sph.incl p)

private def numL (j : Fin 3) : V 4 →L[ℝ] ℝ :=
  (16 : ℝ)⁻¹ • ContinuousLinearMap.proj (ind j)

private def denL : V 4 →L[ℝ] ℝ :=
  sph.sign s.plus • ContinuousLinearMap.proj 2

private lemma den_rat : Rat s (den s ∘ s.pt) :=
  (Rat.const 1).add (Rat.lin (denL s))

private lemma den_inv : Rat s (fun x => (den s (s.pt x))⁻¹) :=
  (den_rat s).inv (fun x => (den_pt s x).ne')

private lemma coord_rat (j) : Rat s (fun x => x j) := by
  convert (Rat.lin (numL j)).mul (den_inv s) using 1
  ext x
  change x j = 16⁻¹ * (s.pt x).1 (ind j) * _
  simpa only [(sheet s).loc_pt, div_eq_mul_inv] using loc_app s (s.pt x) j

lemma coord_diff (j) : s.Separates (fun x => x j) :=
  (coord_rat s j).res

private lemma cm_lin (L : V 4 →L[ℝ] ℝ) (p : S3) : CmAt S3 1 (linD L) p :=
  (sph.cm_incl.cmAt).postcomp L.contDiff.contDiffAt

private lemma linD_rat (L : V 4 →L[ℝ] ℝ) (i) :
    Rat s (fun x => Qderiv i (linD L) (s.pt x)) := by
  convert Rat.lin (L.comp (mulQL (packQ (Pi.single i 1) 0))) using 1
  ext x
  change frD S3 S3.frame i (fun p => L (sph.incl p)) _ = _
  rw [frD_clm _ sph.cm_incl.cmAt, ← Qderiv, Qderiv_incl]
  rfl

private lemma freq_rat (i j) : Rat s (fun x => s.freq x i j) := by
  convert ((linD_rat s (numL j) i).add ((Rat.const (-1)).mul
    ((coord_rat s j).mul (linD_rat s (denL s) i)))).mul (den_inv s) using 1
  ext x
  have he : linD (numL j) =ᶠ[𝓝 (s.pt x)] fun p => s.loc p j * (1 + linD (denL s) p) := by
    filter_upwards [(sheet s).isOpen_valid.mem_nhds ((sheet s).valid_pt x)] with p hp
    change (16 : ℝ)⁻¹ * p.1 (ind j) = s.loc p j * den s p
    rw [loc_app, div_mul_cancel₀ _ ((valid_iff s p).mp hp)]
  have hd := cm_lin (denL s) (s.pt x)
  have hc := ((sheet s).cdAt_loc ((sheet s).valid_pt x)).cmAt.one.apply j
  unfold Qderiv
  rw [frD_congr _ _ he, frD_mul _ hc (cmAt_const.add hd), frD_add _ cmAt_const hd,
    frD_const, zero_add, (sheet s).deriv_loc, (sheet s).loc_pt,
    show 1 + linD (denL s) (s.pt x) = den s (s.pt x) from rfl]
  field_simp [(den_pt s x).ne']
  ring

lemma freq_diff (i j) : s.Separates (fun x => s.freq x i j) :=
  (freq_rat s i j).res

/-! ### Metric coverage -/

private lemma pose {p : S3} {r : ℝ} (hr : 0 ≤ r) (he : 1/16 ≤ r * den s p) :
    s.valid p ∧ ‖s.loc p‖ ≤ r := by
  have hd : 0 < den s p := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hr h]
  refine ⟨(valid_iff s p).mpr hd.ne', (pi_norm_le_iff_of_nonneg hr).mpr fun j => ?_⟩
  rw [loc_app, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hd,
    abs_of_pos (by norm_num : (0:ℝ)<16⁻¹), div_le_iff₀ hd]
  linarith [sph.abs_le_one p (ind j)]

lemma valid_of_facing (p : S3) (hp : 0 ≤ sph.sign s.plus * p.1 2) :
    s.valid p ∧ ‖s.loc p‖ ≤ 1/16 :=
  pose s (by norm_num) (by unfold den; linarith)

lemma near_facing (p : S3) (hp : 0 ≤ sph.sign s.plus * p.1 2)
    (q : S3) (hq : dist p q ≤ 1/100) : s.valid q ∧ ‖s.loc q‖ ≤ 1/10 := by
  apply pose s (by norm_num)
  have hi : |p.1 2 - q.1 2| ≤ (1:ℝ)/100 := by
    apply (norm_le_pi_norm (p.1-q.1) 2).trans
    rwa [← dist_eq_norm]
  unfold den
  unfold sph.sign at *
  split_ifs at * <;> linarith [(abs_le.mp hi).1, (abs_le.mp hi).2]

lemma cover_mesh (p : S3) :
    ∃ i, (spChart i).valid p ∧ ‖(spChart i).loc p‖ ≤ 1/16 := by
  rcases le_total 0 (p.1 2) with h | h
  · exact ⟨true, valid_of_facing _ _ (by simpa [spChart, sph.sign])⟩
  · exact ⟨false, valid_of_facing _ _ (by simpa [spChart, sph.sign])⟩

lemma cover (p : S3) : ∃ (s : SPatch) (x : V 3), ‖x‖ ≤ 1/16 ∧ s.pt x = p := by
  obtain ⟨i,hv,h⟩ := cover_mesh p
  exact ⟨spChart i, _, h, (sheet _).pt_loc hv⟩

lemma both {P : SPatch → ℝ → Prop}
    (h : ∀ s, ∃ C : ℝ, 0 < C ∧ P s C) (m : ∀ s, Monotone (P s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ s, P s C := by
  obtain ⟨C, hc, ht⟩ := h ⟨true⟩
  obtain ⟨D, hd, hf⟩ := h ⟨false⟩
  refine ⟨max C D, hc.trans_le (le_max_left ..), ?_⟩
  rintro ⟨_|_⟩
  · exact m _ (le_max_right ..) hf
  · exact m _ (le_max_left ..) ht

lemma near_pt {a b : ℝ} (hab : a < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (s : SPatch) x, ‖x‖ ≤ a →
      ∀ q, dist (s.pt x) q ≤ ε → s.valid q ∧ ‖s.loc q‖ < b := by
  have h (s : SPatch) : ∃ ε : ℝ, 0 < ε ∧ ∀ x, ‖x‖ ≤ a →
      ∀ q, dist (s.pt x) q < ε → s.valid q ∧ ‖s.loc q‖ < b := by
    have ho : IsOpen {q | s.valid q ∧ ‖s.loc q‖ < b} :=
      isOpen_iff_mem_nhds.mpr fun p hp => inter_mem ((sheet s).isOpen_valid.mem_nhds hp.1)
        (((sheet s).cdAt_loc hp.1).continuousAt.norm (gt_mem_nhds hp.2))
    obtain ⟨ε, he, hh⟩ := ((isCompact_closedBall 0 a).image (sheet s).cd_pt.continuous
      ).exists_thickening_subset_open ho (by
        rintro _ ⟨x,hx,rfl⟩
        exact ⟨(sheet s).valid_pt _, by rw [(sheet s).loc_pt]
                                        exact (mem_closedBall_zero_iff.mp hx).trans_lt hab⟩)
    exact ⟨ε, he, fun x hx q hq => hh (Metric.mem_thickening_iff.mpr
      ⟨_, ⟨x, mem_closedBall_zero_iff.mpr hx, rfl⟩, (dist_comm ..).trans_lt hq⟩)⟩
  obtain ⟨ε,hε,f⟩ := h ⟨false⟩
  obtain ⟨δ,hδ,t⟩ := h ⟨true⟩
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hε hδ)
  refine ⟨r, hr, ?_⟩
  rintro ⟨_|_⟩ x hx q hq
  · exact f _ hx _ (hq.trans_lt (lt_min_iff.mp hr').1)
  · exact t _ hx _ (hq.trans_lt (lt_min_iff.mp hr').2)

private lemma loc_lip {K : Set S3} (hk : IsCompact K) (hv : ∀ p ∈ K, s.valid p) :
    ∃ C, LipschitzOnWith C s.loc K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  intro p hp
  have he := sph.contDiffAt_proj s.plus 1 ((sph.mem_stereo_source _).mp (hv p hp))
  have hd := (he.comp p.1 swapL.contDiff.contDiffAt).const_smul (16 : ℝ)⁻¹
  obtain ⟨C, U, hu, h⟩ := hd.exists_lipschitzOnWith
  refine ⟨C, sph.incl ⁻¹' U, mem_nhdsWithin_of_mem_nhds
    ((sph.cd_incl 1 p).continuousAt hu), ?_⟩
  intro x hx y hy
  exact h (show x.1 ∈ _ from hx) (show y.1 ∈ _ from hy)

lemma dist_pt (r : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (s : SPatch) (x y : V 3),
    ‖x‖ ≤ r → ‖y‖ ≤ r →
      dist (s.pt x) (s.pt y) ≤ C * ‖x - y‖ ∧ ‖x - y‖ ≤ C * dist (s.pt x) (s.pt y) := by
  apply both
  · intro s
    have hk := isCompact_closedBall (0 : V 3) r
    obtain ⟨A, ha⟩ := (cd_pos s).contDiffOn.exists_lipschitzOnWith (by simp)
      (convex_closedBall ..) hk
    obtain ⟨B, hb⟩ := loc_lip s (hk.image (sheet s).cd_pt.continuous) (by
      rintro _ ⟨x, -, rfl⟩; exact (sheet s).valid_pt x)
    refine ⟨A+B+1, by positivity, fun x y hx hy => ?_⟩
    rw [← dist_eq_norm]
    rw [← mem_closedBall_zero_iff] at hx hy
    have ht := hb.dist_le_mul _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [(sheet s).loc_pt, (sheet s).loc_pt] at ht
    exact ⟨(ha.dist_le_mul _ hx _ hy).trans
      (mul_le_mul_of_nonneg_right (by linarith [B.coe_nonneg]) dist_nonneg),
      ht.trans (mul_le_mul_of_nonneg_right (by linarith [A.coe_nonneg]) dist_nonneg)⟩
  · intro s C D h he x y hx hy
    obtain ⟨a,b⟩ := he _ _ hx hy
    exact ⟨a.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)),
      b.trans (mul_le_mul_of_nonneg_right h dist_nonneg)⟩

private lemma taylor (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : SPatch) x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖(s.pt y).1 - (s.pt x).1 - S3.basisAt (s.pt x) ((s.cot x)ᵀ *ᵥ (y - x))‖ ≤
        C * ‖y - x‖ ^ 2 := by
  apply both
  · intro s
    have hd : ContDiff ℝ ∞ (fderiv ℝ (sph.incl ∘ s.pt)) :=
      (cd_pos s).fderiv_right (by simp)
    obtain ⟨B, hb⟩ := hd.contDiffOn.exists_lipschitzOnWith (by simp)
      (convex_closedBall ..) (isCompact_closedBall 0 r)
    refine ⟨B+1, by positivity, fun x y hx hy => ?_⟩
    rw [← mem_closedBall_zero_iff] at hx hy
    rw [basis_cot, sq, ← mul_assoc]
    have hk := (convex_closedBall (0 : V 3) r).inter (convex_closedBall x ‖y-x‖)
    refine hk.norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => (cd_pos s).differentiable (by simp) z) ?_ ⟨hx, by simp⟩
      ⟨hy, by simp [dist_eq_norm]⟩
    intro z hz
    rw [← dist_eq_norm]
    exact (hb.dist_le_mul _ hz.1 _ hx).trans
      (mul_le_mul (by linarith) hz.2 dist_nonneg (by positivity))
  · intro s C D h he x y hx hy
    exact (he _ _ hx hy).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))

private lemma mul_bound (v : V 4) (p : S3) :
    ‖mulQ v p.1‖ ≤ 2 * ‖v‖ := by
  refine (norm_le_rad _).trans ?_
  rw [rad, dot_mulQ, p.2, mul_one, ← rad]
  have h := rad_le v
  norm_num at h
  rw [show (4:ℝ)=2^2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  exact h

private lemma im_bound (v : V 3) (p q : S3) :
    ‖v - imQ q.1‖ ≤ 2 * ‖(q*p).1 - p.1 - S3.basisAt p v‖ := by
  rw [norm_sub_rev]
  apply le_trans _ (mul_bound _ p⁻¹)
  rw [sub_mulQ, sub_mulQ, S3.mulQ_inv_basis, ← S3.val_mul, ← S3.val_mul,
    mul_inv_cancel_right, mul_inv_cancel, S3.val_one]
  have h (w : V 4) : ‖imQ w‖ ≤ ‖w‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm w i.castSucc
  apply le_trans _ (h _)
  change _ ≤ ‖imQ q.1 - imQ (packQ 0 1) - imQ (packQ v 0)‖
  rw [imQ_packQ, imQ_packQ, sub_zero]

lemma loc_mul : ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ (s : SPatch) (x : V 3), ‖x‖ ≤ 25/64 →
    ∀ q : S3, dist q 1 ≤ ε →
      s.valid (q * s.pt x) ∧
      ‖(s.cot x)ᵀ *ᵥ (s.loc (q * s.pt x) - x) - imQ q.1‖ ≤ C * dist q 1 ^ 2 := by
  obtain ⟨A, hA, ha⟩ := dist_pt 1
  obtain ⟨B, hB, hb⟩ := taylor 1
  obtain ⟨δ, hδ, hd⟩ := near_pt (by norm_num : (25 : ℝ)/64 < 1)
  refine ⟨2 * B * (A*2)^2, by positivity, δ/2, by positivity, fun s x hx q hq => ?_⟩
  have hf := mul_bound (q.1 - (1:S3).1) (s.pt x)
  rw [sub_mulQ, ← S3.val_mul, ← S3.val_mul, one_mul, ← dist_eq_norm, ← dist_eq_norm] at hf
  change dist (q*s.pt x) (s.pt x) ≤ 2 * dist q 1 at hf
  obtain ⟨hv, hy⟩ := hd s x hx _ ((dist_comm ..).trans_le (hf.trans (by linarith)))
  refine ⟨hv, (im_bound _ (s.pt x) q).trans ?_⟩
  have hx' := hx.trans (by norm_num : (25:ℝ)/64 ≤ 1)
  have ht := hb s _ _ hx' hy.le
  have hl := (ha s _ _ hy.le hx').2
  rw [(sheet s).pt_loc hv] at ht hl
  rw [mul_assoc (2 * B), ← mul_pow, mul_assoc 2, mul_assoc A]
  gcongr
  refine ht.trans ?_
  gcongr
  exact hl.trans (by gcongr)

end Stereo

theorem provideVertex : Null.Core.VertexAPI :=
  ⟨Stereo.freq_north⟩

/-! ## Spacetime sheet -/

namespace Tube

open Patch

lemma block_prod (a) (A) : block a A = prodMat (a • (1 : Mat 1 1)) A := by
  have hz : (0 : Fin 4) = Fin.castAdd 3 (0 : Fin 1) := rfl
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
    <;> simp only [block, of_apply, vecT_zero, vecT_succ, Pi.zero_apply]
  · rw [hz, prodMat_left_left, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
  · rw [hz, ← cyl_succ, prodMat_left_right]
  · rw [hz, ← cyl_succ, prodMat_right_left]
  · rw [← cyl_succ, ← cyl_succ, prodMat_right_right]

lemma block_mul (a b) (A B) : block a A * block b B = block (a*b) (A*B) := by
  rw [block_prod, block_prod, block_prod, prodMat_mul, Matrix.smul_mul,
    Matrix.one_mul, smul_smul]

lemma block_transpose (a) (A) : (block a A)ᵀ = block a Aᵀ := by
  rw [block_prod, block_prod, prodMat_transpose, transpose_smul, transpose_one]

def target (t : ℝ) (x : V 1) := t + 8 * x 0

def coord (t : ℝ) (x : ℝ) : V 1 := fun _ => (x-t)/8

lemma cd_coord (t) : Cd line (flat 1) ∞ (coord t) :=
  (cd_iff_contDiff line (flat 1)).mpr
    (contDiff_pi.mpr fun _ => (contDiff_id.sub contDiff_const).div_const _)

lemma cd_target (t) : Cd (flat 1) line ∞ (target t) :=
  (cd_iff_contDiff (flat 1) line).mpr (by unfold target; fun_prop)

lemma jac_target (t x) :
    jac (flat 1) line (target t) x = (8 : ℝ) • (1 : Mat 1 1) := by
  have hd : HasFDerivAt (target t)
      ((8 : ℝ) • ContinuousLinearMap.proj (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt.const_smul
      (8 : ℝ)).const_add t
  apply ext_of_mulVec_single
  intro i
  rw [jac_mulVec, hd.fderiv, linChart_symm_flat, linChart_line, smul_mulVec, one_mulVec]
  funext j
  obtain rfl : j = 0 := Subsingleton.elim ..
  rfl

variable (s : Patch)

lemma pt_eq : s.pt = Prod.map (target s.t) s.sp.pt ∘ (vprod 1 3).symm := by
  funext x; rw [Function.comp_apply, vprod13_symm]; rfl

lemma cd_map :
    Cd (flat 1 ×ᵐ flat 3) ESU ∞ (Prod.map (target s.t) s.sp.pt) :=
  fun x => (cd_target _ _).prodMap x ((Stereo.sheet s.sp).cd_pt _)

lemma map : Map ESU s.valid s.pt s.loc where
  valid_pt x := (Stereo.sheet _).valid_pt _
  loc_pt x := by
    simp only [pt, loc, (Stereo.sheet s.sp).loc_pt]
    rw [show (s.t + 8 * x 0 - s.t) / 8 = x 0 by ring, vecT_space]
  pt_loc {p} hp := by
    simp only [pt, loc, vecT_zero, space_vecT, (Stereo.sheet s.sp).pt_loc hp]
    exact Prod.ext (by dsimp; ring) rfl
  isOpen_valid := (Stereo.sheet _).isOpen_valid.preimage continuous_snd
  cd_pt := by rw [pt_eq]; exact (cd_map s).comp cd_vprod_symm
  cdAt_loc {p} hp := by
    rw [show s.loc = vprod 1 3 ∘ Prod.map (coord s.t) s.sp.loc by
      funext q; rw [Function.comp_apply, vprod13]; rfl]
    exact (cd_vprod _).comp p
      ((cd_coord _ _).prodMap p ((Stereo.sheet s.sp).cdAt_loc hp))

lemma sheet : Sheet ESU ESU.frame ESU.coframe s.valid s.pt s.loc s.freq s.cot := by
  refine Sheet.of_cot (map s) ESU.isDFrame ?_ ?_
  · intro x
    change ESU.spatialBlock (S3.coframe (s.sp.pt (space x))) * _ = _
    let v := (vprod 1 3).symm x
    rw [pt_eq, jac_comp (M := flat (1+3)) (N := flat 1 ×ᵐ flat 3) (P := ESU)
        (g := Prod.map (target s.t) s.sp.pt) (f := (vprod 1 3).symm) x
        ((cd_map s v).of_le lt1) (cd_vprod_symm x),
      jac_vprod_symm, Matrix.mul_one,
      jac_prodMap (M := flat 1) (N := flat 3) (P := line) (Q := S3)
        (f := target s.t) (g := s.sp.pt) v
        ((cd_target _ _).of_le lt1) (((Stereo.sheet s.sp).cd_pt _).of_le lt1),
      jac_target, ESU.spatialBlock_eq, prodMat_mul, Matrix.one_mul]
    rw [show v.2 = space x from congrArg Prod.snd (vprod13_symm x),
      (Stereo.sheet s.sp).jac_pt, cot, block_transpose, block_prod]
  · intro x
    rw [freq, cot, block_mul, (Stereo.sheet s.sp).freq_cot,
      inv_mul_cancel₀ (by norm_num)]
    exact ESU.spatialBlock_one

lemma half_pos (x) : 0 < s.half x :=
  mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Stereo.half_pos _ _)

lemma det_cot (x) : |(s.cot x).det| = s.half x ^ 2 := by
  rw [cot, block_prod, prodMat_det, Matrix.det_smul, det_one, Fintype.card_fin,
    pow_one, mul_one, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<8), Stereo.det_cot,
    half, mul_pow, Real.sq_sqrt (by norm_num)]

end Tube

/-! ## Reflections -/

lemma norm_eq_abs {x y : V n} (h : ∀ i, |x i| = |y i|) : ‖x‖ = ‖y‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs, h]
    exact norm_le_pi_norm y i
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs, ← h]
    exact norm_le_pi_norm x i

lemma meshCap_eq_abs {x y : V n} (h : ∀ i, |x i| = |y i|) : meshCap x = meshCap y := by
  apply Finset.prod_congr rfl
  intro i _
  rw [← sq_abs (x i), h, sq_abs]

namespace ReflectionS

open SPatch Stereo

def parity : Reflection → V 3
| .wall => arr3 1 1 (-1)
| .inversion => arr3 (-1) (-1) 1

variable (s : SPatch) (r : Reflection)

lemma parity_abs (i) : |parity r i| = 1 := by
  cases r <;> fin_cases i <;> norm_num [parity, arr3]

lemma flip_diag : flipMat r = diagonal (parity r) := by cases r <;> rfl

lemma transpose_flipMat : (flipMat r)ᵀ = flipMat r := by simp [flip_diag]

lemma flip_abs (x i) : |(flipMat r *ᵥ x) i| = |x i| := by
  rw [flip_diag, mulVec_diagonal, abs_mul, parity_abs, one_mul]

lemma flipMat_sq : flipMat r * flipMat r = 1 := by
  rw [flip_diag, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rw [← sq, ← sq_abs, parity_abs, one_pow]

lemma den_flip (p : S3) : den (s.flip r) (r.space p) = den s p := by
  cases r
  · change 1 + sph.sign s.plus * - -p.1 2 = _
    rw [neg_neg]; rfl
  · change 1 + sph.sign (!s.plus) * -p.1 2 = 1 + sph.sign s.plus * p.1 2
    cases s.plus <;> simp [sph.sign]

lemma flip_valid (p : S3) : (s.flip r).valid (r.space p) ↔ s.valid p := by
  rw [valid_iff, valid_iff, den_flip]

lemma flip_loc (p : S3) : (s.flip r).loc (r.space p) = flipMat r *ᵥ s.loc p := by
  ext i
  have h : (r.space p).1 (ind i) = parity r i * p.1 (ind i) := by
    cases r <;> fin_cases i <;> simp [parity]
    · exact neg_neg _
    · exact neg_neg _
    all_goals rfl
  rw [loc_app, flip_diag, mulVec_diagonal, loc_app, den_flip, h]
  ring

lemma flip_pt (x) :
    (s.flip r).pt (flipMat r *ᵥ x) = r.space (s.pt x) := by
  have hp := (sheet _).pt_loc ((flip_valid s r _).mpr ((sheet s).valid_pt x))
  rwa [flip_loc, (sheet s).loc_pt] at hp

lemma cd_space : Cd S3 S3 1 r.space := by
  cases r
  · exact S3.cd_mirror
  · exact S3.cd_inv

lemma jac_space (p : S3) : jac S3 S3 r.space p * S3.frame p =
    S3.frame (r.space p) * Reflection.rot p := by
  cases r
  · exact S3.jac_mirror p
  · exact S3.jac_inv p

private lemma freq_space (x) :
    ((s.flip r).freq (flipMat r *ᵥ x))ᵀ * Reflection.rot (s.pt x) =
      flipMat r * (s.freq x)ᵀ := by
  let L := matCL 3 3 (flipMat r)
  have hL : Cd (flat 3) (flat 3) 1 L := cd_flat_iff.mpr L.contDiff
  have hJ (v) : jac (flat 3) (flat 3) L v = flipMat r := by
    refine ext_of_mulVec_single (fun _ => ?_)
    rw [jac_flat_mulVec, L.hasFDerivAt.fderiv]
    exact matCL_apply _ _
  have he : (s.flip r).loc ∘ r.space = L ∘ s.loc :=
    funext fun p => (flip_loc s r p).trans (matCL_apply _ _).symm
  have hv := (sheet s).valid_pt x
  have hd := ((sheet s).cdAt_loc hv).of_le lt1
  have hd' := ((sheet _).cdAt_loc ((flip_valid s r _).mpr hv)).of_le lt1
  rw [← (sheet _).jac_loc, flip_pt, Matrix.mul_assoc, ← jac_space,
    ← Matrix.mul_assoc, ← jac_comp _ hd' (cd_space r _), he, jac_comp _ (hL _) hd,
    hJ, Matrix.mul_assoc, (sheet s).jac_loc]

lemma flip_freq (x) :
    (s.flip r).freq (flipMat r *ᵥ x) * flipMat r = Reflection.rot (s.pt x) * s.freq x := by
  have h (p : S3) : Reflection.rot p * (Reflection.rot p)ᵀ = 1 := by
    change (-S3.rotate p⁻¹) * (-S3.rotate p⁻¹)ᵀ = _
    rw [transpose_neg, neg_mul_neg, S3.rotate_mul_transpose]
  have he := congrArg transpose (freq_space s r x)
  rw [transpose_mul, transpose_transpose, transpose_mul, transpose_transpose,
    transpose_flipMat] at he
  have h' := congrArg (fun A => Reflection.rot (s.pt x) * A * flipMat r) he
  change Reflection.rot _ * (_ * _) * _ = _ at h'
  rwa [← Matrix.mul_assoc (Reflection.rot _), h, Matrix.one_mul, Matrix.mul_assoc (Reflection.rot _),
    Matrix.mul_assoc, flipMat_sq, Matrix.mul_one] at h'

lemma flip_factor (x) :
    sph.factor ((16:ℝ) • (flipMat r *ᵥ x)) = sph.factor ((16:ℝ) • x) := by
  let s : SPatch := ⟨true⟩
  rw [← factor_pt (s.flip r), flip_pt, ← factor_pt s]
  exact den_flip _ _ _

lemma flip_half (x) : (s.flip r).half (flipMat r *ᵥ x) = s.half x := by
  rw [half, flip_factor]
  rfl

lemma flip_mesh (x) : spMesh (flipMat r *ᵥ x) = spMesh x := by
  rw [spMesh, flip_factor]
  rfl

lemma flip_flip : (s.flip r).flip r = s := by cases s; cases r <;> simp [SPatch.flip, flipPole]

lemma flips : GeoFlipSPatch :=
  ⟨flip_flip, flipMat_sq, transpose_flipMat, fun r x => norm_eq_abs (flip_abs r x),
   flip_pt, flip_half, flip_valid, fun _ _ _ _ => flip_loc _ _ _, flip_freq, flip_mesh,
   fun r x => meshCap_eq_abs (flip_abs r x)⟩

end ReflectionS

namespace ReflectionT

open Patch Tube

lemma flip_block (r) : flipMat r = ESU.spatialBlock (SPatch.flipMat r) := rfl

lemma flip_abs (r x i) : |(flipMat r *ᵥ x) i| = |x i| := by
  rw [flip_block, ESU.spatialBlock_mulVec]
  cases i using Fin.cases
  · rfl
  · rw [vecT_succ, ReflectionS.flip_abs]
    rfl

lemma flips : GeoFlipPatch where
  flip_flip s r := by
    change Patch.mk ((s.sp.flip r).flip r) s.t = s
    rw [ReflectionS.flip_flip]
  flipMat_sq r := by
    rw [flip_block, ← ESU.spatialBlock_mul, ReflectionS.flipMat_sq, ESU.spatialBlock_one]
  transpose_flipMat r := by
    rw [flip_block, ← ESU.spatialBlock_transpose, ReflectionS.transpose_flipMat]
  norm_flipMat r x := norm_eq_abs (flip_abs _ _)
  flip_pt s r x := by
    rw [flip_block, ESU.spatialBlock_mulVec, pt, vecT_zero, space_vecT]
    exact Prod.ext rfl (ReflectionS.flip_pt _ _ _)
  flip_half s r x := by
    rw [flip_block, ESU.spatialBlock_mulVec, half, half, space_vecT]
    exact congrArg _ (ReflectionS.flip_half _ _ _)
  flip_valid s r p := ReflectionS.flip_valid _ _ _
  flip_focus s r p _ := by
    rw [focus, flip_block, focus, ESU.spatialBlock_mulVec_vecT, ← ReflectionS.flip_loc s.sp r]
    rfl
  flip_freq s r x := by
    rw [freq, freq, flip_block, ESU.spatialBlock_mulVec, space_vecT]
    change block _ ((s.sp.flip r).freq _) * block 1 (SPatch.flipMat r) =
      block 1 (Reflection.rot (s.sp.pt (space x))) * _
    rw [block_mul, block_mul, ReflectionS.flip_freq, mul_one, one_mul]
  flip_mesh r x := by
    rw [mesh, flip_block, ESU.spatialBlock_mulVec, vecT_zero, space_vecT, ReflectionS.flip_mesh]
    rfl
  flip_meshCap r x := meshCap_eq_abs (flip_abs _ _)

end ReflectionT

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.Local.provideVertex

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Local
