module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Base
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Energy matrix near a diagonal dissipative structure

This finite-dimensional argument will produce the energy symbol
and dissipation factor required by the Rf system.

At a reference point there is a full algebraic splitting into waves
with distinct imaginary eigenvalues and damped clusters with strictly
negative eigenvalues. Upon perturbation we require extensions of
just the right waves (and imaginary eigenvalues). Then:

* Change coordinates to fix those wave spaces.
* Compute left wave readings by matrix inversion.
* Keep also the damped components in the reference splitting.
* This full reading has dissipative energy. To produce a smooth
  factor for the dissipation, we again use that full splitting:
  we can work with a stack of just the damped readings and use
  a Gram factor near identity. In particular we avoid any choice
  of basis for variable spaces.

All the formulas are smooth near any reference point; that is, no
separate local-in-parameter choices or partition of unity are needed.
The generator here is normalized to unit frequency.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD

open Filter

set_option genSizeOf false
set_option genInjectivity false

/-! ## Matrix tools -/

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η]
  {m : ℕ∞ω} {x : X}

lemma bi_cmatmul :
    Bi (fun A : Matrix ι κ ℂ => fun B : Matrix κ η ℂ => A * B) where
  left _ := ⟨fun _ _ => Matrix.add_mul .., fun _ _ => Matrix.smul_mul ..⟩
  right _ := ⟨fun _ _ => Matrix.mul_add .., fun _ _ => Matrix.mul_smul ..⟩

lemma lin_cconj : Lin (fun A : Matrix ι κ ℂ => Aᴴ) :=
  ⟨Matrix.conjTranspose_add, fun _ _ => Matrix.conjTranspose_smul ..⟩

variable {a : X → Matrix ι κ ℂ}

lemma cd_mul {b : X → Matrix κ η ℂ} (ha : ContDiffAt ℝ m a x) (hb : ContDiffAt ℝ m b x) :
    ContDiffAt ℝ m (fun y => a y * b y) x :=
  bi_cmatmul.cd ha hb

lemma cd_conj (ha : ContDiffAt ℝ m a x) :
    ContDiffAt ℝ m (fun y => (a y)ᴴ) x :=
  lin_cconj.cd ha

lemma cd_entries : ContDiffAt ℝ m a x ↔ ∀ i j, ContDiffAt ℝ m (fun y => a y i j) x :=
  contDiffAt_pi.trans (forall_congr' fun _ => contDiffAt_pi)

variable [DecidableEq ι] {b : X → Matrix ι ι ℂ}

lemma cd_det (hb : ContDiffAt ℝ m b x) :
    ContDiffAt ℝ m (fun y => (b y).det) x := by
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]; exact (cd_entries.mp hb _ _).mul ih

lemma cd_adj (hb : ContDiffAt ℝ m b x) :
    ContDiffAt ℝ m (fun y => (b y).adjugate) x := by
  refine cd_entries.mpr fun i j => ?_
  simp only [Matrix.adjugate_apply]
  refine cd_det (cd_entries.mpr fun k l => ?_)
  by_cases h : k = j
  · simp only [h, Matrix.updateRow_self]; exact contDiffAt_const
  · simp only [Matrix.updateRow_ne h]; exact cd_entries.mp hb _ _

lemma cd_inv (hb : ContDiffAt ℝ m b x) (hn : (b x).det ≠ 0) :
    ContDiffAt ℝ m (fun y => (b y)⁻¹) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact ((cd_det hb).inv hn).smul (cd_adj hb)

lemma ev_inv (hb : ContDiffAt ℝ m b x) (hn : (b x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, (b y).det ≠ 0 :=
  (cd_det hb).continuousAt.eventually_ne hn

end

namespace Fence

/-! ## A Gram factor near identity -/

private lemma quad_inverse {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {B : X → X → X} (h : Bi B) :
    ∃ g : X → X, ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ g y ∧ g y + B (g y) (g y) = y := by
  let f := fun x => x + B x x
  have h0 : f 0 = 0 := by rw [show f 0 = _ from zero_add _, (h.left 0).zero]
  have cd : ContDiffAt ℝ ω f 0 := contDiffAt_id.add (h.cd contDiffAt_id contDiffAt_id)
  have hb : IsBoundedBilinearMap ℝ (fun p : X × X => B p.1 p.2) :=
    h.cl.isBoundedBilinearMap
  have dh : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ X : X →L[ℝ] X) 0 := by
    have di := hasFDerivAt_id (𝕜 := ℝ) (0 : X)
    refine (di.add ((hb.hasFDerivAt _).comp _ (di.prodMk di))).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    rw [add_apply, ContinuousLinearMap.comp_apply, hb.deriv_apply]
    change v + (B 0 v + B v 0) = v
    rw [(h.left v).zero, (h.right v).zero, add_zero, add_zero]
  have hn : (ω : ℕ∞ω) ≠ 0 := by decide
  refine ⟨cd.localInverse dh hn, ?_⟩
  rw [← congrArg nhds h0]
  exact (((cd.to_localInverse dh hn).eventually (by decide)).mono
    (fun _ h => h.of_le le_top)).and (cd.hasStrictFDerivAt' dh hn).eventually_right_inverse

abbrev Sq (α : Type) := Matrix α α ℂ

section

variable {α : Type} [Fintype α] [DecidableEq α]
private lemma half_add_half : (2:ℝ)⁻¹ + 2⁻¹ = 1 := by norm_num

private lemma gram_aux {X Y : Sq α} (h : X + (2:ℝ)⁻¹ • (Xᴴ * X) = Y) :
    (1+X)ᴴ * (1+X) = 1 + (Y + Yᴴ) := by
  rw [← h, Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, star_trivial,
    Matrix.conjTranspose_one, add_mul, one_mul, mul_add, mul_one, add_add_add_comm X _ Xᴴ,
    ← add_smul, half_add_half, one_smul, add_assoc, add_assoc X]

lemma gram_exists : ∃ g : Sq α → Sq α, ∀ᶠ y in 𝓝 0,
    ContDiffAt ℝ ∞ g y ∧ (g y)ᴴ * g y = 1 + (y + yᴴ) := by
  have h : Bi (fun X Y : Sq α => (2:ℝ)⁻¹ • (Xᴴ * Y)) :=
    ⟨fun _ => ((bi_cmatmul.left _).comp lin_cconj).smul _, fun _ => (bi_cmatmul.right _).smul _⟩
  obtain ⟨g,hg⟩ := quad_inverse h
  exact ⟨fun y => 1 + g y, hg.mono fun _ ⟨h₁,h₂⟩ => ⟨contDiffAt_const.add h₁, gram_aux h₂⟩⟩

def gram : Sq α → Sq α := gram_exists.choose

def GramOK (y : Sq α) : Prop := ∀ᶠ z in 𝓝 y,
  ContDiffAt ℝ ∞ gram z ∧ (gram z)ᴴ * gram z = 1 + (z + zᴴ)

lemma gram_zero : GramOK (0 : Sq α) := gram_exists.choose_spec

end

/-! ## Stacks -/

section

variable {α β ι κ : Type}

def stack (A : α → Matrix β ι ℂ) : Matrix (α × β) ι ℂ :=
  Matrix.of fun p i => A p.1 p.2 i

def across (A : α → Matrix ι β ℂ) : Matrix ι (α × β) ℂ :=
  Matrix.of fun i p => A p.1 i p.2

lemma stack_mul [Fintype ι] (A : α → Matrix β ι ℂ) (B : Matrix ι κ ℂ) :
    stack A * B = stack (fun i => A i * B) := rfl

lemma conj_stack (A : α → Matrix β ι ℂ) :
    (stack A)ᴴ = across (fun i => (A i)ᴴ) := rfl

lemma stack_zero : stack (0 : α → Matrix β ι ℂ) = 0 := rfl

variable [Fintype α] [Fintype β]

lemma across_stack (A : α → Matrix ι β ℂ) (B : α → Matrix β κ ℂ) :
    across A * stack B = ∑ i, A i * B i := by
  ext : 2
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  rfl

lemma cd_stack {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    [Fintype ι] {A : X → α → Matrix β ι ℂ}
    (h : ∀ i, ContDiffAt ℝ ∞ (fun z => A z i) x) :
    ContDiffAt ℝ ∞ (fun z => stack (A z)) x :=
  cd_entries.mpr fun p j => cd_entries.mp (h p.1) p.2 j

end

abbrev Cluster := Bool ⊕ Bool

def rate (d : Bool) : ℝ := if d then 2 else 1
lemma rate_pos (d) : 0 < rate d := by cases d; exact one_pos; exact zero_lt_two

def c (d : Bool) := Real.sqrt ((2:ℝ)⁻¹ / rate d)
lemma c_pos (d) : 0 < c d :=
  Real.sqrt_pos.mpr (div_pos (inv_pos.mpr zero_lt_two) (rate_pos d))
lemma cc_rate (d) : c d * c d * rate d = (2:ℝ)⁻¹ := by
  rw [c, Real.mul_self_sqrt (div_pos (inv_pos.mpr zero_lt_two) (rate_pos d)).le,
    div_mul_cancel₀ _ (rate_pos d).ne']

structure Config (α : Type) where
  /-- Reference splitting. -/
  proj : Cluster → Sq α
  /-- Change of coordinates taking the waves of the reference splitting
  to actual waves. -/
  T : Sq α
  G : Sq α
  phase : Bool → ℝ

namespace Config

variable {α : Type} [Fintype α] [DecidableEq α]

section
variable (f : Config α)

def val (σ : Bool) : ℂ := Complex.I * f.phase σ

def eig : Cluster → ℂ := Sum.elim f.val (fun d => -(rate d : ℂ))

structure Splits : Prop where
  total : ∑ i, f.proj i = 1
  idem (i) : f.proj i * f.proj i = f.proj i
  orth {i j} : i ≠ j → f.proj i * f.proj j = 0

structure Works : Prop extends f.Splits where
  right (σ) : f.G * (f.T * f.proj (.inl σ)) = f.val σ • (f.T * f.proj (.inl σ))

structure Base : Prop extends f.Splits where
  T : f.T = 1
  inj : Function.Injective f.phase
  diag (i) : f.G * f.proj i = f.eig i • f.proj i

abbrev P (σ) := f.proj (.inl σ)
abbrev Q (d) := f.proj (.inr d)

def D := f.T⁻¹ * f.G * f.T

def gap (σ : Bool) := f.D - f.val σ • (1 : Sq α) + f.P σ

def wave (σ) := f.P σ * (f.gap σ)⁻¹ * f.T⁻¹

def damp (d) := f.Q d * f.T⁻¹

def read : Cluster → Sq α :=
  Sum.elim f.wave (fun d => c d • f.damp d)

/-- Energy factor. -/
def R := stack f.read

def recover : Matrix α (Cluster × α) ℂ :=
  across (Sum.elim (fun _ => 1) (fun d => (c d)⁻¹ • 1))

def inv := (recover * f.R)⁻¹ * recover

def error (d) := -(c d * c d) • (f.Q d * f.D + rate d • f.Q d)

def correction : Sq (Bool × α) :=
  stack f.error * across (fun _ => 1)

/-- Dissipation factor. -/
def loss := gram f.correction * stack f.damp

/-- Open conditions, used for uniform choices of neighborhood. -/
structure Clear : Prop where
  t : f.T.det ≠ 0
  gap (σ) : (f.gap σ).det ≠ 0
  recover : (recover * f.R).det ≠ 0
  gram : GramOK f.correction

end

variable {f : Config α}

/-! ## At a reference point all inversions work -/

namespace Base
variable (h : f.Base)
include h

lemma works : f.Works :=
  ⟨h.toSplits, fun _ => by rw [h.T, one_mul]; exact h.diag _⟩

lemma diag' (i) : f.proj i * f.G = f.eig i • f.proj i := by
  rw [← mul_one (f.proj i * _), ← h.total, Finset.mul_sum]
  simp only [mul_assoc, h.diag, Matrix.mul_smul]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i), h.idem]
  exact fun j _ hji => by rw [h.orth hji.symm, smul_zero]

lemma D : f.D = f.G := by rw [Config.D, h.T, inv_one, one_mul, mul_one]

lemma error : f.error = 0 := by
  funext d
  rw [Config.error, h.D, h.diag']
  change _ • (-(rate d : ℂ) • _ + _) = 0
  rw [neg_smul (rate d : ℂ), Complex.coe_smul, neg_add_cancel, smul_zero]

lemma correction : f.correction = 0 := by
  rw [Config.correction, h.error, stack_zero, Matrix.zero_mul]

lemma sep {σ} {j : Cluster} (hj : j ≠ .inl σ) : f.eig j ≠ f.val σ := by
  intro eq
  cases j with
  | inl τ =>
    have : (f.phase τ : ℂ) = f.phase σ :=
      mul_left_cancel₀ Complex.I_ne_zero eq
    exact hj (congrArg _ (h.inj (Complex.ofReal_injective this)))
  | inr d =>
    change -(rate d : ℂ) = Complex.I * (f.phase σ : ℂ) at eq
    have := congrArg Complex.re eq
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, neg_eq_zero] at this
    exact (rate_pos d).ne' this

lemma gap (σ) : (f.gap σ).det ≠ 0 := by
  have hx (j) : ∃ B, f.gap σ * B = f.proj j := by
    rw [Config.gap, h.D]
    by_cases hj : j = .inl σ
    · subst j
      refine ⟨f.P σ, ?_⟩
      rw [add_mul, sub_mul, h.diag, Matrix.smul_mul, one_mul, h.idem]
      simp only [P, eig, Sum.elim_inl, sub_self, zero_add]
    · refine ⟨(f.eig j - f.val σ)⁻¹ • f.proj j, ?_⟩
      rw [Matrix.mul_smul, add_mul, sub_mul, h.diag, Matrix.smul_mul, one_mul,
        h.orth (Ne.symm hj), add_zero, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr (h.sep hj))]
  choose B hB using hx
  exact Matrix.det_ne_zero_of_right_inverse (B := ∑ j, B j)
    (by rw [Finset.mul_sum]; simp only [hB, h.total])

lemma wave (σ) : f.wave σ = f.P σ := by
  have e : f.P σ * f.gap σ = f.P σ := by
    rw [Config.gap, h.D, mul_add, mul_sub, h.diag', Matrix.mul_smul, mul_one, h.idem]
    simp only [P, eig, Sum.elim_inl, sub_self, zero_add]
  have := congrArg (· * (f.gap σ)⁻¹) e
  rw [mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.gap σ)), mul_one] at this
  rw [Config.wave, h.T, inv_one, mul_one]
  exact this.symm

lemma recovered : recover (α := α) * f.R = 1 := by
  rw [recover, R, across_stack]
  refine Eq.trans ?_ h.total
  refine Finset.sum_congr rfl ?_
  rintro (σ|d) _
  · change 1 * f.wave σ = f.P σ
    rw [one_mul, h.wave]
  · change ((c d)⁻¹ • (1 : Sq α)) * c d • f.damp d = f.Q d
    rw [Matrix.smul_mul, one_mul, inv_smul_smul₀ (c_pos d).ne', Config.damp, h.T, inv_one, mul_one]

lemma clear : f.Clear :=
  ⟨by rw [h.T, Matrix.det_one]; exact one_ne_zero, h.gap,
    by rw [h.recovered, Matrix.det_one]; exact one_ne_zero,
    h.correction.symm ▸ gram_zero⟩

end Base

/-! ## Dissipation identity -/

lemma Clear.left_inv (g : f.Clear) : f.inv * f.R = 1 := by
  rw [Config.inv, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr g.recover)]

lemma Clear.D (g : f.Clear) : f.T⁻¹ * f.G = f.D * f.T⁻¹ := by
  rw [Config.D, mul_assoc (_ * _), Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr g.t), mul_one]

namespace Works
variable (h : f.Works) (g : f.Clear)
include h g

lemma D_P (σ) : f.D * f.P σ = f.val σ • f.P σ := by
  rw [Config.D, mul_assoc, mul_assoc, h.right, Matrix.mul_smul, ← mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr g.t), one_mul]

lemma wave_D (σ) : f.P σ * (f.gap σ)⁻¹ * f.D = f.val σ • (f.P σ * (f.gap σ)⁻¹) := by
  have e : f.gap σ * f.P σ = f.P σ := by
    rw [gap, add_mul, sub_mul, h.D_P g, Matrix.smul_mul, one_mul, sub_self, zero_add, h.idem]
  have gi := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (g.gap σ))
  have ip : (f.gap σ)⁻¹ * f.P σ = f.P σ := by
    calc
      _ = (f.gap σ)⁻¹ * (f.gap σ * f.P σ) := congrArg _ e.symm
      _ = _ := by rw [← mul_assoc, gi, one_mul]
  have gp : f.P σ * (f.gap σ)⁻¹ * f.P σ = f.P σ := by rw [mul_assoc, ip, h.idem]
  have gg : f.P σ * (f.gap σ)⁻¹ * (f.D - f.val σ • (1 : Sq α) + f.P σ) = f.P σ := by
    rw [mul_assoc, ← gap, gi, mul_one]
  rw [mul_add, gp, add_eq_right, mul_sub, Matrix.mul_smul, mul_one, sub_eq_zero] at gg
  exact gg

lemma wave_G (σ) : f.wave σ * f.G = f.val σ • f.wave σ := by
  rw [wave, mul_assoc, g.D, ← mul_assoc, h.wave_D g, Matrix.smul_mul]

lemma error_P (d σ) : f.error d * f.P σ = 0 := by
  rw [error, Matrix.smul_mul, add_mul, mul_assoc, h.D_P g, Matrix.mul_smul, Matrix.smul_mul,
    h.orth (show (Sum.inr d : Cluster) ≠ .inl σ by simp), smul_zero, smul_zero, add_zero, smul_zero]

lemma error_sum (d) : f.error d * (∑ j, f.damp j) = f.error d * f.T⁻¹ := by
  have e : f.error d * (∑ j, f.Q j) = f.error d := by
    have hx : f.error d * (∑ σ, f.proj (.inl σ)) = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun _ _ => h.error_P g _ _
    have : f.error d * ∑ i, f.proj i = f.error d := by rw [h.total, mul_one]
    rw [Fintype.sum_sum_type, mul_add, hx, zero_add] at this
    exact this
  simp only [damp]
  rw [← Finset.sum_mul, ← mul_assoc, e]

lemma correction_mul :
    f.correction * stack f.damp = stack (fun d => f.error d * f.T⁻¹) := by
  rw [correction, Matrix.mul_assoc, across_stack, stack_mul]
  simp only [one_mul, h.error_sum g]

omit h in
lemma damp_energy (d) :
    (f.read (.inr d))ᴴ * f.read (.inr d) * f.G =
    -((2:ℝ)⁻¹ • ((f.damp d)ᴴ * f.damp d)) - (f.damp d)ᴴ * (f.error d * f.T⁻¹) := by
  change (c d • f.damp d)ᴴ * (c d • f.damp d) * _ = _
  have e : f.error d * f.T⁻¹ =
      -((c d * c d) • (f.damp d * f.G) + (2:ℝ)⁻¹ • f.damp d) := by
    rw [error, damp, Matrix.smul_mul, neg_smul, add_mul, smul_add, Matrix.smul_mul,
      ← mul_smul, cc_rate, mul_assoc, ← g.D, ← mul_assoc]
  rw [e]
  simp only [mul_assoc, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    mul_neg, mul_add, mul_smul, sub_neg_eq_add]
  rw [add_left_comm, neg_add_cancel, add_zero]

lemma energy :
    (f.Rᴴ * f.R) * f.G =
      (∑ σ, f.val σ • ((f.wave σ)ᴴ * f.wave σ)) +
        (-((2:ℝ)⁻¹ • ((stack f.damp)ᴴ * stack f.damp)) -
          (stack f.damp)ᴴ * (f.correction * stack f.damp)) := by
  rw [R, conj_stack, across_stack, Finset.sum_mul, Fintype.sum_sum_type,
    h.correction_mul g, conj_stack, across_stack, across_stack]
  congr 1
  · refine Finset.sum_congr rfl fun σ _ => ?_
    change (f.wave σ)ᴴ * f.wave σ * f.G = _
    rw [mul_assoc, h.wave_G g, Matrix.mul_smul]
  · simp only [damp_energy g, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.smul_sum]

omit h g in
lemma skew :
    (∑ σ, f.val σ • ((f.wave σ)ᴴ * f.wave σ))ᴴ =
    -(∑ σ, f.val σ • ((f.wave σ)ᴴ * f.wave σ)) := by
  simp only [val, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_smul,
    Finset.sum_neg_distrib]

lemma dissipation :
    (f.Rᴴ * f.R) * f.G + f.Gᴴ * (f.Rᴴ * f.R) = -(f.lossᴴ * f.loss) := by
  have gg := (Filter.Eventually.self_of_nhds g.gram).2
  have hh : f.Gᴴ * (f.Rᴴ * f.R) = ((f.Rᴴ * f.R) * f.G)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [hh, h.energy g, Matrix.conjTranspose_add, skew, add_add_add_comm,
    add_neg_cancel, zero_add, loss, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (gram _), gg]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_neg, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, star_trivial,
    Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add]
  rw [sub_add_sub_comm, ← neg_add, ← add_smul, half_add_half, one_smul, sub_eq_add_neg, ← neg_add]

end Works

/-! ## Smooth dependence -/

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Smooth (a : X → Config α) (x : X) : Prop where
  proj (i) : ContDiffAt ℝ ∞ (fun y => (a y).proj i) x
  T : ContDiffAt ℝ ∞ (fun y => (a y).T) x
  G : ContDiffAt ℝ ∞ (fun y => (a y).G) x
  phase (σ) : ContDiffAt ℝ ∞ (fun y => (a y).phase σ) x

namespace Smooth
variable {a : X → Config α} {x : X} (h : Smooth a x) (g : (a x).Clear)
include h g

lemma iT : ContDiffAt ℝ ∞ (fun y => (a y).T⁻¹) x :=
  cd_inv h.T g.t

lemma D : ContDiffAt ℝ ∞ (fun y => (a y).D) x :=
  cd_mul (cd_mul (h.iT g) h.G) h.T

lemma gap (σ) : ContDiffAt ℝ ∞ (fun y => (a y).gap σ) x :=
  ((h.D g).sub ((contDiffAt_const.mul ((h.phase σ).continuousLinearMap_comp Complex.ofRealCLM))
    |>.smul contDiffAt_const)).add (h.proj _)

lemma wave (σ) : ContDiffAt ℝ ∞ (fun y => (a y).wave σ) x :=
  cd_mul (cd_mul (h.proj _) (cd_inv (h.gap g σ) (g.gap _))) (h.iT g)

lemma damp (d) : ContDiffAt ℝ ∞ (fun y => (a y).damp d) x :=
  cd_mul (h.proj _) (h.iT g)

lemma R : ContDiffAt ℝ ∞ (fun y => (a y).R) x := by
  apply cd_stack
  rintro (σ|d)
  · exact h.wave g _
  · exact (h.damp g d).const_smul (c d)

lemma inv : ContDiffAt ℝ ∞ (fun y => (a y).inv) x :=
  cd_mul (cd_inv (cd_mul contDiffAt_const (h.R g)) g.recover) contDiffAt_const

lemma error (d) : ContDiffAt ℝ ∞ (fun y => (a y).error d) x :=
  ((cd_mul (h.proj _) (h.D g)).add ((h.proj _).const_smul (rate d))).const_smul (-(c d * c d))

lemma correction : ContDiffAt ℝ ∞ (fun y => (a y).correction) x :=
  cd_mul (cd_stack (h.error g)) contDiffAt_const

lemma loss : ContDiffAt ℝ ∞ (fun y => (a y).loss) x :=
  cd_mul ((Filter.Eventually.self_of_nhds g.gram).1.comp x (h.correction g)) (cd_stack (h.damp g))

lemma clear : ∀ᶠ y in 𝓝 x, (a y).Clear := by
  have hgap : ∀ᶠ y in 𝓝 x, ∀ σ, ((a y).gap σ).det ≠ 0 :=
    eventually_all.mpr fun σ => ev_inv (h.gap g σ) (g.gap _)
  have hg : ∀ᶠ y in 𝓝 x, GramOK (a y).correction :=
    (h.correction g).continuousAt.eventually (eventually_eventually_nhds.mpr g.gram)
  filter_upwards [ev_inv h.T g.t, hgap, ev_inv (cd_mul contDiffAt_const (h.R g)) g.recover,
    hg] with y h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

end Smooth
end
end Config
end Fence

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F
