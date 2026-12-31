module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.System
public import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases

/-!
# Regularity for the Euler fold calculation

For the Euler scattering fold calculation, the BVP is solved in first-order jets
in one parameter. Here are the scalar type, arithmetic, reality and analyticity API.
We use the complex dual numbers with their submultiplicative ℓ¹ norm. The `RegAt`
condition combines complex differentiability, a reality condition, and that the
second component gives one directional derivative of the first.

We then give the elementary-formula abstraction (also used for numerical
evaluation; see `Poly` for a roadmap of the arithmetic), and finally the
regular-family API (`Jet.Base.Reg`), for use with the analytic solver.

## Dual numbers
-/

@[expose] public section
noncomputable section
open scoped Topology

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF

/-- Complex dual numbers. A type synonym to keep typeclass synthesis fairly light. -/
def Jet := TrivSqZeroExt ℂ ℂ

namespace Jet

instance : NormedCommRing Jet := inferInstanceAs (NormedCommRing (TrivSqZeroExt ℂ ℂ))
instance : NormOneClass Jet := inferInstanceAs (NormOneClass (TrivSqZeroExt ℂ ℂ))
instance : NormedAlgebra ℂ Jet := inferInstanceAs (NormedAlgebra ℂ (TrivSqZeroExt ℂ ℂ))
instance : CompleteSpace Jet := inferInstanceAs (CompleteSpace (TrivSqZeroExt ℂ ℂ))
instance : Inv Jet := inferInstanceAs (Inv (TrivSqZeroExt ℂ ℂ))

def pair (z w : ℂ) : Jet := (z, w)
def fst (x : Jet) : ℂ := TrivSqZeroExt.fst x
def snd (x : Jet) : ℂ := TrivSqZeroExt.snd x

abbrev ofReal := algebraMap ℝ Jet
abbrev ofComplex := algebraMap ℂ Jet

/-- Both components real. -/
def IsReal (x : Jet) : Prop := x.fst.im = 0 ∧ x.snd.im = 0
/-- Strictly positive real part of first component. -/
def Pos (x : Jet) : Prop := 0 < x.fst.re

/-- Principal square root (used on jets above the slit plane). -/
def sqrt (x : Jet) : Jet :=
  let z := x.fst ^ (2 : ℂ)⁻¹
  pair z (x.snd / (2 * z))

instance : Ops Jet :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ((2 : ℝ)⁻¹ • ·), fun _ x ↦ x⁻¹, fun _ x ↦ x.sqrt⟩

/-- Pointwise regularity (*r* indicates points where real values are required;
`dir` specifies an optional direction in which we track derivatives). -/
structure RegAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : Prop) (dir : Option E) (f : E → Jet) (x : E) : Prop where
  diff : DifferentiableAt ℂ f x
  real : r → (f x).IsReal
  jet : ∀ d, dir = some d →
    HasDerivAt (fun z : ℂ ↦ (f (x + z • d)).fst) (f x).snd 0

/-! ### Arithmetic and norm -/

@[ext] theorem ext {x y : Jet} (h : x.fst = y.fst) (k : x.snd = y.snd) : x = y :=
  Prod.ext h k

@[simp] theorem pair_fst_snd (x : Jet) : pair x.fst x.snd = x := rfl

@[simp] theorem fst_pair (z w : ℂ) : (pair z w).fst = z := rfl

@[simp] theorem fst_zero : fst 0 = 0 := rfl
@[simp] theorem fst_one : fst 1 = 1 := rfl
@[simp] theorem fst_ofReal (r : ℝ) : (algebraMap ℝ Jet r).fst = (r : ℂ) := rfl

@[simp] theorem snd_pair (z w : ℂ) : (pair z w).snd = w := rfl

@[simp] theorem snd_zero : snd 0 = 0 := rfl
@[simp] theorem snd_one : snd 1 = 0 := rfl
@[simp] theorem snd_ofReal (r : ℝ) : (algebraMap ℝ Jet r).snd = 0 := rfl

@[simp] theorem fst_ofComplex (z : ℂ) : (algebraMap ℂ Jet z).fst = z := rfl
@[simp] theorem fst_add (x y : Jet) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem fst_neg (x : Jet) : (-x).fst = -x.fst := rfl
@[simp] theorem fst_sub (x y : Jet) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem fst_rmul (r : ℝ) (x : Jet) : (r • x).fst = r • x.fst := rfl
@[simp] theorem fst_cmul (z : ℂ) (x : Jet) : (z • x).fst = z * x.fst := rfl

@[simp] theorem snd_ofComplex (z : ℂ) : (algebraMap ℂ Jet z).snd = 0 := rfl
@[simp] theorem snd_add (x y : Jet) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem snd_neg (x : Jet) : (-x).snd = -x.snd := rfl
@[simp] theorem snd_sub (x y : Jet) : (x - y).snd = x.snd - y.snd := rfl
@[simp] theorem snd_rmul (r : ℝ) (x : Jet) : (r • x).snd = r • x.snd := rfl
@[simp] theorem snd_cmul (z : ℂ) (x : Jet) : (z • x).snd = z * x.snd := rfl

@[simp] theorem fst_mul (x y : Jet) : (x * y).fst = x.fst * y.fst := rfl
@[simp] theorem snd_mul (x y : Jet) : (x * y).snd = x.snd * y.fst + x.fst * y.snd :=
  add_comm _ _

@[simp] theorem fst_inv (x : Jet) : x⁻¹.fst = x.fst⁻¹ := rfl
@[simp] theorem snd_inv (x : Jet) : x⁻¹.snd = -(x.fst⁻¹ * x.snd * x.fst⁻¹) := rfl

@[simp] theorem fst_sqrt (x : Jet) : x.sqrt.fst = x.fst ^ (2 : ℂ)⁻¹ := rfl
theorem snd_sqrt (x : Jet) : x.sqrt.snd = x.snd / (2 * x.sqrt.fst) := rfl

@[simp] theorem ops_half (x : Jet) : Ops.half x = (2 : ℝ)⁻¹ • x := rfl
@[simp] theorem ops_inv (i) (x : Jet) : Ops.inv i x = x⁻¹ := rfl
@[simp] theorem ops_sqrt (i) (x : Jet) : Ops.sqrt i x = x.sqrt := rfl

theorem norm_def (x : Jet) : ‖x‖ = ‖x.fst‖ + ‖x.snd‖ :=
  TrivSqZeroExt.norm_def x

theorem norm_fst_le (x : Jet) : ‖x.fst‖ ≤ ‖x‖ :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans_eq x.norm_def.symm

theorem norm_snd_le (x : Jet) : ‖x.snd‖ ≤ ‖x‖ :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans_eq x.norm_def.symm

theorem isUnit_iff {x : Jet} : IsUnit x ↔ x.fst ≠ 0 :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.trans isUnit_iff_ne_zero

protected theorem mul_inv_cancel {x : Jet} (hx : x.fst ≠ 0) : x * x⁻¹ = 1 :=
  TrivSqZeroExt.mul_inv_cancel hx

theorem Pos.slit {x : Jet} (hx : x.Pos) : x.fst ∈ Complex.slitPlane :=
  Or.inl hx

theorem Pos.ne {x : Jet} (hx : x.Pos) : x.fst ≠ 0 :=
  Complex.slitPlane_ne_zero hx.slit

theorem sqrt_ne {x : Jet} (hx : x.fst ∈ Complex.slitPlane) : x.sqrt.fst ≠ 0 :=
  fun h ↦ Complex.slitPlane_ne_zero hx <| by
    rw [← Complex.cpow_ofNat_inv_pow x.fst 2, ← fst_sqrt, h, sq, mul_zero]

theorem sqrt_mul_self {x : Jet} (hx : x.fst ∈ Complex.slitPlane) :
    x.sqrt * x.sqrt = x := by
  apply ext
  · rw [fst_mul, fst_sqrt, ← sq, Complex.cpow_ofNat_inv_pow]
  · rw [snd_mul, mul_comm x.sqrt.snd, ← two_mul, ← mul_assoc, snd_sqrt]
    exact mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (sqrt_ne hx))

theorem Pos.sqrt_mul_self {y : Jet} (hy : y.Pos) :
    (y * y).fst ∈ Complex.slitPlane ∧ (y * y).sqrt = y := by
  constructor
  · rw [fst_mul, Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im]
    by_cases h : y.fst.im = 0
    · left
      rw [h, mul_zero, sub_zero]
      exact mul_pos hy hy
    · right
      rw [mul_comm y.fst.im, ← two_mul]
      exact mul_ne_zero two_ne_zero (mul_ne_zero (ne_of_gt hy) h)
  · have h : (y * y).sqrt.fst = y.fst := by rw [fst_sqrt, fst_mul, ← sq, Complex.sq_cpow_two_inv hy]
    refine ext h ?_
    rw [snd_sqrt, h, div_eq_iff (mul_ne_zero two_ne_zero hy.ne), snd_mul,
      mul_comm y.fst, ← two_mul, mul_left_comm]

/-! ### Convenient continuous linear maps -/

def fstCLM : Jet →L[ℂ] ℂ where
  toFun := fst
  map_add' := fst_add
  map_smul' := fst_cmul
  cont := TrivSqZeroExt.continuous_fst

def sndCLM : Jet →L[ℂ] ℂ where
  toFun := snd
  map_add' := snd_add
  map_smul' := snd_cmul
  cont := TrivSqZeroExt.continuous_snd

def pairCLM : ℂ × ℂ →L[ℂ] Jet where
  toFun z := pair z.1 z.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_id

@[simp] theorem fstCLM_apply (x : Jet) : fstCLM x = x.fst := rfl
@[simp] theorem sndCLM_apply (x : Jet) : sndCLM x = x.snd := rfl
@[simp] theorem pairCLM_apply (p : ℂ × ℂ) : pairCLM p = pair p.1 p.2 := rfl

/-! ### Reality -/

theorem fst_sqrt_real {x : Jet} {w : ℝ}
    (h : x.fst ∈ Complex.slitPlane) (he : x.fst = w) :
    x.sqrt.fst = Real.sqrt w := by
  rw [he] at h
  have hw : 0 < w := Or.resolve_right h (not_not.mpr rfl)
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hw.le, one_div, Complex.ofReal_inv,
    Complex.ofReal_ofNat, fst_sqrt, he]

namespace IsReal

variable {x y : Jet}

theorem ofReal (r : ℝ) : IsReal (Jet.ofReal r) := ⟨rfl, rfl⟩

theorem isClosed : IsClosed {x | IsReal x} :=
  (isClosed_eq (Complex.continuous_im.comp fstCLM.continuous) continuous_const).inter
    (isClosed_eq (Complex.continuous_im.comp sndCLM.continuous) continuous_const)

theorem add (hx : x.IsReal) (hy : y.IsReal) : (x + y).IsReal :=
  ⟨by rw [fst_add, Complex.add_im, hx.1, hy.1, add_zero],
   by rw [snd_add, Complex.add_im, hx.2, hy.2, add_zero]⟩

theorem neg (hx : x.IsReal) : (-x).IsReal :=
  ⟨by rw [fst_neg, Complex.neg_im, hx.1, neg_zero],
   by rw [snd_neg, Complex.neg_im, hx.2, neg_zero]⟩

private theorem cmul {z w : ℂ} (h : z.im = 0) (k : w.im = 0) : (z * w).im = 0 := by
  rw [Complex.mul_im, h, k, mul_zero, zero_mul, add_zero]

theorem mul (hx : x.IsReal) (hy : y.IsReal) : (x * y).IsReal :=
  ⟨cmul hx.1 hy.1,
   by rw [snd_mul, Complex.add_im, cmul hx.2 hy.1, cmul hx.1 hy.2, add_zero]⟩

private theorem cinv {z : ℂ} (h : z.im = 0) : z⁻¹.im = 0 := by
  rw [Complex.inv_im, h, neg_zero, zero_div]

theorem inv (hx : x.IsReal) : (x⁻¹).IsReal := by
  have h := cinv hx.1
  exact ⟨h, by rw [snd_inv, Complex.neg_im, cmul (cmul h hx.2) h, neg_zero]⟩

theorem fst_eq (hx : x.IsReal) : x.fst = x.fst.re :=
  Complex.ext rfl hx.1

theorem sqrt (hx : x.IsReal) (h : x.fst ∈ Complex.slitPlane) : x.sqrt.IsReal := by
  have hp : x.sqrt.fst.im = 0 := by rw [fst_sqrt_real h hx.fst_eq]; rfl
  refine ⟨hp, ?_⟩
  rw [snd_sqrt, div_eq_mul_inv]
  exact cmul hx.2 (cinv (cmul (by simp) hp))

end IsReal

/-! ### Differentiability and jet condition -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x : E} {f g : E → Jet}

theorem diff_pair {f g : E → ℂ} (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    DifferentiableAt ℂ (fun y ↦ pair (f y) (g y)) x :=
  pairCLM.differentiableAt.comp x (hf.prodMk hg)

theorem diff_inv (hf : DifferentiableAt ℂ f x) (h : (f x).fst ≠ 0) :
    DifferentiableAt ℂ (fun y ↦ (f y)⁻¹) x :=
  let hd := (fstCLM.differentiableAt.comp x hf).inv h
  diff_pair hd (((hd.mul (sndCLM.differentiableAt.comp x hf)).mul hd).neg)

theorem diff_sqrt (hf : DifferentiableAt ℂ f x) (h : (f x).fst ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (fun y ↦ (f y).sqrt) x :=
  let hd : DifferentiableAt ℂ (fun y ↦ (f y).sqrt.fst) x :=
    (fstCLM.differentiableAt.comp x hf).cpow_const h
  diff_pair hd (show DifferentiableAt ℂ (fun y ↦ (f y).snd / (2 * (f y).sqrt.fst)) x from by
    simp only [div_eq_mul_inv]
    exact (sndCLM.differentiableAt.comp x hf).mul
      ((hd.const_mul 2).inv (by exact mul_ne_zero two_ne_zero (sqrt_ne h))))

namespace RegAt

variable {r : Prop} {dir : Option E}

theorem ofReal (a : ℝ) : RegAt r dir (fun _ ↦ Jet.ofReal a) x :=
  ⟨differentiableAt_const _, fun _ ↦ .ofReal _, fun _ _ ↦ hasDerivAt_const _ _⟩

theorem zero : RegAt r dir (fun _ ↦ 0) x := map_zero Jet.ofReal ▸ ofReal 0

theorem one : RegAt r dir (fun _ ↦ 1) x := map_one Jet.ofReal ▸ ofReal 1

theorem add (hf : RegAt r dir f x) (hg : RegAt r dir g x) :
    RegAt r dir (fun y ↦ f y + g y) x :=
  ⟨hf.diff.add hg.diff, fun h ↦ (hf.real h).add (hg.real h),
    fun d h ↦ (hf.jet d h).add (hg.jet d h)⟩

theorem neg (hf : RegAt r dir f x) : RegAt r dir (fun y ↦ -f y) x :=
  ⟨hf.diff.neg, fun h ↦ (hf.real h).neg, fun d h ↦ (hf.jet d h).neg⟩

theorem sub (hf : RegAt r dir f x) (hg : RegAt r dir g x) :
    RegAt r dir (fun y ↦ f y - g y) x := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mul (hf : RegAt r dir f x) (hg : RegAt r dir g x) :
    RegAt r dir (fun y ↦ f y * g y) x where
  diff := hf.diff.mul hg.diff
  real h := (hf.real h).mul (hg.real h)
  jet d h := ((hf.jet d h).mul (hg.jet d h)).congr_deriv (by rw [zero_smul, add_zero, snd_mul])

theorem smul (hf : RegAt r dir f x) (a : ℝ) : RegAt r dir (fun y ↦ a • f y) x := by
  simp only [Algebra.smul_def]
  exact (ofReal a).mul hf

theorem inv (hf : RegAt r dir f x) (h : (f x).fst ≠ 0) :
    RegAt r dir (fun y ↦ (f y)⁻¹) x where
  diff := diff_inv hf.diff h
  real hr := (hf.real hr).inv
  jet d hd := by
    refine ((hf.jet d hd).inv (by simpa only [zero_smul, add_zero])).congr_deriv ?_
    rw [zero_smul, add_zero, snd_inv, div_eq_mul_inv, ← inv_pow]
    ring

theorem sqrt (hf : RegAt r dir f x) (h : (f x).fst ∈ Complex.slitPlane) :
    RegAt r dir (fun y ↦ (f y).sqrt) x where
  diff := diff_sqrt hf.diff h
  real hr := (hf.real hr).sqrt h
  jet d hd := by
    refine ((hf.jet d hd).cpow_const (by simpa only [zero_smul, add_zero])).congr_deriv ?_
    rw [zero_smul, add_zero, snd_sqrt, show (2 : ℂ)⁻¹ - 1 = -2⁻¹ by norm_num,
      Complex.cpow_neg, fst_sqrt, div_eq_mul_inv, mul_inv, mul_comm _ (f x).snd]

theorem congr (hf : RegAt r dir f x) (h : g =ᶠ[𝓝 x] f) : RegAt r dir g x where
  diff := hf.diff.congr_of_eventuallyEq h
  real hr := h.self_of_nhds.symm ▸ hf.real hr
  jet d hd := by
    have ht : Filter.Tendsto (fun z : ℂ ↦ x + z • d) (𝓝 0) (𝓝 x) := by
      have hc : Continuous (fun z : ℂ ↦ x + z • d) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa only [zero_smul, add_zero] using hc.tendsto 0
    rw [h.self_of_nhds]
    exact (hf.jet d hd).congr_of_eventuallyEq ((ht.eventually h).mono fun _ he ↦ congrArg _ he)

end RegAt
end
end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Jet
end

/-!
## The elementary formulas, as codes

The systems in `System` are polymorphic formulas. We want to interpret them on `Jet`,
the reals, polynomial enclosures, and an automatic secant construction. To prove
properties by induction (e.g. checker soundness) once-and-for-all, we package the
formulas as `Code` with the predicate `Valid` generated by elementary operations.
This lets the checker compute on the formulas directly, avoiding interpretation overhead.
We also use `Regular`, a refined validity predicate with domain checks when evaluating on
jets; here we prove that regularity lets us reason about analyticity and reality
compositionally.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF

/-- A polymorphic operation with inputs indexed by `ι`. -/
structure Code (ι : Type) where
  ev : ∀ {α : Type} [Ops α], (ι → α) → α

namespace Code

variable {ι : Type}

def var (i : ι) : Code ι := ⟨fun x ↦ x i⟩

instance : Ops (Code ι) where
  toZero := ⟨⟨fun _ ↦ 0⟩⟩
  toOne := ⟨⟨fun _ ↦ 1⟩⟩
  toAdd := ⟨fun f g ↦ ⟨fun x ↦ f.ev x + g.ev x⟩⟩
  toSub := ⟨fun f g ↦ ⟨fun x ↦ f.ev x - g.ev x⟩⟩
  toMul := ⟨fun f g ↦ ⟨fun x ↦ f.ev x * g.ev x⟩⟩
  half f := ⟨fun x ↦ Ops.half (f.ev x)⟩
  inv i f := ⟨fun x ↦ Ops.inv i (f.ev x)⟩
  sqrt i f := ⟨fun x ↦ Ops.sqrt i (f.ev x)⟩

/-- Well-formedness, with optional domain checks for `inv` and `sqrt`. -/
inductive WellFormed (iok sok : Code ι → Prop) : Code ι → Prop
  | var (i) : WellFormed iok sok (var i)
  | zero : WellFormed iok sok 0
  | one : WellFormed iok sok 1
  | add {f g} : WellFormed iok sok f → WellFormed iok sok g → WellFormed iok sok (f + g)
  | sub {f g} : WellFormed iok sok f → WellFormed iok sok g → WellFormed iok sok (f - g)
  | mul {f g} : WellFormed iok sok f → WellFormed iok sok g → WellFormed iok sok (f * g)
  | half {f} : WellFormed iok sok f → WellFormed iok sok (Ops.half f)
  | inv (i) {f} : WellFormed iok sok f → iok f → WellFormed iok sok (Ops.inv i f)
  | sqrt (i) {f} : WellFormed iok sok f → sok f → WellFormed iok sok (Ops.sqrt i f)

/-- Buildable from elementary operations. -/
abbrev Valid (f : Code ι) := WellFormed (fun _ ↦ True) (fun _ ↦ True) f

/-- Buildable with operations that are regular at the given input.
(We need existence of a derivation, not canonicity.) -/
abbrev Regular (f : Code ι) (x : ι → Jet) :=
  WellFormed (fun g ↦ (g.ev x).fst ≠ 0) (fun g ↦ (g.ev x).fst ∈ Complex.slitPlane) f

/-! ### Analyticity and reality -/

section
variable {f : Code ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {y : E → ι → Jet}

theorem Regular.regAt {r dir} (hf : f.Regular (y x))
    (hy : ∀ i, Jet.RegAt r dir (fun z ↦ y z i) x) :
    Jet.RegAt r dir (fun z ↦ f.ev (y z)) x := by
  induction hf with
  | var i => exact hy i
  | zero => exact .zero
  | one => exact .one
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b
  | half _ a => exact a.smul _
  | inv _ _ h a => exact a.inv h
  | sqrt _ _ h a => exact a.sqrt h

variable {v : ι → Jet}

theorem Regular.continuous [Finite ι] (hf : f.Regular v) : ContinuousAt f.ev v := by
  let := Fintype.ofFinite ι
  have h : Jet.RegAt False none f.ev v :=
    hf.regAt (y := id) fun i ↦ ⟨differentiableAt_apply i v, False.elim, by simp⟩
  exact h.diff.continuousAt

theorem Regular.fst {w : ι → ℝ} (hf : f.Regular v)
    (hw : ∀ i, (v i).fst = w i) : (f.ev v).fst = f.ev w := by
  induction hf with
  | var i => exact hw i
  | zero => exact Complex.ofReal_zero.symm
  | one => exact Complex.ofReal_one.symm
  | add _ _ a b => exact (congrArg₂ (· + ·) a b).trans (Complex.ofReal_add _ _).symm
  | sub _ _ a b => exact (congrArg₂ (· - ·) a b).trans (Complex.ofReal_sub _ _).symm
  | mul _ _ a b => exact (congrArg₂ (· * ·) a b).trans (Complex.ofReal_mul _ _).symm
  | @half g _ a =>
    change (2 : ℝ)⁻¹ • (g.ev v).fst = ((g.ev w / 2 : ℝ) : ℂ)
    rw [a, Complex.real_smul, ← Complex.ofReal_mul, mul_comm, div_eq_mul_inv]
  | inv _ _ _ a => exact (congrArg Inv.inv a).trans (Complex.ofReal_inv _).symm
  | sqrt _ _ h a => exact Jet.fst_sqrt_real h a

theorem Regular.fst_re (hf : f.Regular v) (hv : ∀ i, (v i).IsReal) :
    (f.ev v).fst.re = f.ev (fun i ↦ (v i).fst.re) := by
  rw [hf.fst (w := fun i ↦ (v i).fst.re) (fun i ↦ (hv i).fst_eq), Complex.ofReal_re]

theorem Regular.ofReal {w : ι → ℝ} (hf : f.Regular v)
    (hw : ∀ i, v i = Jet.ofReal (w i)) : f.ev v = Jet.ofReal (f.ev w) := by
  refine Jet.ext (hf.fst (fun i ↦ by rw [hw]; rfl)) ?_
  -- There cannot be a second component: it's the derivative of a constant.
  have h := hf.regAt (y := fun _ ↦ v) (x := (0 : ℂ)) (r := True) (dir := some 0)
    (fun i ↦ by simp only [hw]; exact .ofReal _)
  exact (h.jet 0 rfl).unique (hasDerivAt_const _ _)
end

open Filter Topology

theorem Regular.tendsto {f : Code ι} [Finite ι] {T : Type*} {l : Filter T}
    {w : T → ι → Jet} {v : ι → Jet} (hf : f.Regular v)
    (hw : ∀ i, Tendsto (fun t ↦ w t i) l (𝓝 (v i))) :
    Tendsto (fun t ↦ f.ev (w t)) l (𝓝 (f.ev v)) :=
  hf.continuous.tendsto.comp (tendsto_pi_nhds.mpr hw)

/-- Auxiliary type for proving validity by specializing the polymorphic formulas. -/
structure Term (ι : Type) where
  code : Code ι
  valid : code.Valid

instance : Ops (Term ι) where
  toZero := ⟨⟨0, .zero⟩⟩
  toOne := ⟨⟨1, .one⟩⟩
  toAdd := ⟨fun f g ↦ ⟨_, .add f.valid g.valid⟩⟩
  toSub := ⟨fun f g ↦ ⟨_, .sub f.valid g.valid⟩⟩
  toMul := ⟨fun f g ↦ ⟨_, .mul f.valid g.valid⟩⟩
  half f := ⟨_, .half f.valid⟩
  inv i f := ⟨_, .inv i f.valid trivial⟩
  sqrt i f := ⟨_, .sqrt i f.valid trivial⟩

def Term.var (i : ι) : Term ι := ⟨_, .var i⟩

/-! ### Reifying the systems -/

/- For example, to reify `rhs` we define a code per component, then
prove validity by evaluating `rhs` on a vector of `Term`. Indeed
specializing its output code to a particular type just does the
computation in that type, by reduction once we know the index. -/

abbrev QX := Fin 10 ⊕ Fin 7
def rhsC (k : Fin 7) : Code QX := ⟨fun x ↦ rhs (x ∘ .inl) (x ∘ .inr) k⟩

theorem valid_rhs (k) : (rhsC k).Valid := by
  have h := (rhs (Term.var (ι := QX) ∘ .inl) (Term.var ∘ .inr) k).valid
  fin_cases k <;> exact h

def dataC (k : Fin 3) : Code QX := ⟨fun x ↦ seamData (x ∘ .inl) (x ∘ .inr) k⟩

theorem valid_data (k) : (dataC k).Valid := by
  have h := (seamData (Term.var (ι := QX) ∘ .inl) (Term.var ∘ .inr) k).valid
  fin_cases k <;> exact h

def modelC (k : Fin 10) : Code Bool := ⟨fun x ↦ model (x false) (x true) k⟩

theorem valid_model (k) : (modelC k).Valid := by
  have h := (model (Term.var false) (Term.var true) k).valid
  fin_cases k <;> exact h

def eqC (k : Fin 7) : Code (Fin 10) := ⟨fun x ↦ equilibrium x k⟩

theorem valid_eqC (k) : (eqC k).Valid := by
  have h := (equilibrium Term.var k).valid
  fin_cases k <;> exact h

abbrev SeamArgs := Bool ⊕ QX

def seamArgs {A : Type} (q : Model A) (u H : A) (x : State A) : SeamArgs → A :=
  Sum.elim (fun b ↦ cond b H u) (Sum.elim q x)

def seamC (k : Fin 5) : Code SeamArgs :=
  ⟨fun x ↦ seam (x ∘ .inr ∘ .inl) (x (.inl false)) (x (.inl true)) (x ∘ .inr ∘ .inr) k⟩

theorem valid_seam (k) : (seamC k).Valid := by
  let x := Term.var (ι := SeamArgs)
  have h := (seam (x ∘ .inr ∘ .inl) (x (.inl false)) (x (.inl true)) (x ∘ .inr ∘ .inr) k).valid
  fin_cases k <;> exact h

end Code

/-! ### System API -/

open Code Filter Topology

def RHSRegular (q : Model Jet) (x : State Jet) : Prop :=
  ∀ k, (rhsC k).Regular (Sum.elim q x)

def DataRegular (q : Model Jet) (x : State Jet) : Prop :=
  ∀ k, (dataC k).Regular (Sum.elim q x)

def SeamRegular (q : Model Jet) (u H : Jet) (x : State Jet) : Prop :=
  ∀ k, (seamC k).Regular (seamArgs q u H x)

variable {q : Model Jet} {x : State Jet} {u H : Jet}

theorem RHSRegular.fst_re (h : RHSRegular q x)
    (hq : ∀ i, (q i).IsReal) (hx : ∀ i, (x i).IsReal) (k) :
    (rhs q x k).fst.re = rhs (fun i ↦ (q i).fst.re) (fun i ↦ (x i).fst.re) k :=
  (h k).fst_re (Sum.rec hq hx)

theorem RHSRegular.tendsto (h : RHSRegular q x)
    {T : Type*} {l : Filter T} {Q : T → Model Jet} {X : T → State Jet}
    (hq : ∀ i, Tendsto (fun t ↦ Q t i) l (𝓝 (q i)))
    (hx : ∀ i, Tendsto (fun t ↦ X t i) l (𝓝 (x i)))
    (k) : Tendsto (fun t ↦ rhs (Q t) (X t) k) l (𝓝 (rhs q x k)) :=
  (h k).tendsto (w := fun t ↦ Sum.elim (Q t) (X t)) (Sum.rec hq hx)

theorem DataRegular.fst_re (h : DataRegular q x)
    (hq : ∀ i, (q i).IsReal) (hx : ∀ i, (x i).IsReal) (k) :
    (seamData q x k).fst.re = seamData (fun i ↦ (q i).fst.re) (fun i ↦ (x i).fst.re) k :=
  (h k).fst_re (Sum.rec hq hx)

theorem SeamRegular.fst_re (h : SeamRegular q u H x)
    (hq : ∀ i, (q i).IsReal) (hu : u.IsReal) (hH : H.IsReal) (hx : ∀ i, (x i).IsReal) (k) :
    (seam q u H x k).fst.re =
      seam (fun i ↦ (q i).fst.re) u.fst.re H.fst.re (fun i ↦ (x i).fst.re) k :=
  (h k).fst_re (Sum.rec (Bool.rec hu hH) (Sum.rec hq hx))

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF

/-!
## Regular parameter families of jets

`Base` is a domain with optional real parameter set and optional direction. Regular
families on such a base are holomorphic into the dual numbers; they take real values
on the real parameter set, and satisfy the jet property in the chosen direction (if any).

This lets us treat two kinds of families for the validation in the same framework:
families on the actual parameter domain (with real set and direction), and plain holomorphic
disk families (for the fixed point theorem).
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF

open Set Filter
open scoped Topology

namespace Jet

/-- Base for a family of jets. -/
structure Base (E : Type*) [TopologicalSpace E] where
  s : Set E
  isOpen : IsOpen s
  real : E → Prop
  dir : Option E

namespace Base

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Regularity of a family of jets. -/
def Reg (B : Base E) (f : E → Jet) : Prop :=
  ∀ x ∈ B.s, RegAt (B.real x) B.dir f x

namespace Reg

variable {B : Base E} {f g : E → Jet}

theorem congr (hf : B.Reg f) (eq : EqOn g f B.s) : B.Reg g :=
  fun x hx ↦ (hf x hx).congr (eq.eventuallyEq_of_mem (B.isOpen.mem_nhds hx))

theorem ofReal (r : ℝ) : B.Reg (fun _ ↦ Jet.ofReal r) :=
  fun _ _ ↦ .ofReal _

theorem zero : B.Reg (fun _ ↦ 0) := fun _ _ ↦ .zero

theorem one : B.Reg (fun _ ↦ 1) := fun _ _ ↦ .one

theorem neg (hf : B.Reg f) : B.Reg (fun x ↦ -f x) :=
  fun x hx ↦ (hf x hx).neg

theorem add (hf : B.Reg f) (hg : B.Reg g) : B.Reg (fun x ↦ f x + g x) :=
  fun x hx ↦ (hf x hx).add (hg x hx)

theorem sub (hf : B.Reg f) (hg : B.Reg g) : B.Reg (fun x ↦ f x - g x) :=
  fun x hx ↦ (hf x hx).sub (hg x hx)

theorem mul (hf : B.Reg f) (hg : B.Reg g) : B.Reg (fun x ↦ f x * g x) :=
  fun x hx ↦ (hf x hx).mul (hg x hx)

theorem smul (hf : B.Reg f) (r : ℝ) : B.Reg (fun x ↦ r • f x) :=
  fun x hx ↦ (hf x hx).smul r

theorem pow (hf : B.Reg f) (n : ℕ) : B.Reg (fun x ↦ f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact one
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem sum {ι : Type*} {s : Finset ι} {f : ι → E → Jet}
    (hf : ∀ i ∈ s, B.Reg (f i)) : B.Reg (fun x ↦ ∑ i ∈ s, f i x) := by
  simp_rw [← Finset.sum_apply]
  exact Finset.sum_induction f B.Reg (fun _ _ ↦ add) zero hf

theorem inv (hf : B.Reg f) (hn : ∀ x ∈ B.s, (f x).fst ≠ 0) :
    B.Reg (fun x ↦ (f x)⁻¹) :=
  fun x hx ↦ (hf x hx).inv (hn x hx)

end Reg
end Base
end Jet

/-! ### Systems -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : Jet.Base E}

theorem Code.reg {ι : Type} {f : Code ι} {v : E → ι → Jet}
    (h : ∀ x ∈ B.s, f.Regular (v x)) (hv : ∀ i, B.Reg (fun x ↦ v x i)) :
    B.Reg (fun x ↦ f.ev (v x)) :=
  fun x hx ↦ (h x hx).regAt fun i ↦ hv i x hx

namespace Jet.Base.Reg

variable {q : E → Model Jet} {x : E → State Jet}

theorem rhs (h : ∀ p ∈ B.s, RHSRegular (q p) (x p))
    (hq : ∀ i, B.Reg (fun p ↦ q p i))
    (hx : ∀ i, B.Reg (fun p ↦ x p i)) (i) :
    B.Reg (fun p ↦ rhs (q p) (x p) i) :=
  Code.reg (v := fun p ↦ Sum.elim (q p) (x p)) (fun p hp ↦ h p hp i) (Sum.rec hq hx)

theorem seamData (h : ∀ p ∈ B.s, DataRegular (q p) (x p))
    (hq : ∀ i, B.Reg (fun p ↦ q p i))
    (hx : ∀ i, B.Reg (fun p ↦ x p i)) (i) :
    B.Reg (fun p ↦ seamData (q p) (x p) i) :=
  Code.reg (v := fun p ↦ Sum.elim (q p) (x p)) (fun p hp ↦ h p hp i) (Sum.rec hq hx)

theorem seam {u H : E → Jet} (h : ∀ p ∈ B.s, SeamRegular (q p) (u p) (H p) (x p))
    (hq : ∀ i, B.Reg (fun p ↦ q p i)) (hu : B.Reg u) (hH : B.Reg H)
    (hx : ∀ i, B.Reg (fun p ↦ x p i)) (i) :
    B.Reg (fun p ↦ seam (q p) (u p) (H p) (x p) i) :=
  Code.reg (v := fun p ↦ Code.seamArgs (q p) (u p) (H p) (x p))
    (fun p hp ↦ h p hp i) (Sum.rec (Bool.rec hu hH) (Sum.rec hq hx))

theorem reflect (hx : ∀ i, B.Reg (fun p ↦ x p i)) (i) :
    B.Reg (fun p ↦ reflect (x p) i) := by
  fin_cases i
  · exact hx 0
  · exact zero.sub (hx 1)
  · exact zero.sub (hx 2)
  · exact hx 3
  · exact zero.sub (hx 4)
  · exact hx 5
  · exact hx 6

end Jet.Base.Reg

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF
