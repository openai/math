module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRestrict
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The reduced spacetime

Two variables: time and compactified radius. The ancient strip has an outer boundary at
infinity and an inner boundary strictly behind the horizon; we need only its interior.
The differential operators are linear on *all* scalar functions via a choice of linear
extension of differentiation; we use them on sufficiently regular inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology

open SmoothBranching

@[expose] public section

/-- Slope convention: along an ingoing null ray dt/dr = -slope(x). -/
class Strip where
  top : ℝ
  edge : ℝ
  horizon : 1/2 < edge
  upper : edge ≤ 2/3
  slope : ℝ → ℝ
  smooth : ContDiffOn ℝ ∞ slope (Ioo 0 edge)
  tilt : ∀ x ∈ Ioo 0 edge, 0 < slope x
  space : ∀ x ∈ Ioo 0 edge, 0 < 1 - (1/2 - x) * slope x
  outer : ∀ᶠ x in 𝓝[>] (0:ℝ), slope x = (1/2 - x)⁻¹ - x^2

variable [Strip]

def strip : Set (ℝ × ℝ) := Iio Strip.top ×ˢ Ioo 0 Strip.edge

lemma strip_open : IsOpen strip := isOpen_Iio.prod isOpen_Ioo

abbrev Base := ↥strip
abbrev Scalar := Base → ℝ

abbrev baseMfd : Mfd 2 := (line ×ᵐ line).restrict strip_open

def t : Scalar := fun y => y.1.1

def x : Scalar := fun y => y.1.2

def F : Scalar := 1/2 - x

def r : Scalar := x⁻¹

def b : Scalar := Strip.slope ∘ x

abbrev Regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ∞ω)
    (f : Base → E) := Cm baseMfd k f

open Classical in
/-- Extend by zero off the strip. -/
def out {E : Type} [Zero E] (f : Base → E) : ℝ × ℝ → E :=
  fun y => if h : y ∈ strip then f ⟨y,h⟩ else 0

/-- Bounded away from the radial ends. -/
def Bdd {E : Type} [Norm E] (f : Base → E) : Prop :=
  ∀ l u : ℝ, 0 < l → u < Strip.edge → ∃ C : ℝ,
    ∀ y, x y ∈ Icc l u → ‖f y‖ ≤ C

/-- Bound at the infinite end. -/
def Far {E : Type} [Norm E] (s : ℝ) (f : Base → E) : Prop :=
  ∃ x0 > (0:ℝ), ∃ C : ℝ, ∀ y, x y ≤ x0 → ‖f y‖ ≤ C * x y ^ s

end

private abbrev Plane := ℝ × ℝ

private lemma diff_exists (v y : Plane) :
    ∃ l : (Plane → ℝ) →ₗ[ℝ] ℝ, ∀ f, DifferentiableAt ℝ f y → l f = fderiv ℝ f y v := by
  let S : Submodule ℝ (Plane → ℝ) :=
    { carrier := {f | DifferentiableAt ℝ f y}
      add_mem' := fun {f g} h k =>
        DifferentiableAt.add (show DifferentiableAt ℝ f y from h) (show DifferentiableAt ℝ g y from k)
      zero_mem' := differentiableAt_const _
      smul_mem' := fun c f h => DifferentiableAt.const_smul (show DifferentiableAt ℝ f y from h) c }
  have diff (f : S) : DifferentiableAt ℝ f.val y := f.prop
  let L : S →ₗ[ℝ] ℝ :=
    { toFun := fun f => fderiv ℝ f.val y v
      map_add' := fun f g => congrArg (· v) (fderiv_add (diff f) (diff g))
      map_smul' := fun c f => congrArg (· v) (fderiv_const_smul (diff f) c) }
  obtain ⟨l,h⟩ := L.exists_extend
  exact ⟨l, fun f hf => LinearMap.congr_fun h ⟨f,hf⟩⟩

public section
variable [Strip]
/-- A linear extension of directional differentiation. -/
def realDiff (v : ℝ × ℝ) : Scalar →ₗ[ℝ] Scalar where
  toFun f y := (diff_exists v y).choose (out f)
  map_add' f g := by
    ext y
    have h : out (f + g) = out f + out g := by
      ext; simp only [out, Pi.add_apply]; split <;> simp
    rw [h, map_add]
    rfl
  map_smul' c f := by
    ext y
    have h : out (c • f) = c • out f := by
      funext z; simp only [out, Pi.smul_apply]; split <;> simp
    rw [h, map_smul]
    rfl

lemma realDiff_apply (v : ℝ × ℝ) (f : Scalar) (y : Base)
    (hf : DifferentiableAt ℝ (out f) y) :
    realDiff v f y = fderiv ℝ (out f) y v :=
  (diff_exists v y).choose_spec _ hf

variable {K : Type} [RCLike K]

@[expose] section

/-- RCLike extension, also selected on nonregular inputs. -/
def baseDir (v : ℝ × ℝ) : (Base → K) →ₗ[ℝ] (Base → K) where
  toFun f y := (realDiff v (RCLike.reLm ∘ f) y : K) +
    (realDiff v (RCLike.imLm ∘ f) y : K) * RCLike.I
  map_add' f g := by
    have h (l : K →ₗ[ℝ] ℝ) : l ∘ (f+g) = l ∘ f + l ∘ g :=
      funext fun y => map_add l _ _
    funext y
    rw [h RCLike.reLm, h RCLike.imLm, map_add, map_add]
    simp; ring
  map_smul' c f := by
    have h (l : K →ₗ[ℝ] ℝ) : l ∘ (c • f) = c • (l ∘ f) :=
      funext fun y => map_smul l _ _
    funext y
    rw [h RCLike.reLm, h RCLike.imLm, map_smul, map_smul]
    simp [RCLike.real_smul_eq_coe_mul]; ring

def T : (Base → K) →ₗ[ℝ] (Base → K) := baseDir (1,0)

def X : (Base → K) →ₗ[ℝ] (Base → K) := baseDir (0,1)

def D : (Base → K) →ₗ[ℝ] (Base → K) :=
  (r * (1 - F*b)) • T - (x * F) • X

def N : (Base → K) →ₗ[ℝ] (Base → K) :=
  -(r*b) • T - x • X

end
end

/-! Basic strip geometry and the chart criterion for regularity. -/

public section
variable {E : Type} {k : ℕ∞ω}

lemma cm_restrict_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {M : Mfd m} {s : Set M} (hs : IsOpen s) {f : M → E} (h : Reg M k) :
    Cm (M.restrict hs) k (f ∘ Subtype.val) ↔ CmOn M k f s := by
  constructor
  · intro hr
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact fun _ h' => h'.elim
    have hi : CdOn M (M.restrict hs) k (M.valOpen hs hne).symm s :=
      fun _ hx => (cdAt_valOpen_symm hs hne hx (h.id _)).cdWithinAt
    exact (hr.comp_cdOn hi).congr (fun _ hx => congrArg f (val_valOpen_symm hs hne hx).symm)
  · intro hf
    exact cmOn_univ.mp (hf.comp (cd_val hs h).cdOn (fun y _ => y.2))

variable [Strip]

lemma t_lt (y : Base) : t y < Strip.top := y.2.1

lemma x_mem (y : Base) : x y ∈ Ioo 0 Strip.edge := y.2.2

lemma x_pos (y : Base) : 0 < x y := (x_mem y).1

lemma x_lt_one (y : Base) : x y < 1 := (x_mem y).2.trans_le (Strip.upper.trans (by norm_num))

lemma r_pos (y : Base) : 0 < r y := inv_pos.mpr (x_pos y)

lemma F_apply (y : Base) : F y = 1/2 - x y := rfl
lemma r_apply (y : Base) : r y = (x y)⁻¹ := rfl
lemma b_apply (y : Base) : b y = Strip.slope (x y) := rfl

lemma b_pos (y : Base) : 0 < b y := Strip.tilt _ (x_mem y)
lemma space_pos (y : Base) : 0 < 1 - F y * b y := Strip.space _ (x_mem y)

@[simp] lemma x_mul_r_apply (y : Base) : x y * r y = 1 := mul_inv_cancel₀ (x_pos y).ne'
@[simp] lemma r_mul_x_apply (y : Base) : r y * x y = 1 := inv_mul_cancel₀ (x_pos y).ne'

@[simp] lemma x_mul_r : x * r = 1 := funext x_mul_r_apply
@[simp] lemma r_mul_x : r * x = 1 := funext r_mul_x_apply

lemma strip_nonempty : strip.Nonempty :=
  ⟨(Strip.top - 1, 1/2), sub_lt_self Strip.top zero_lt_one, by norm_num, Strip.horizon⟩

instance : Nonempty Base := strip_nonempty.to_subtype

-- Avoid an expensive failed search in `ring`.

scoped instance : CharZero Scalar :=
  (Pi.evalRingHom (fun _ : Base => ℝ) (Classical.ofNonempty)).charZero

lemma strip_convex : Convex ℝ strip := (convex_Iio _).prod (convex_Ioo _ _)

lemma base_reg : Reg baseMfd k := (reg_line.prod reg_line).restrict strip_open

section Out
variable [Zero E]

lemma out_mem (f : Base → E) {y} (hy : y ∈ strip) : out f y = f ⟨y,hy⟩ := dite_eq_left hy

@[simp] lemma out_coe (f : Base → E) (y : Base) : out f y.val = f y := out_mem f y.prop

lemma out_eqOn {f : Base → E} {g : ℝ × ℝ → E} (h : ∀ y : Base, f y = g y.val) :
    EqOn (out f) g strip := fun _ hy => (out_mem _ hy).trans (h ⟨_,hy⟩)

lemma out_eventuallyEq {f : Base → E} {g : ℝ × ℝ → E} (h : ∀ y : Base, f y = g y.val)
    (y : Base) : out f =ᶠ[𝓝 y.val] g :=
  mem_of_superset (strip_open.mem_nhds y.prop) (out_eqOn h)
end Out

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Base → E}

lemma regular_of_contDiffOn {g : ℝ × ℝ → E} (h : ContDiffOn ℝ k g strip) :
    Regular k (fun y => g y.val) :=
  (cm_restrict_iff strip_open (reg_line.prod reg_line)).mpr ((cmOn_iff_contDiffOn _).mpr h)

lemma regular_iff : Regular k f ↔ ContDiffOn ℝ k (out f) strip := by
  have h := cm_restrict_iff strip_open (f := out f) ((reg_line (k := k)).prod reg_line)
  have he : out f ∘ Subtype.val = f := funext (out_coe f)
  rw [he] at h
  exact h.trans (cmOn_iff_contDiffOn _)

lemma Regular.contDiffOn_out (hf : Regular k f) : ContDiffOn ℝ k (Ancient.out f) strip :=
  regular_iff.mp hf

lemma Regular.contDiffAt_out (hf : Regular k f) (y : Base) :
    ContDiffAt ℝ k (out f) y.val :=
  hf.contDiffOn_out.contDiffAt (strip_open.mem_nhds y.prop)

lemma Regular.hasFDerivAt_out (hf : Regular 1 f) (y : Base) :
    HasFDerivAt (out f) (fderiv ℝ (out f) y.val) y.val :=
  ((hf.contDiffAt_out y).differentiableAt one_ne_zero).hasFDerivAt

lemma t_regular : Regular k t := regular_of_contDiffOn contDiffOn_fst

lemma x_regular : Regular k x := regular_of_contDiffOn contDiffOn_snd

lemma F_regular : Regular k F := (cm_const (y := 1/2)).sub x_regular

lemma r_regular : Regular k r := x_regular.inv fun y => (x_pos y).ne'

lemma b_regular (hk : k ≤ ∞ := by first | assumption | decide | simp) : Regular k b :=
  regular_of_contDiffOn ((Strip.smooth.of_le hk).comp contDiffOn_snd (fun _ h => h.2))

section
variable {K : Type} [RCLike K] {f : Base → K}

lemma baseDir_of_hasFDerivAt (v : ℝ × ℝ) {y : Base} {L : ℝ × ℝ →L[ℝ] K}
    (hf : HasFDerivAt (out f) L y.val) :
    baseDir v f y = L v := by
  have aux (p : K →L[ℝ] ℝ) : realDiff v (p ∘ f) y = p (L v) := by
    have hp : HasFDerivAt (out (p ∘ f)) (p.comp L) y.val :=
      (p.hasFDerivAt.comp _ hf).congr_of_eventuallyEq
        (out_eventuallyEq (fun z => by simp) y)
    rw [realDiff_apply _ _ _ hp.differentiableAt, hp.fderiv]
    rfl
  change (realDiff v (RCLike.reCLM ∘ f) y : K) +
    (realDiff v (RCLike.imCLM ∘ f) y : K) * RCLike.I = _
  rw [aux, aux]
  exact RCLike.re_add_im _

lemma baseDir_apply (v : ℝ × ℝ) (hf : Regular 1 f) (y : Base) :
    baseDir v f y = fderiv ℝ (out f) y.val v :=
  baseDir_of_hasFDerivAt v (hf.hasFDerivAt_out y)

lemma T_apply (hf : Regular 1 f) (y : Base) :
    T f y = fderiv ℝ (out f) y.val (1,0) := baseDir_apply _ hf y

lemma X_apply (hf : Regular 1 f) (y : Base) :
    X f y = fderiv ℝ (out f) y.val (0,1) := baseDir_apply _ hf y

lemma D_eq (f : Base → K) : D f = (r * (1 - F*b)) • T f - (x*F) • X f := rfl

lemma N_eq (f : Base → K) : N f = -(r*b) • T f - x • X f := rfl

end

end

/-!
# The strip differential algebra

Regularity rules, Leibniz, and unconditional commutation with real-linear maps.
-/

public section

variable [Strip] {k : ℕ∞ω} {K J : Type} [RCLike K] [RCLike J]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
         {f g : Base → E}

namespace Regular

lemma of_le {j} (hf : Regular k f) (h : j ≤ k) : Regular j f := Cm.of_le hf h

lemma const (c : E) : Regular k (fun _ => c) := cm_const

lemma zero : Regular k (0 : Base → E) := const 0

lemma add (hf : Regular k f) (hg : Regular k g) : Regular k (f + g) := Cm.add hf hg

lemma neg (hf : Regular k f) : Regular k (-f) := Cm.neg hf

lemma sub (hf : Regular k f) (hg : Regular k g) : Regular k (f - g) := Cm.sub hf hg

lemma smul {a : Scalar} (ha : Regular k a) (hf : Regular k f) :
    Regular k (a • f) := Cm.smul ha hf

lemma const_smul (hf : Regular k f) (c : ℝ) : Regular k (c • f) :=
  (const c).smul hf

variable {u v : Base → K}

lemma one : Regular k (1 : Base → K) := const 1

lemma mul (hu : Regular k u) (hv : Regular k v) : Regular k (u * v) := Cm.mul hu hv

lemma pow (hu : Regular k u) (n : ℕ) : Regular k (u ^ n) := Cm.pow hu n

lemma inv (hu : Regular k u) (h : ∀ y, u y ≠ 0) : Regular k (u⁻¹) := Cm.inv hu h

lemma div (hu : Regular k u) (hv : Regular k v) (h : ∀ y, v y ≠ 0) :
    Regular k (u / v) := Cm.div hu hv h

end Regular

@[expose] def regularSubmodule (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ∞ω) :
    Submodule ℝ (Base → E) where
  carrier := {f | Regular k f}
  zero_mem' := Regular.zero
  add_mem' := fun h h' => Regular.add h h'
  smul_mem' := fun c _ h => Regular.const_smul h c

end

variable (v : ℝ × ℝ) {f g : Base → K} {a : Scalar}

lemma baseDir_const (c : K) : baseDir v (fun _ => c) = 0 := by
  funext y
  exact baseDir_of_hasFDerivAt v
    ((hasFDerivAt_const (𝕜 := ℝ) c y.val).congr_of_eventuallyEq
      (out_eventuallyEq (fun _ => rfl) y))

lemma baseDir_mul (hf : Regular 1 f) (hg : Regular 1 g) :
    baseDir v (f * g) = baseDir v f * g + f * baseDir v g := by
  funext y
  have h := (hf.hasFDerivAt_out y).mul (hg.hasFDerivAt_out y)
  rw [baseDir_of_hasFDerivAt v (h.congr_of_eventuallyEq
    (out_eventuallyEq (f := f*g) (fun _ => by simp) y))]
  simp [baseDir_apply v hf, baseDir_apply v hg, add_comm, mul_comm]

lemma baseDir_smul (ha : Regular 1 a) (hf : Regular 1 f) :
    baseDir v (a • f) = baseDir v a • f + a • baseDir v f := by
  funext y
  have h := (ha.hasFDerivAt_out y).smul (hf.hasFDerivAt_out y)
  rw [baseDir_of_hasFDerivAt v (h.congr_of_eventuallyEq
    (out_eventuallyEq (f := a • f) (fun _ => by simp) y))]
  simp [baseDir_apply v ha, baseDir_apply v hf, add_comm]

private lemma baseDir_eval (l : K →ₗ[ℝ] ℝ) (f : Base → K) (y : Base) :
    l (baseDir v f y) = realDiff v (l ∘ f) y := by
  have lm (a b : ℝ) : l (a + b * (RCLike.I : K)) = l 1 * a + l RCLike.I * b := by
    simpa [RCLike.real_smul_eq_coe_mul, mul_comm] using
      show l (a • 1 + b • RCLike.I) = a • l 1 + b • l RCLike.I from by rw [map_add, map_smul, map_smul]
  have h : l ∘ f = l 1 • (RCLike.reLm ∘ f) + l RCLike.I • (RCLike.imLm ∘ f) := by
    funext y
    exact (congrArg l (RCLike.re_add_im (f y)).symm).trans (lm _ _)
  rw [h, map_add, map_smul, map_smul]
  exact lm _ _

lemma baseDir_comp (l : K →ₗ[ℝ] J) (f : Base → K) :
    baseDir v (l ∘ f) = l ∘ baseDir v f := by
  funext y
  have h (u : J →ₗ[ℝ] ℝ) : u (baseDir v (l ∘ f) y) = u (l (baseDir v f y)) :=
    (baseDir_eval ..).trans (baseDir_eval v (u.comp l) f y).symm
  exact RCLike.ext (h RCLike.reLm) (h RCLike.imLm)

lemma Regular.baseDir (hf : Regular (k+1) f) : Regular k (baseDir v f) := by
  rw [show Ancient.baseDir v f = _ from funext (baseDir_apply v (hf.of_le le_add_self))]
  exact regular_of_contDiffOn (g := fun y => fderiv ℝ (out f) y v)
    ((hf.contDiffOn_out.fderiv_of_isOpen strip_open le_rfl).clm_apply contDiffOn_const)

lemma T_const (c : K) : T (fun _ => c) = 0 := baseDir_const _ c

lemma T_mul (hf : Regular 1 f) (hg : Regular 1 g) :
    T (f * g) = T f * g + f * T g := baseDir_mul _ hf hg

lemma T_smul (ha : Regular 1 a) (hf : Regular 1 f) :
    T (a • f) = T a • f + a • T f := baseDir_smul _ ha hf

lemma T_comp (l : K →ₗ[ℝ] J) (f : Base → K) :
    T (l ∘ f) = l ∘ T f := baseDir_comp _ l f

lemma Regular.T (hf : Regular (k+1) f) : Regular k (T f) := hf.baseDir _

lemma X_const (c : K) : X (fun _ => c) = 0 := baseDir_const _ c

lemma X_mul (hf : Regular 1 f) (hg : Regular 1 g) :
    X (f * g) = X f * g + f * X g := baseDir_mul _ hf hg

lemma X_smul (ha : Regular 1 a) (hf : Regular 1 f) :
    X (a • f) = X a • f + a • X f := baseDir_smul _ ha hf

lemma X_comp (l : K →ₗ[ℝ] J) (f : Base → K) :
    X (l ∘ f) = l ∘ X f := baseDir_comp _ l f

lemma Regular.X (hf : Regular (k+1) f) : Regular k (X f) := hf.baseDir _

lemma D_const (c : K) : D (fun _ => c) = 0 := by
  rw [D_eq, T_const, X_const, smul_zero, smul_zero, sub_self]

lemma D_mul (hf : Regular 1 f) (hg : Regular 1 g) :
    D (f * g) = D f * g + f * D g := by
  simp only [D_eq, T_mul hf hg, X_mul hf hg, smul_add, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm]
  abel

lemma D_smul (ha : Regular 1 a) (hf : Regular 1 f) :
    D (a • f) = D a • f + a • D f := by
  simp only [D_eq, T_smul ha hf, X_smul ha hf]
  module

lemma D_comp (l : K →ₗ[ℝ] J) (f : Base → K) :
    D (l ∘ f) = l ∘ D f := by
  rw [D_eq, T_comp, X_comp, D_eq]
  funext y
  simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply', map_sub, map_smul]

lemma Regular.D (hf : Regular (k+1) f) (hk : k ≤ ∞ := by first | assumption | decide | simp) :
    Regular k (D f) :=
  ((r_regular.mul (one.sub (F_regular.mul (b_regular hk)))).smul hf.T).sub
    ((x_regular.mul F_regular).smul hf.X)

lemma N_const (c : K) : N (fun _ => c) = 0 := by
  rw [N_eq, T_const, X_const, smul_zero, smul_zero, sub_self]

lemma N_mul (hf : Regular 1 f) (hg : Regular 1 g) :
    N (f * g) = N f * g + f * N g := by
  simp only [N_eq, T_mul hf hg, X_mul hf hg, smul_add, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm]
  abel

lemma N_smul (ha : Regular 1 a) (hf : Regular 1 f) :
    N (a • f) = N a • f + a • N f := by
  simp only [N_eq, T_smul ha hf, X_smul ha hf]
  module

lemma N_comp (l : K →ₗ[ℝ] J) (f : Base → K) :
    N (l ∘ f) = l ∘ N f := by
  rw [N_eq, T_comp, X_comp, N_eq]
  funext y
  simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply', map_sub, map_smul]

lemma Regular.N (hf : Regular (k+1) f) (hk : k ≤ ∞ := by first | assumption | decide | simp) :
    Regular k (N f) :=
  ((r_regular.mul (b_regular hk)).neg.smul hf.T).sub (x_regular.smul hf.X)

end

/-! Derivatives of background coefficients, and the frame commutator. -/

public section
variable [Strip] {K : Type} [RCLike K]

lemma D_eq' (f : Base → K) : D f = r • T f + F • N f := by
  rw [D_eq, N_eq]
  module

lemma T_eq (f : Base → K) : T f = x • (D f - F • N f) := by
  rw [D_eq', add_sub_cancel_right, smul_smul, x_mul_r, one_smul]

lemma X_eq (f : Base → K) : X f = - (r • (N f + (r*b) • T f)) := by
  rw [N_eq, neg_smul, sub_eq_add_neg, add_comm (-_), add_assoc, neg_add_cancel, add_zero,
    smul_neg, neg_neg, smul_smul, r_mul_x, one_smul]

lemma baseDir_t (v : ℝ × ℝ) : baseDir v t = fun _ => v.1 := by
  funext y
  exact baseDir_of_hasFDerivAt v ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.congr_of_eventuallyEq
    (out_eventuallyEq (fun _ => rfl) y))

lemma baseDir_x (v : ℝ × ℝ) : baseDir v x = fun _ => v.2 := by
  funext y
  exact baseDir_of_hasFDerivAt v ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.congr_of_eventuallyEq
    (out_eventuallyEq (fun _ => rfl) y))

lemma baseDir_radial {g : ℝ → K} {g' : ℝ → K}
    (hg : ∀ u ∈ Ioo 0 Strip.edge, HasDerivAt g (g' u) u) (v : ℝ × ℝ) :
    baseDir v (g ∘ x) = v.2 • (g' ∘ x) := by
  funext y
  have h := (hg _ (x_mem y)).hasFDerivAt.comp y.val (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have h' := baseDir_of_hasFDerivAt v (h.congr_of_eventuallyEq
    (out_eventuallyEq (f := g ∘ x) (fun _ => rfl) y))
  simpa [x] using h'

lemma T_radial {g : ℝ → K} (hg : ∀ u ∈ Ioo 0 Strip.edge, DifferentiableAt ℝ g u) :
    T (g ∘ x) = 0 := by
  rw [T, baseDir_radial (fun u hu => (hg u hu).hasDerivAt)]
  exact zero_smul _ _

lemma X_radial {g g' : ℝ → K} (hg : ∀ u ∈ Ioo 0 Strip.edge, HasDerivAt g (g' u) u) :
    X (g ∘ x) = g' ∘ x := by
  rw [X, baseDir_radial hg]
  exact one_smul _ _

lemma T_one : T (1 : Base → K) = 0 := T_const 1

lemma X_one : X (1 : Base → K) = 0 := X_const 1

lemma D_one : D (1 : Base → K) = 0 := D_const 1

lemma N_one : N (1 : Base → K) = 0 := N_const 1

lemma T_t : T t = 1 := baseDir_t _
lemma T_x : T x = 0 := baseDir_x _
lemma X_t : X t = 0 := baseDir_t _
lemma X_x : X x = 1 := baseDir_x _

lemma T_r : T r = 0 :=
  T_radial (g := fun u => u⁻¹) (fun _ hu => (hasDerivAt_inv hu.1.ne').differentiableAt)

lemma X_r : X r = -(r^2) := by
  change X ((fun u => u⁻¹) ∘ x) = _
  exact X_radial (g' := fun u => -((u⁻¹)^2)) (fun u hu => by
    simpa only [inv_pow] using hasDerivAt_inv hu.1.ne')

lemma T_F : T F = 0 := by
  rw [F, map_sub, show T (1/2 : Scalar) = 0 from T_const (1/2:ℝ), T_x, sub_zero]

lemma X_F : X F = -1 := by
  rw [F, map_sub, show X (1/2 : Scalar) = 0 from X_const (1/2:ℝ), X_x, zero_sub]

lemma T_b : T b = 0 :=
  T_radial fun _ hu => (Strip.smooth.contDiffAt (isOpen_Ioo.mem_nhds hu)).differentiableAt (by decide)

lemma N_t : N t = -(r*b) := by rw [N_eq, T_t, X_t, smul_zero, smul_eq_mul, mul_one, sub_zero]
lemma N_x : N x = -x := by rw [N_eq, T_x, X_x, smul_zero, smul_eq_mul, mul_one, zero_sub]
lemma N_F : N F = x := by
  rw [N_eq, T_F, X_F, smul_zero, smul_eq_mul, mul_neg_one, sub_neg_eq_add, zero_add]
lemma N_r : N r = r := by
  rw [N_eq, T_r, X_r, smul_zero, smul_eq_mul, mul_neg, sq, ←mul_assoc, x_mul_r]
  simp

lemma D_t : D t = r * (1-F*b) := by
  rw [D_eq, T_t, X_t, smul_zero, smul_eq_mul, mul_one, sub_zero]
lemma D_x : D x = -(F*x) := by rw [D_eq', T_x, N_x, smul_zero, zero_add, smul_eq_mul, mul_neg]
lemma D_F : D F = F*x := by rw [D_eq', T_F, N_F, smul_zero, zero_add, smul_eq_mul]
lemma D_r : D r = F*r := by rw [D_eq', T_r, N_r, smul_zero, zero_add, smul_eq_mul]

variable {f : Base → K}

lemma baseDir_baseDir_apply (v w : ℝ × ℝ) (hf : Regular 2 f) (y : Base) :
    baseDir v (baseDir w f) y = fderiv ℝ (fderiv ℝ (out f)) y.val v w := by
  have h := (((hf.contDiffAt_out y).fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const w _)
  rw [baseDir_of_hasFDerivAt v (h.congr_of_eventuallyEq
    (out_eventuallyEq (baseDir_apply w (hf.of_le (by decide))) y))]
  simp

lemma baseDir_comm (v w : ℝ × ℝ) (hf : Regular 2 f) :
    baseDir v (baseDir w f) = baseDir w (baseDir v f) := by
  funext y
  rw [baseDir_baseDir_apply _ _ hf, baseDir_baseDir_apply _ _ hf]
  exact (hf.contDiffAt_out y).isSymmSndFDerivAt (by simp) ..

lemma T_X (hf : Regular 2 f) : T (X f) = X (T f) := baseDir_comm _ _ hf

lemma T_N (hf : Regular 2 f) : T (N f) = N (T f) := by
  rw [N_eq, N_eq, map_sub,
    T_smul (r_regular.mul b_regular).neg hf.T, T_smul x_regular hf.X, T_X hf,
    map_neg, T_mul r_regular b_regular, T_r, T_b, T_x]
  simp

lemma T_D (hf : Regular 2 f) : T (D f) = D (T f) := by
  rw [D_eq', D_eq', map_add, T_smul r_regular hf.T, T_smul F_regular hf.N, T_N hf, T_r, T_F]
  simp

lemma N_D (hf : Regular 2 f) : N (D f) = D (N f) + D f + (x - F) • N f := by
  simp only [D_eq']
  rw [map_add, N_smul r_regular hf.T, N_smul F_regular hf.N, T_N hf, N_r, N_F, sub_smul]
  abel

end

/-! The Poincaré lemma in the strip frame. -/

public section
variable [Strip] {k : ℕ∞ω}

section
variable {K : Type} [RCLike K] {f : Base → K}

lemma fderiv_out_apply (hf : Regular 1 f) (y : Base) (v : ℝ × ℝ) :
    fderiv ℝ (out f) y.val v = v.1 • T f y + v.2 • X f y := by
  have e : v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ) = v := by ext <;> simp
  rw [T_apply hf, X_apply hf, ← map_smul, ← map_smul, ← map_add, e]

lemma constant_of_DN_zero (hf : Regular 1 f) (hD : D f = 0) (hN : N f = 0)
    (y y' : Base) : f y = f y' := by
  have hT : T f = 0 := by rw [T_eq, hD, hN]; simp
  have hX : X f = 0 := by rw [X_eq, hN, hT]; simp
  rw [← out_coe f y, ← out_coe f y']
  refine strip_open.is_const_of_fderiv_eq_zero strip_convex.isPreconnected
    (hf.contDiffOn_out.differentiableOn one_ne_zero) ?_ y.prop y'.prop
  intro z hz
  refine ContinuousLinearMap.ext fun v => (fderiv_out_apply hf ⟨z,hz⟩ v).trans ?_
  simp [hT, hX]

end

variable {a c : Scalar}

lemma exists_primitive_TX (ha : Regular k a) (hc : Regular k c)
    (hk : 1 ≤ k) (hk' : k ≤ ∞) (h : T c = X a) :
    ∃ f : Scalar, Regular (k+1) f ∧ T f = a ∧ X f = c := by
  let form : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun y =>
    out a y • ContinuousLinearMap.fst ℝ ℝ ℝ + out c y • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hr : ContDiffOn ℝ k form strip :=
    (ha.contDiffOn_out.smul contDiffOn_const).add (hc.contDiffOn_out.smul contDiffOn_const)
  have he (y : Base) (v w : ℝ × ℝ) :
      fderiv ℝ form y.val v w =
        (v.1*T a y + v.2*X a y)*w.1 + (v.1*T c y + v.2*X c y)*w.2 := by
    have hF := (((ha.of_le hk).hasFDerivAt_out y).smul
      (hasFDerivAt_const (ContinuousLinearMap.fst ℝ ℝ ℝ) _)).add
      (((hc.of_le hk).hasFDerivAt_out y).smul
        (hasFDerivAt_const (ContinuousLinearMap.snd ℝ ℝ ℝ) _))
    change HasFDerivAt form _ _ at hF
    rw [hF.fderiv]
    simp [fderiv_out_apply (ha.of_le hk), fderiv_out_apply (hc.of_le hk)]
  have hsym (y : Base) (v w : ℝ × ℝ) : fderiv ℝ form y.val v w = fderiv ℝ form y.val w v := by
    rw [he, he, h]
    ring
  obtain ⟨g,hg⟩ := strip_convex.exists_forall_hasFDerivAt_of_fderiv_symmetric
    strip_open ((hr.of_le hk).differentiableOn one_ne_zero) (fun z hz => hsym ⟨z,hz⟩)
  let f : Scalar := fun y => g y.val
  have hdir (v) (y : Base) : baseDir v f y = form y.val v :=
    baseDir_of_hasFDerivAt v ((hg _ y.prop).congr_of_eventuallyEq
      (out_eventuallyEq (fun _ => rfl) y))
  refine ⟨f, regular_of_contDiffOn ?_, ?_, ?_⟩
  · rw [contDiffOn_succ_iff_fderiv_of_isOpen strip_open]
    refine ⟨fun _ hz => (hg _ hz).differentiableAt.differentiableWithinAt, ?_,
      hr.congr fun _ hz => (hg _ hz).fderiv⟩
    exact fun he => False.elim ((hk'.trans_lt (by decide)).ne he)
  · funext y
    exact (hdir (1,0) y).trans (by simp [form])
  · funext y
    exact (hdir (0,1) y).trans (by simp [form])

/-- A pair of null derivative components satisfying the frame commutator relation
comes from a scalar. -/
lemma exists_primitive (ha : Regular k a) (hc : Regular k c)
    (hk : 1 ≤ k) (hk' : k ≤ ∞)
    (h : D c - N a + a + (x-F)*c = 0) :
    ∃ f : Scalar, Regular (k+1) f ∧ D f = a ∧ N f = c := by
  -- Change from (D,N) to (T,N), then (T,X).
  let τ : Scalar := x * (a - F*c)
  have hτ : Regular k τ := x_regular.mul (ha.sub (F_regular.mul hc))
  have hTN : T c = N τ := by
    unfold τ
    rw [T_eq, smul_eq_mul, smul_eq_mul,
        N_mul x_regular ((ha.sub (F_regular.mul hc)).of_le hk),
        map_sub, N_mul F_regular (hc.of_le hk), N_F, N_x]
    linear_combination x * h

  let ξ : Scalar := -(r * (c + r*b*τ))
  have rb : Regular k (r*b) := r_regular.mul (b_regular hk')
  have hξ : Regular k ξ := (r_regular.mul (hc.add (rb.mul hτ))).neg
  have hTX : T ξ = X τ := by
    unfold ξ
    rw [X_eq, map_neg, T_mul r_regular ((hc.add (rb.mul hτ)).of_le hk),
        map_add, T_mul (rb.of_le hk) (hτ.of_le hk), T_mul r_regular b_regular,
        T_b, T_r, hTN]
    simp only [zero_mul, mul_zero, zero_add, smul_eq_mul]

  obtain ⟨f,hf,hT,hX⟩ := exists_primitive_TX hτ hξ hk hk' hTX
  have hN : N f = c := by
    rw [N_eq, hT, hX]
    simp only [smul_eq_mul, ξ]
    rw [mul_neg, ← mul_assoc x r, x_mul_r, one_mul, neg_mul]
    abel
  refine ⟨f,hf,?_,hN⟩
  rw [D_eq', hN, hT, smul_eq_mul, smul_eq_mul]
  unfold τ
  rw [← mul_assoc, r_mul_x, one_mul, sub_add_cancel]

end

/-! ## Bounds on the ancient strip -/

open Asymptotics

public section

variable [Strip]

/-- Approach infinity uniformly in time. -/
@[expose] def atFar : Filter Base := comap x (𝓝[>] 0)

lemma eventually_atFar {P : Base → Prop} :
    (∀ᶠ p in atFar, P p) ↔ ∃ a > (0 : ℝ), ∀ p, x p ≤ a → P p := by
  rw [atFar, eventually_comap, Filter.eventually_iff, mem_nhdsGT_iff_exists_Ioc_subset]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, fun p hp => h ⟨x_pos p, hp⟩ p rfl⟩
  · rintro ⟨a, ha, h⟩
    refine ⟨a, ha, ?_⟩
    rintro u hu p rfl
    exact h p hu.2

lemma tendsto_x_atFar : Tendsto x atFar (𝓝[>] 0) := tendsto_comap

lemma tendsto_x_atFar_zero : Tendsto x atFar (𝓝 0) :=
  tendsto_x_atFar.mono_right nhdsWithin_le_nhds

variable {s w : ℝ} {E G R : Type}

private lemma norm_weight (p : Base) : ‖x p ^ s‖ = x p ^ s :=
  Real.norm_of_nonneg (Real.rpow_nonneg (x_pos p).le s)

section
variable [Norm E] {f g : Base → E}

lemma far_iff : Far s f ↔ f =O[atFar] (fun p => x p ^ s) := by
  simp only [isBigO_iff, norm_weight, eventually_atFar]
  constructor
  · rintro ⟨a, ha, C, h⟩; exact ⟨C, a, ha, h⟩
  · rintro ⟨C, a, ha, h⟩; exact ⟨a, ha, C, h⟩

lemma Far.bigO (h : Far s f) : f =O[atFar] (fun p => x p ^ s) := far_iff.mp h

lemma Far.bound (h : Far s f) :
    ∃ C > (0 : ℝ), ∀ᶠ p in atFar, ‖f p‖ ≤ C * x p ^ s := by
  simpa only [isBigO_iff', norm_weight] using h.bigO

lemma Far.of_bound (C : ℝ) (h : ∀ᶠ p in atFar, ‖f p‖ ≤ C * x p ^ s) : Far s f :=
  far_iff.mpr (IsBigO.of_bound C (by simpa only [norm_weight]))

lemma Far.congr (hf : Far s f) (h : f =ᶠ[atFar] g) : Far s g :=
  far_iff.mpr (hf.bigO.congr' h (by rfl))

lemma Far.weaken (h : Far s f) (hw : w ≤ s) : Far w f := by
  refine far_iff.mpr (h.bigO.trans (isBigO_of_le _ fun p => ?_))
  rw [norm_weight, norm_weight]
  exact Real.rpow_le_rpow_of_exponent_ge (x_pos p)
    (p.prop.2.2.le.trans (Strip.upper.trans (by norm_num))) hw

lemma Far.const (c : E) : Far 0 (fun _ => c) :=
  .of_bound ‖c‖ (Eventually.of_forall fun _ => by simp)
end

section
variable [SeminormedAddCommGroup E] {f g : Base → E}

lemma Far.of_isBigO [Norm G] {h : Base → G} (hf : Far s f) (hh : h =O[atFar] f) :
    Far s h := far_iff.mpr (hh.trans hf.bigO)

lemma Far.of_le [Norm G] {h : Base → G} (hf : Far s f)
    (hh : ∀ p, ‖h p‖ ≤ ‖f p‖) : Far s h :=
  hf.of_isBigO (isBigO_of_le _ hh)

lemma Far.of_tendsto {c : E} (h : Tendsto f atFar (𝓝 c)) : Far 0 f :=
  far_iff.mpr ((h.isBigO_one ℝ).congr_right fun _ => (Real.rpow_zero _).symm)

lemma Far.zero : Far s (0 : Base → E) :=
  .of_bound 0 (Eventually.of_forall fun _ => by simp)

lemma Far.add (hf : Far s f) (hg : Far s g) : Far s (f + g) :=
  far_iff.mpr (hf.bigO.add hg.bigO)

lemma Far.neg (hf : Far s f) : Far s (-f) := hf.of_le fun _ => le_of_eq (norm_neg _)

lemma Far.sub (hf : Far s f) (hg : Far s g) : Far s (f - g) :=
  far_iff.mpr (hf.bigO.sub hg.bigO)

variable [SeminormedRing R] [Module R E] [IsBoundedSMul R E] {h : Base → R}

lemma Far.smul (hh : Far s h) (hf : Far w f) : Far (s + w) (h • f) :=
  far_iff.mpr ((hh.bigO.smul hf.bigO).congr_right fun p =>
    (Real.rpow_add (x_pos p) _ _).symm)

lemma Far.const_smul (c : R) (hf : Far s f) : Far s (c • f) := by
  exact ((Far.const c).smul hf).weaken (zero_add _).symm.le
end

lemma Far.mul [SeminormedRing R] {f g : Base → R} (hf : Far s f) (hg : Far w g) :
    Far (s + w) (f * g) := hf.smul hg

lemma Far.tendsto [NormedAddCommGroup E] {f : Base → E} (hf : Far s f) (hs : 0 < s) :
    Tendsto f atFar (𝓝 0) :=
  hf.bigO.trans_tendsto (tendsto_x_atFar_zero.rpow_const_nhds_zero hs)

lemma far_x : Far 1 x := by
  rw [far_iff]; simp only [Real.rpow_one]
  exact isBigO_refl _ _

lemma far_r : Far (-1) r := by
  rw [far_iff]; simp only [Real.rpow_neg_one]
  exact isBigO_refl _ _

lemma far_F : Far 0 F := (Far.const (1 / 2 : ℝ)).sub (far_x.weaken zero_le_one)

section
variable [Norm E] {f : Base → E}

lemma Bdd.bound (hf : Bdd f) {l u : ℝ} (hl : 0 < l) (hu : u < Strip.edge) :
    ∃ C > (0 : ℝ), ∀ p, x p ∈ Icc l u → ‖f p‖ ≤ C := by
  obtain ⟨C, h⟩ := hf l u hl hu
  exact ⟨max C 1, lt_max_of_lt_right zero_lt_one,
    fun p hp => (h p hp).trans (le_max_left _ _)⟩

lemma Bdd.const (c : E) : Bdd (fun _ => c) :=
  fun _ _ _ _ => ⟨_, fun _ _ => le_rfl⟩

lemma Bdd.of_le [Norm G] {h : Base → G} (hf : Bdd f)
    (hh : ∀ p, ‖h p‖ ≤ ‖f p‖) : Bdd h := by
  intro l u hl hu
  obtain ⟨C, hC⟩ := hf l u hl hu
  exact ⟨C, fun p hp => (hh p).trans (hC p hp)⟩

lemma Bdd.outer_bound (hf : Bdd f) (ff : Far 0 f) {u : ℝ} (hu : u < Strip.edge) :
    ∃ C : ℝ, ∀ p, x p ≤ u → ‖f p‖ ≤ C := by
  obtain ⟨a, ha, C, hC⟩ := ff
  obtain ⟨D, hD⟩ := hf a u ha hu
  refine ⟨max C D, fun p hp => ?_⟩
  rcases le_total (x p) a with h | h
  · apply le_max_of_le_left; simpa only [Real.rpow_zero, mul_one] using hC p h
  · exact le_max_of_le_right (hD p ⟨h, hp⟩)
end

section
variable [SeminormedAddCommGroup E] {f g : Base → E}

lemma Bdd.comp_x {h : ℝ → E} (hh : ContinuousOn h (Ioo 0 Strip.edge)) :
    Bdd (h ∘ x) := by
  intro l u hl hu
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hh.mono (show Icc l u ⊆ Ioo _ _ from
      fun _ h => ⟨hl.trans_le h.1, h.2.trans_lt hu⟩))
  exact ⟨C, fun _ hp => hC _ hp⟩

lemma Bdd.zero : Bdd (0 : Base → E) := .const 0

lemma Bdd.add (hf : Bdd f) (hg : Bdd g) : Bdd (f + g) := by
  intro l u hl hu
  obtain ⟨C, hC⟩ := hf l u hl hu
  obtain ⟨D, hD⟩ := hg l u hl hu
  exact ⟨C + D, fun p hp => (norm_add_le _ _).trans (add_le_add (hC p hp) (hD p hp))⟩

lemma Bdd.neg (hf : Bdd f) : Bdd (-f) := hf.of_le fun _ => le_of_eq (norm_neg _)

lemma Bdd.sub (hf : Bdd f) (hg : Bdd g) : Bdd (f - g) := sub_eq_add_neg f g ▸ hf.add hg.neg

variable [SeminormedRing R] [Module R E] [IsBoundedSMul R E] {h : Base → R}

lemma Bdd.smul (hh : Bdd h) (hf : Bdd f) : Bdd (h • f) := by
  intro l u hl hu
  obtain ⟨C, C0, hC⟩ := hh.bound hl hu
  obtain ⟨D, hD⟩ := hf l u hl hu
  refine ⟨C * D, fun p hp => ?_⟩
  exact (norm_smul_le _ _).trans (mul_le_mul (hC p hp) (hD p hp) (norm_nonneg _) C0.le)

lemma Bdd.const_smul (c : R) (hf : Bdd f) : Bdd (c • f) := (Bdd.const c).smul hf
end

lemma Bdd.mul [SeminormedRing R] {f g : Base → R} (hf : Bdd f) (hg : Bdd g) :
    Bdd (f * g) := hf.smul hg

lemma bdd_x : Bdd x := Bdd.comp_x continuousOn_id
lemma bdd_F : Bdd F := (Bdd.const (1 / 2 : ℝ)).sub bdd_x
lemma bdd_r : Bdd r := Bdd.comp_x (continuousOn_id.inv₀ fun _ hp => hp.1.ne')
lemma bdd_b : Bdd b := Bdd.comp_x Strip.smooth.continuousOn

/-- Compact-bounded functions, as a submodule. -/
@[expose] def bddSpace (E : Type) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (Base → E) where
  carrier := {f | Bdd f}
  zero_mem' := Bdd.zero
  add_mem' := Bdd.add
  smul_mem' := fun c _ h => Bdd.const_smul c h

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient
