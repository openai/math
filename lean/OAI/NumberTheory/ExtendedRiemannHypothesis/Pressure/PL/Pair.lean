module

public import OAI.NumberTheory.Transcendence.Tensor.Price
public import Mathlib.Analysis.Normed.Module.TransferInstance

/-!
# Sites with intercepts

`Pair` is also an affine functional on the momentum plane:
`p P = ⟪p.site, P⟫ + p.b`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- A site with intercept, as in "Coefficients and powers". -/
@[ext]
structure Pair where
  /-- Position in the plane. -/
  site : Plane
  /-- Intercept. -/
  b : ℝ

namespace Pair

def toProd : Pair ≃ Plane × ℝ where
  toFun p := (p.site, p.b)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : NormedAddCommGroup Pair := toProd.normedAddCommGroup
instance : NormedSpace ℝ Pair := toProd.addEquiv.normedSpace ℝ

/-- Product coordinates as a linear isometry (max norm). -/
def prodIso : Pair ≃ₗᵢ[ℝ] Plane × ℝ where
  toLinearEquiv := toProd.addEquiv.linearEquiv ℝ
  norm_map' _ := rfl

instance : FiniteDimensional ℝ Pair :=
  prodIso.symm.toLinearEquiv.finiteDimensional

@[simp] lemma prodIso_apply (p : Pair) : prodIso p = (p.site, p.b) := rfl
@[simp] lemma prodIso_symm_apply (x) : prodIso.symm x = ⟨x.1,x.2⟩ := rfl

variable (p q : Pair) (r : ℝ) (P : Plane)

@[simp] lemma zero_site : (0 : Pair).site = 0 := rfl
@[simp] lemma zero_b : (0 : Pair).b = 0 := rfl
@[simp] lemma add_site : (p + q).site = p.site + q.site := rfl
@[simp] lemma add_b : (p + q).b = p.b + q.b := rfl
@[simp] lemma neg_site : (-p).site = -p.site := rfl
@[simp] lemma neg_b : (-p).b = -p.b := rfl
@[simp] lemma sub_site : (p - q).site = p.site - q.site := rfl
@[simp] lemma sub_b : (p - q).b = p.b - q.b := rfl
@[simp] lemma smul_site : (r • p).site = r • p.site := rfl
@[simp] lemma smul_b : (r • p).b = r • p.b := rfl

section
variable {X : Type*} [TopologicalSpace X]

@[fun_prop] lemma continuous_site {f : X → Pair} (hf : Continuous f) :
    Continuous (fun x => (f x).site) := (prodIso.continuous.comp hf).fst

@[fun_prop] lemma continuous_b {f : X → Pair} (hf : Continuous f) :
    Continuous (fun x => (f x).b) := (prodIso.continuous.comp hf).snd

@[fun_prop] lemma continuous_mk {f : X → Plane} {g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => Pair.mk (f x) (g x)) :=
  prodIso.symm.continuous.comp (hf.prodMk hg)

end

/-- Affine evaluation. -/
def eval (p : Pair) (P : Plane) : ℝ := ⟪p.site, P⟫ + p.b
instance : CoeFun Pair (fun _ => Plane → ℝ) := ⟨eval⟩

lemma apply_def : p P = ⟪p.site, P⟫ + p.b := rfl

@[simp] lemma mk_apply (x : Plane) (b : ℝ) (P : Plane) :
    Pair.mk x b P = ⟪x, P⟫ + b := rfl

@[simp] lemma apply_zero : p 0 = p.b := by simp [apply_def]
@[simp] lemma zero_apply : (0 : Pair) P = 0 := by simp [apply_def]

@[simp] lemma add_apply : (p + q) P = p P + q P := by
  simp only [apply_def, add_site, add_b, inner_add_left]
  ring

@[simp] lemma neg_apply : (-p) P = -p P := by
  simp only [apply_def, neg_site, neg_b, inner_neg_left]
  ring

@[simp] lemma sub_apply : (p - q) P = p P - q P := by simp [sub_eq_add_neg]

@[simp] lemma smul_apply : (r • p) P = r * p P := by
  simp [apply_def, real_inner_smul_left, mul_add]

@[fun_prop] lemma continuous_apply {X : Type*} [TopologicalSpace X]
    {f : X → Pair} {g : X → Plane} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x (g x)) := by
  simp_rw [apply_def]
  fun_prop

/-- Linear eval at a fixed momentum. -/
def evalLinear (P : Plane) : Pair →ₗ[ℝ] ℝ where
  toFun p := p P
  map_add' _ _ := add_apply ..
  map_smul' _ _ := smul_apply ..

/-- Linear map returning site. -/
def siteLinear : Pair →ₗ[ℝ] Plane where
  toFun := site
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear map returning intercept. -/
def bLinear : Pair →ₗ[ℝ] ℝ where
  toFun := b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma evalLinear_apply : evalLinear P p = p P := rfl
@[simp] lemma siteLinear_apply : siteLinear p = p.site := rfl
@[simp] lemma bLinear_apply : bLinear p = p.b := rfl

variable {ι : Type*}

@[simp] lemma sum_apply (s : Finset ι) (p : ι → Pair) (P : Plane) :
    (∑ i ∈ s, p i) P = ∑ i ∈ s, p i P := map_sum (evalLinear P) p s

@[simp] lemma sum_site (s : Finset ι) (p : ι → Pair) :
    (∑ i ∈ s, p i).site = ∑ i ∈ s, (p i).site := map_sum siteLinear p s

@[simp] lemma sum_b (s : Finset ι) (p : ι → Pair) :
    (∑ i ∈ s, p i).b = ∑ i ∈ s, (p i).b := map_sum bLinear p s

/-- At scale `t > 0`, displayed profile corresponds to physical profile. -/
def rescale (p : Pair) (t : ℝ) : Pair := ⟨p.site, p.b / t⟩

@[simp] lemma rescale_site : (p.rescale r).site = p.site := rfl
@[simp] lemma rescale_b : (p.rescale r).b = p.b / r := rfl

lemma rescale_apply {t : ℝ} (ht : t ≠ 0) (P : Plane) :
    p.rescale t P = p (t • P) / t := by
  simp only [apply_def, rescale_site, rescale_b, real_inner_smul_right]
  field_simp

@[simp] lemma rescale_one : p.rescale 1 = p := by
  exact Pair.ext rfl (div_one _)

lemma rescale_rescale (s t : ℝ) :
    (p.rescale s).rescale t = p.rescale (s * t) :=
  Pair.ext rfl (div_div ..)

lemma lipschitz : LipschitzWith ‖p.site‖₊ p := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [apply_def, add_sub_add_right_eq_sub, ← inner_sub_right,
    dist_eq_norm]
  exact abs_real_inner_le_norm ..

end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
