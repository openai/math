module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.TransferInstance

@[expose] public noncomputable section

open scoped RealInnerProductSpace

namespace OAI.NumberTheory.HeckeWeil.Prism

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A site with intercept. -/
@[ext]
structure Pair (V : Type*) where
  /-- Position in the space. -/
  site : V
  /-- Intercept. -/
  b : ℝ

namespace Pair

/-- Product decomposition. -/
def toProd : Pair V ≃ V × ℝ where
  toFun p := (p.site, p.b)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : NormedAddCommGroup (Pair V) := toProd.normedAddCommGroup

instance : NormedSpace ℝ (Pair V) where
  toModule := toProd.addEquiv.module ℝ
  norm_smul_le r p := by
    change ‖r • toProd p‖ ≤ ‖r‖ * ‖toProd p‖
    exact (norm_smul r (toProd p)).le

variable (p q : Pair V) (r : ℝ) (P : V)

section

omit [InnerProductSpace ℝ V]

@[simp] lemma zero_site : (0 : Pair V).site = 0 := rfl

@[simp] lemma zero_b : (0 : Pair V).b = 0 := rfl

@[simp] lemma add_site : (p + q).site = p.site + q.site := rfl

@[simp] lemma add_b : (p + q).b = p.b + q.b := rfl

@[simp] lemma neg_site : (-p).site = -p.site := rfl

@[simp] lemma neg_b : (-p).b = -p.b := rfl

@[simp] lemma sub_site : (p - q).site = p.site - q.site := rfl

@[simp] lemma sub_b : (p - q).b = p.b - q.b := rfl

end

@[simp] lemma smul_site : (r • p).site = r • p.site := rfl

@[simp] lemma smul_b : (r • p).b = r • p.b := rfl

/-- Affine evaluation. -/
def eval (p : Pair V) (P : V) : ℝ := ⟪p.site, P⟫ + p.b

instance : CoeFun (Pair V) (fun _ => V → ℝ) := ⟨eval⟩

lemma apply_def : p P = ⟪p.site, P⟫ + p.b := rfl

@[simp] lemma mk_apply (x : V) (b : ℝ) (P : V) :
    Pair.mk x b P = ⟪x, P⟫ + b := rfl

@[simp] lemma apply_zero : p 0 = p.b := by simp [apply_def]

@[simp] lemma zero_apply : (0 : Pair V) P = 0 := by simp [apply_def]

@[simp] lemma add_apply : (p + q) P = p P + q P := by
  simp only [apply_def, add_site, add_b, inner_add_left]
  ring

@[simp] lemma neg_apply : (-p) P = -p P := by
  simp only [apply_def, neg_site, neg_b, inner_neg_left]
  ring

@[simp] lemma sub_apply : (p - q) P = p P - q P := by simp [sub_eq_add_neg]

@[simp] lemma smul_apply : (r • p) P = r * p P := by
  simp [apply_def, real_inner_smul_left, mul_add]

/-- Linear eval at a fixed momentum. -/
def evalLinear (P : V) : Pair V →ₗ[ℝ] ℝ where
  toFun p := p P
  map_add' _ _ := add_apply ..
  map_smul' _ _ := smul_apply ..

/-- Linear map returning site. -/
def siteLinear : Pair V →ₗ[ℝ] V where
  toFun := site
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear map returning intercept. -/
def bLinear : Pair V →ₗ[ℝ] ℝ where
  toFun := b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma evalLinear_apply : evalLinear P p = p P := rfl

@[simp] lemma siteLinear_apply : siteLinear p = p.site := rfl

@[simp] lemma bLinear_apply : bLinear p = p.b := rfl

variable {ι : Type*}

@[simp] lemma sum_apply (s : Finset ι) (p : ι → Pair V) (P : V) :
    (∑ i ∈ s, p i) P = ∑ i ∈ s, p i P := map_sum (evalLinear P) p s

@[simp] lemma sum_site (s : Finset ι) (p : ι → Pair V) :
    (∑ i ∈ s, p i).site = ∑ i ∈ s, (p i).site := map_sum siteLinear p s

@[simp] lemma sum_b (s : Finset ι) (p : ι → Pair V) :
    (∑ i ∈ s, p i).b = ∑ i ∈ s, (p i).b := map_sum bLinear p s

lemma lipschitz : LipschitzWith ‖p.site‖₊ p := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [apply_def, add_sub_add_right_eq_sub, ← inner_sub_right,
    dist_eq_norm]
  exact abs_real_inner_le_norm ..

end Pair

end OAI.NumberTheory.HeckeWeil.Prism
