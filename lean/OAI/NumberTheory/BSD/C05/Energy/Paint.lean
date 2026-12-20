module

public import OAI.NumberTheory.BSD.C04.Herm.Defs
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.Paints

open scoped Matrix

/-- Finite coordinate spaces ("colors" or "blocks") with parameters in (0,1]. -/
structure Paint where
  I : Type
  [fi : Fintype I]
  [ne : Nonempty I]
  axis : I → Type
  [fa : ∀ i, Fintype (axis i)]
  k : I → ℝ
  k_pos (i) : 0 < k i
  k_le (i) : k i ≤ 1

attribute [instance] Paint.fi Paint.ne Paint.fa

namespace Paint

/-- One color. -/
abbrev mono (ι : Type) [Fintype ι] (k : Set.Ioc (0:ℝ) 1) : Paint where
  I := Unit
  axis _ := ι
  k _ := k
  k_pos _ := k.property.1
  k_le _ := k.property.2

/-- Two colors. The first corresponds to `false`. -/
abbrev duo (ι ι' : Type) [Fintype ι] [Fintype ι'] (k l : Set.Ioc (0:ℝ) 1) : Paint where
  I := Bool
  axis i := Bool.rec (motive := fun _ => Type) ι ι' i
  fa i := by cases i <;> exact inferInstanceAs (Fintype _)
  k i := Bool.rec (motive := fun _ => ℝ) k l i
  k_pos i := by cases i; exact k.property.1; exact l.property.1
  k_le i := by cases i; exact k.property.2; exact l.property.2

variable (P : Paint)

/-- A symmetric matrix on each block, ordered by positive semidefiniteness.
Viewed as tests or forms; `X ⬝ₘ m` is the pairing. -/
abbrev Swatch := ∀ i, Herm (P.axis i) ℝ

/-- Positive definiteness. -/
def PD (X : P.Swatch) : Prop := ∀ i, (X i).PD

open Classical in
/-- Injection of a matrix in a single block. -/
def ink (i : P.I) : Herm (P.axis i) ℝ →ₗ[ℝ] P.Swatch :=
  LinearMap.single ℝ (fun j => Herm (P.axis j) ℝ) i

/-- Probe: the matrix on a single block testing a single direction. -/
def probe (i : P.I) (x : P.axis i → ℝ) : P.Swatch :=
  P.ink i (Herm.outer x)

/-- Polarized probe (mixed term), in the same block. -/
def mix (i : P.I) (x y : P.axis i → ℝ) : P.Swatch :=
  (2:ℝ)⁻¹ • (P.probe i (x+y) - P.probe i x - P.probe i y)

/-- Trace pairing. Conventionally test swatch on left, form swatch on right. -/
def dot {P : Paint} (X Y : P.Swatch) : ℝ :=
  ∑ i, ((X i).mat * (Y i).mat).trace

end Paint

scoped infixl:72 " ⬝ₘ " => Paint.dot

namespace Paint

variable (P : Paint)

theorem PD.nonneg {P : Paint} {X : P.Swatch} (h : P.PD X) : 0 ≤ X :=
  fun i => (h i).nonneg

section Ink
variable {i : P.I} (X : Herm (P.axis i) ℝ)

@[simp]
theorem ink_self : P.ink i X i = X := by
  classical
  simp [ink]

@[simp]
theorem ink_of_ne {j} (h : j ≠ i) : P.ink i X j = 0 := by
  classical
  simp [ink, h]

theorem ink_nonneg {X : Herm (P.axis i) ℝ} (h : 0 ≤ X) : 0 ≤ P.ink i X := by
  intro j
  by_cases e : j = i
  · subst j; simpa
  · simp [e]

theorem sum_ink (Y : P.Swatch) : ∑ i, P.ink i (Y i) = Y := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j, ink_self]
  · exact fun i _ h => P.ink_of_ne _ h.symm
  · simp

end Ink

section Dot
variable {P} (X Y Z : P.Swatch) (c : ℝ)

theorem dot_comm : X ⬝ₘ Y = Y ⬝ₘ X :=
  Finset.sum_congr rfl fun _ _ => Matrix.trace_mul_comm _ _

@[simp]
theorem dot_add_left : (X+Y) ⬝ₘ Z = X ⬝ₘ Z + Y ⬝ₘ Z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

@[simp]
theorem dot_add_right : X ⬝ₘ (Y+Z) = X ⬝ₘ Y + X ⬝ₘ Z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

@[simp]
theorem dot_smul_left : (c • X) ⬝ₘ Y = c * (X ⬝ₘ Y) := by
  simp [dot, Finset.mul_sum]

@[simp]
theorem dot_smul_right : X ⬝ₘ (c • Y) = c * (X ⬝ₘ Y) := by
  simp [dot, Finset.mul_sum]

/-- Bilinearity of dot. -/
def dotB (P : Paint) : P.Swatch →ₗ[ℝ] P.Swatch →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ dot dot_add_left (fun _ _ _ => dot_smul_left ..)
    dot_add_right (fun _ _ _ => dot_smul_right ..)

@[simp]
theorem dotB_apply : P.dotB X Y = X ⬝ₘ Y := rfl

@[simp] theorem dot_zero_left : 0 ⬝ₘ X = 0 := map_zero (P.dotB.flip X)
@[simp] theorem dot_zero_right : X ⬝ₘ 0 = 0 := map_zero (P.dotB X)

@[simp] theorem dot_neg_left : (-X) ⬝ₘ Y = -(X ⬝ₘ Y) := map_neg (P.dotB.flip Y) X
@[simp] theorem dot_neg_right : X ⬝ₘ (-Y) = -(X ⬝ₘ Y) := map_neg (P.dotB X) Y

@[simp]
theorem dot_sub_left : (X-Y) ⬝ₘ Z = X ⬝ₘ Z - Y ⬝ₘ Z :=
  map_sub (P.dotB.flip Z) X Y

@[simp]
theorem dot_sub_right : X ⬝ₘ (Y-Z) = X ⬝ₘ Y - X ⬝ₘ Z :=
  map_sub (P.dotB X) Y Z

theorem dot_sum_left {ι : Type*} (s : Finset ι) (f : ι → P.Swatch) :
    (∑ i ∈ s, f i) ⬝ₘ X = ∑ i ∈ s, f i ⬝ₘ X :=
  map_sum (P.dotB.flip X) f s

theorem dot_sum_right {ι : Type*} (s : Finset ι) (f : ι → P.Swatch) :
    X ⬝ₘ (∑ i ∈ s, f i) = ∑ i ∈ s, X ⬝ₘ f i :=
  map_sum (P.dotB X) f s

theorem dot_one_left : 1 ⬝ₘ X = ∑ i, (X i).trace := by
  classical
  simp [dot, Herm.trace_eq]

theorem ink_dot (i : P.I) (m : Herm (P.axis i) ℝ) :
    P.ink i m ⬝ₘ X = (m.mat * (X i).mat).trace := by
  rw [dot, Finset.sum_eq_single i, ink_self]
  · intro j _ h
    simp [h]
  · simp

end Dot

section Probing
variable (i : P.I) (x y : P.axis i → ℝ)

@[simp]
theorem probe_self : P.probe i x i = Herm.outer x :=
  P.ink_self _

@[simp]
theorem probe_of_ne {j} (h : j ≠ i) : P.probe i x j = 0 :=
  P.ink_of_ne _ h

theorem probe_nonneg : 0 ≤ P.probe i x :=
  P.ink_nonneg (Herm.nonneg_iff.mpr (Matrix.posSemidef_vecMulVec_self_star x))

theorem probe_dot (m : P.Swatch) :
    P.probe i x ⬝ₘ m = (m i).quad x := by
  rw [probe, ink_dot, Matrix.trace_mul_comm, Herm.mat_outer, Matrix.mul_vecMulVec,
    Matrix.trace_vecMulVec, dotProduct_comm, Herm.quad_eq]

theorem mix_dot (m : P.Swatch) :
    P.mix i x y ⬝ₘ m = x ⬝ᵥ ((m i).mat *ᵥ y) := by
  simp only [mix, dot_smul_left, dot_sub_left, probe_dot, Herm.quad_eq, star_trivial,
    Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  rw [Matrix.dotProduct_mulVec y _ x, dotProduct_comm _ x, ← Matrix.vecMul_transpose _ y,
    (m i).transpose_mat]
  ring

end Probing

section Separation

variable {X Y : P.Swatch}

/-- Detect positivity by probes. -/
theorem nonneg_iff_probe : 0 ≤ X ↔ ∀ i x, 0 ≤ P.probe i x ⬝ₘ X := by
  change (∀ i, 0 ≤ X i) ↔ _
  simp only [probe_dot, Herm.nonneg_iff_quad]

theorem le_iff_probe : X ≤ Y ↔ ∀ i x, P.probe i x ⬝ₘ X ≤ P.probe i x ⬝ₘ Y := by
  rw [← sub_nonneg, nonneg_iff_probe]
  simp only [dot_sub_right, sub_nonneg]

theorem eq_of_probe (h : ∀ i x, P.probe i x ⬝ₘ X = P.probe i x ⬝ₘ Y) : X = Y :=
  le_antisymm (P.le_iff_probe.mpr fun _ _ => (h ..).le)
    (P.le_iff_probe.mpr fun _ _ => (h ..).ge)

theorem eq_of_dot_right (h : ∀ m, X ⬝ₘ m = Y ⬝ₘ m) : X = Y := by
  apply P.eq_of_probe
  intro i x
  rw [dot_comm _ X, dot_comm _ Y, h]

theorem eq_of_dot_left (h : ∀ m, m ⬝ₘ X = m ⬝ₘ Y) : X = Y :=
  P.eq_of_probe fun _ _ => h _

end Separation

section Polar

variable (i : P.I) (x y z : P.axis i → ℝ)

theorem mix_comm : P.mix i x y = P.mix i y x := by
  rw [mix, mix, add_comm x y, sub_right_comm]

theorem mix_add_left :
    P.mix i (x+y) z = P.mix i x z + P.mix i y z := by
  apply P.eq_of_dot_right
  intro m
  rw [mix_dot, dot_add_left, mix_dot, mix_dot, add_dotProduct]

theorem mix_add_right :
    P.mix i x (y+z) = P.mix i x y + P.mix i x z := by
  apply P.eq_of_dot_right
  intro m
  rw [mix_dot, dot_add_left, mix_dot, mix_dot, Matrix.mulVec_add, dotProduct_add]

theorem mix_smul_left (c : ℝ) :
    P.mix i (c • x) y = c • P.mix i x y := by
  apply P.eq_of_dot_right
  intro m
  rw [mix_dot, dot_smul_left, mix_dot, smul_dotProduct, smul_eq_mul]

theorem mix_smul_right (c : ℝ) :
    P.mix i x (c • y) = c • P.mix i x y := by
  apply P.eq_of_dot_right
  intro m
  rw [mix_dot, dot_smul_left, mix_dot, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Bilinearity of the polarized probe. -/
def mixB : (P.axis i → ℝ) →ₗ[ℝ] (P.axis i → ℝ) →ₗ[ℝ] P.Swatch :=
  LinearMap.mk₂ ℝ (P.mix i) (P.mix_add_left i) (fun _ _ _ => P.mix_smul_left ..)
    (P.mix_add_right i) (fun _ _ _ => P.mix_smul_right ..)

@[simp] theorem mixB_apply : P.mixB i x y = P.mix i x y := rfl

@[simp]
theorem mix_zero_left : P.mix i 0 y = 0 :=
  map_zero ((P.mixB i).flip y)

@[simp]
theorem mix_zero_right : P.mix i x 0 = 0 :=
  map_zero (P.mixB i x)

@[simp]
theorem mix_neg_left : P.mix i (-x) y = -P.mix i x y :=
  map_neg ((P.mixB i).flip y) x

@[simp]
theorem mix_neg_right : P.mix i x (-y) = -P.mix i x y :=
  map_neg (P.mixB i x) y

@[simp]
theorem mix_self : P.mix i x x = P.probe i x := by
  apply P.eq_of_dot_right
  intro m
  rw [mix_dot, probe_dot, Herm.quad_eq, star_trivial]

@[simp]
theorem probe_zero : P.probe i 0 = 0 := by
  rw [← mix_self, mix_zero_left]

@[simp]
theorem probe_neg : P.probe i (-x) = P.probe i x := by
  rw [← mix_self, mix_neg_left, mix_neg_right, neg_neg, mix_self]

theorem probe_smul (c : ℝ) :
    P.probe i (c • x) = c^2 • P.probe i x := by
  rw [← mix_self, mix_smul_left, mix_smul_right, mix_self, pow_two, mul_smul]

theorem probe_add :
    P.probe i (x+y) = P.probe i x + P.probe i y + (2:ℝ) • P.mix i x y := by
  rw [← mix_self, mix_add_left, mix_add_right, mix_add_right, mix_self, mix_self,
    P.mix_comm i y x, two_smul]
  ac_rfl

theorem probe_sub :
    P.probe i (x-y) = P.probe i x + P.probe i y - (2:ℝ) • P.mix i x y := by
  rw [sub_eq_add_neg x, probe_add, probe_neg, mix_neg_right, smul_neg, sub_eq_add_neg]

@[simp]
theorem mix_of_ne {j} (h : j ≠ i) : P.mix i x y j = 0 := by
  simp [mix, h]

end Polar

end Paint
end OAI.NumberTheory.BSD.Paints
