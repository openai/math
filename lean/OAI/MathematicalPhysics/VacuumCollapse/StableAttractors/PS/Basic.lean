module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Stencil algebra conventions

Bilinearity of `Plan.prod` and some helpers for later calculations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped Matrix.Norms.Elementwise

namespace Join

section
variable (A B C : Type)
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℂ C] [Join A B C]

/-- Topological algebra compatibility of a join operation. -/
class OK : Prop where
  spec : ∃ L : A →L[ℂ] B →L[ℂ] C, ∀ a b, m a b = L a b

variable {A B C}

/-- Continuous bilinear witness (classical choice; data unique). -/
def map [h : OK A B C] : A →L[ℂ] B →L[ℂ] C := h.spec.choose

theorem map_apply [h : OK A B C] (a : A) (b : B) : map a b = m a b :=
  (h.spec.choose_spec a b).symm

theorem ok_of_finite [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    (hl : ∀ a a' : A, ∀ b : B, m (a + a') b = m a b + m a' b)
    (hl' : ∀ t : ℂ, ∀ a : A, ∀ b : B, m (t • a) b = t • m a b)
    (hr : ∀ a : A, ∀ b b' : B, m a (b + b') = m a b + m a b')
    (hr' : ∀ t : ℂ, ∀ a : A, ∀ b : B, m a (t • b) = t • m a b) : OK A B C :=
  ⟨(LinearMap.mk₂ ℂ m hl hl' hr hr').toContinuousBilinearMap, fun _ _ => rfl⟩

variable [OK A B C]

/-- `map` as a real bilinear map. -/
def mapReal : A →L[ℝ] B →L[ℝ] C := map.bilinearRestrictScalars ℝ

theorem mapReal_apply (a : A) (b : B) : mapReal a b = m a b := map_apply a b

theorem m_zero_left (b : B) : m (0 : A) b = 0 := by simp [← map_apply]

theorem m_zero_right (a : A) : m a (0 : B) = 0 := by simp [← map_apply]

theorem m_add_left (a a' : A) (b : B) : m (a + a') b = m a b + m a' b := by simp [← map_apply]

theorem m_add_right (a : A) (b b' : B) : m a (b + b') = m a b + m a b' := by simp [← map_apply]

theorem m_sub_left (a a' : A) (b : B) : m (a - a') b = m a b - m a' b := by simp [← map_apply]

theorem m_sub_right (a : A) (b b' : B) : m a (b - b') = m a b - m a b' := by simp [← map_apply]

theorem m_smul_left (t : ℂ) (a : A) (b : B) : m (t • a) b = t • m a b := by simp [← map_apply]

theorem m_smul_right (t : ℂ) (a : A) (b : B) : m a (t • b) = t • m a b := by simp [← map_apply]

end

theorem m_scalar {A : Type} [SMul ℂ A] (t : ℂ) (a : A) : m t a = t • a := rfl

instance {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] : OK ℂ A A :=
  ⟨ContinuousLinearMap.lsmul ℂ ℂ, fun _ _ => rfl⟩

variable {i j k : Type}

theorem m_mat_scalar (a : Matrix i j ℂ) (t : ℂ) : m a t = t • a := rfl

theorem m_mat [Fintype j] (a : Matrix i j ℂ) (b : Matrix j k ℂ) : m a b = a * b := rfl

theorem m_vec [Fintype j] (a : Matrix i j ℂ) (b : j → ℂ) : m a b = a.mulVec b := rfl

variable [Fintype i] [Fintype j] [Fintype k]

instance : OK (Matrix i j ℂ) ℂ (Matrix i j ℂ) :=
  ⟨(ContinuousLinearMap.lsmul ℂ ℂ).flip, fun _ _ => rfl⟩

instance : OK (Matrix i j ℂ) (Matrix j k ℂ) (Matrix i k ℂ) := by
  apply ok_of_finite <;> simp [m_mat, Matrix.add_mul, Matrix.mul_add]

instance : OK (Matrix i j ℂ) (j → ℂ) (i → ℂ) := by
  apply ok_of_finite <;>
    simp [m_vec, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.smul_mulVec, Matrix.mulVec_smul]

end Join

instance {i : Type} : Join (i → ℂ) ℂ (i → ℂ) := ⟨fun a t => t • a⟩

instance {i : Type} [Fintype i] : Join.OK (i → ℂ) ℂ (i → ℂ) :=
  ⟨(ContinuousLinearMap.lsmul ℂ ℂ).flip, fun _ _ => rfl⟩

/-- Space of the unscaled stencil nodes `(s,t)`. -/
abbrev Pair := X 3 × X 3

/-- Quadrature expectation. -/
def expect (K : Scale) [Cur] {A : Type} [AddCommMonoid A] [SMul ℂ A]
    (f : Pair → A) : A :=
  ∑ i, (cloud K).wt i • f ((cloud K).s i, (cloud K).t i)

namespace Plan

variable (P : Plan) {n : ℕ} [Dim n]

/-- Sample point for the left input. -/
def left [Cur] (h : ℝ) (z : Z n) (t : X 3) : Z n :=
  (z.1, z.2 + (P.K.val ^ P.d * h) • t)

/-- Sample point for the right input. -/
def right [Cur] (z : Z n) (s : X 3) : Z n :=
  (z.1 + Dim.lift (P.K.val ^ (-P.d) • s), z.2)

theorem prod_eq [Cur] {A B C : Type} [Join A B C] [AddCommMonoid C] [SMul ℂ C]
    (h : ℝ) (a : Z n → A) (b : Z n → B) (z : Z n) :
    P.prod h a b z = expect P.K (fun w => Join.m (a (P.left h z w.2)) (b (P.right z w.1))) := rfl

section
variable {A B C : Type}
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℂ C]
  [Join A B C] [Join.OK A B C]
variable [Cur] (h : ℝ) (a a' : Z n → A) (b b' : Z n → B) (z : Z n)

theorem prod_zero_left :
    P.prod h (fun _ => (0 : A)) b z = 0 := by
  simp only [prod, Join.m_zero_left, smul_zero, Finset.sum_const_zero]

theorem prod_add_left :
    P.prod h (fun u => a u + a' u) b z = P.prod h a b z + P.prod h a' b z := by
  simp only [prod, Join.m_add_left, smul_add, Finset.sum_add_distrib]

theorem prod_sub_left :
    P.prod h (fun u => a u - a' u) b z = P.prod h a b z - P.prod h a' b z := by
  simp only [prod, Join.m_sub_left, smul_sub, Finset.sum_sub_distrib]

theorem prod_smul_left (t : ℂ) :
    P.prod h (fun u => t • a u) b z = t • P.prod h a b z := by
  simp only [prod, Join.m_smul_left, Finset.smul_sum, smul_comm t]

theorem prod_sum_left {ι : Type} (s : Finset ι) (f : ι → Z n → A) :
    P.prod h (fun u => ∑ i ∈ s, f i u) b z = ∑ i ∈ s, P.prod h (f i) b z := by
  classical
  induction s using Finset.induction_on <;> simp [*, prod_zero_left, prod_add_left]

theorem prod_zero_right :
    P.prod h a (fun _ => (0 : B)) z = 0 := by
  simp only [prod, Join.m_zero_right, smul_zero, Finset.sum_const_zero]

theorem prod_add_right :
    P.prod h a (fun u => b u + b' u) z = P.prod h a b z + P.prod h a b' z := by
  simp only [prod, Join.m_add_right, smul_add, Finset.sum_add_distrib]

theorem prod_sub_right :
    P.prod h a (fun u => b u - b' u) z = P.prod h a b z - P.prod h a b' z := by
  simp only [prod, Join.m_sub_right, smul_sub, Finset.sum_sub_distrib]

theorem prod_smul_right (t : ℂ) :
    P.prod h a (fun u => t • b u) z = t • P.prod h a b z := by
  simp only [prod, Join.m_smul_right, Finset.smul_sum, smul_comm t]

theorem prod_sum_right {ι : Type} (s : Finset ι) (f : ι → Z n → B) :
    P.prod h a (fun u => ∑ i ∈ s, f i u) z = ∑ i ∈ s, P.prod h a (f i) z := by
  classical
  induction s using Finset.induction_on <;> simp [*, prod_zero_right, prod_add_right]

end

end Plan

section
variable {n : ℕ} [Dim n]
  {A B C : Type} [Join A B C]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [AddCommMonoid C] [Module ℂ C]

theorem approx_zero (h : ℝ) (a : Z n → A) (b : Z n → B) (z : Z n) :
    approx h 0 a b z = 0 := by simp [approx]

theorem approx_succ (h : ℝ) (N : ℕ) (a : Z n → A) (b : Z n → B) (z : Z n) :
    approx h (N + 1) a b z = approx h N a b z +
      ((-Complex.I * (h : ℂ)) ^ N / (N.factorial : ℂ)) • contract N a b z := by
  rw [approx, Finset.sum_range_succ]; rfl

theorem approx_one (h : ℝ) (a : Z n → A) (b : Z n → B) (z : Z n) :
    approx h 1 a b z = Join.m (a z) (b z) := by simp [approx, contract]

theorem approx_two (h : ℝ) (a : Z n → A) (b : Z n → B) (z : Z n) :
    approx h 2 a b z = Join.m (a z) (b z) +
      (-Complex.I * (h : ℂ)) • ∑ i : Fin 3,
        Join.m (pd (.inr i) a z) (pd (.inl (sp i)) b z) := by
  rw [approx_succ, approx_one]; simp [contract]

end

namespace Dim
variable {n : ℕ} [Dim n]

def liftL : X 3 →L[ℝ] X n :=
  LinearMap.toContinuousLinearMap
    { toFun := lift
      map_add' := by intros; simp [spec, add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [spec, mul_smul, Finset.smul_sum] }

theorem liftL_apply (r : X 3) : liftL (n := n) r = lift r := rfl

theorem lift_zero : (lift 0 : X n) = 0 := map_zero liftL

theorem lift_add (x y : X 3) : (lift (x + y) : X n) = lift x + lift y :=
  map_add liftL ..

theorem lift_sub (x y : X 3) : (lift (x - y) : X n) = lift x - lift y :=
  map_sub liftL ..

theorem lift_neg (x : X 3) : (lift (-x) : X n) = -lift x := map_neg liftL ..

theorem lift_smul (t : ℝ) (x : X 3) : (lift (t • x) : X n) = t • lift x :=
  map_smul liftL ..

theorem lift_axis (i : Fin 3) : lift (axis (X 3) i) = axis (X n) (sp i) := by
  rw [spec]
  change ∑ j, (Pi.single i (1 : ℝ) : X 3) j • _ = _
  simp [Pi.single_apply]

theorem lift_sp (x : X 3) (i : Fin 3) : (lift x : X n) (sp i) = x i := by
  rw [spec, Finset.sum_apply]
  change ∑ j, (_ • (Pi.single _ 1 : X n)) _ = _
  simp [Pi.single_apply, inj.eq_iff]

end Dim

/-- Phase-plane exponential (independent of frequency argument). -/
def plane {n : ℕ} [Dim n] (w : X 3) (z : Z n) : ℂ :=
  Complex.exp (Complex.I * (↑(∑ i : Fin 3, z.1 (sp i) * w i) : ℂ))

/-- Spatial coordinate symbol. -/
def pos {n : ℕ} [Dim n] (i : Fin 3) (z : Z n) : ℂ := z.1 (sp i)

/-- Frequency coordinate symbol. -/
def freq {n : ℕ} (i : Fin 3) (z : Z n) : ℂ := z.2 i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS
