module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereRotation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# More Spin algebra and local sections

Explicit computations with the multiplication law `mul_cons`.
In particular, to send `x` to `y` on the 2-sphere we can use
`between x y`, the unit quaternion along `x+y` (for `y ≠ -x`).
We deduce transitivity of the action, with smooth local sections
of the orbit map.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped Matrix Quaternion

variable (p q : X 4) (x y : X 3) (a b : ℝ) (i : Fin 3)

lemma one_eq : one = X.cons 1 0 := by
  funext i
  fin_cases i <;> rfl

lemma one_eq_axis : one = axis (X 4) 0 := by
  funext i
  fin_cases i <;> rfl

@[simp] lemma one_head : one 0 = 1 := rfl
@[simp] lemma one_tail : X.tail one = 0 := by rw [one_eq, X.tail_cons]

lemma gen_eq : gen i = (1/2 : ℝ) • X.cons 0 (axis (X 3) i) := by
  unfold gen
  congr 1
  funext j
  fin_cases i <;> fin_cases j <;> rfl

@[simp] lemma gen_head : gen i 0 = 0 := by
  rw [gen_eq, Pi.smul_apply, X.cons_zero, smul_zero]

lemma gen_tail : X.tail (gen i) = (1/2 : ℝ) • axis (X 3) i := by
  rw [gen_eq, X.tail_smul, X.tail_cons]

@[simp] lemma one_dot_gen : one ⬝ᵥ gen i = 0 := by rw [one_eq_axis, axis_dot, gen_head]

lemma toQuat_cons' : toQuat (X.cons a x) = ⟨a, x 0, x 1, x 2⟩ := rfl

lemma conj_cons : conj (X.cons a x) = X.cons a (-x) := by
  apply toQuat.injective
  rw [toQuat_conj, toQuat_cons', toQuat_cons']
  ext <;> simp

lemma mul_cons : mul (X.cons a x) (X.cons b y) =
    X.cons (a * b - x ⬝ᵥ y) (a • y + b • x + x ⨯₃ y) := by
  apply toQuat.injective
  rw [toQuat_mul, toQuat_cons', toQuat_cons', toQuat_cons', dotProduct,
    Fin.sum_univ_three, cross_apply]
  ext <;> simp <;> ring

@[simp] lemma conj_head : conj p 0 = p 0 := by
  conv_lhs => rw [← X.cons_tail p, conj_cons, X.cons_zero]

@[simp] lemma conj_tail : X.tail (conj p) = -X.tail p := by
  conv_lhs => rw [← X.cons_tail p, conj_cons, X.tail_cons]

lemma mul_head : mul p q 0 = p 0 * q 0 - X.tail p ⬝ᵥ X.tail q := by
  conv_lhs => rw [← X.cons_tail p, ← X.cons_tail q, mul_cons, X.cons_zero]

lemma mul_tail : X.tail (mul p q) =
    p 0 • X.tail q + q 0 • X.tail p + X.tail p ⨯₃ X.tail q := by
  conv_lhs => rw [← X.cons_tail p, ← X.cons_tail q, mul_cons, X.tail_cons]

@[simp] lemma conj_gen : conj (gen i) = -gen i := by
  apply X.ext_tail <;> simp

lemma gen_sq : mul (gen i) (gen i) = (-(1/4) : ℝ) • one := by
  apply X.ext_tail
  · rw [mul_head, gen_head, gen_tail, smul_dotProduct, dotProduct_smul, ← len_sq_dot,
      len_axis, Pi.smul_apply, one_head]
    norm_num
  · rw [mul_tail, gen_head, zero_smul, cross_self, X.tail_smul, one_tail, smul_zero, add_zero,
      add_zero]

lemma axis_cross :
    axis (X 3) i ⨯₃ x = rotVec (nextAxis i) (prevAxis i) x := by
  rw [cross_apply, rotVec]
  funext j
  have h (i) : axis (X 3) i = Pi.single i 1 := rfl
  rw [h, h, h]
  fin_cases i <;> fin_cases j <;>
    simp +decide [nextAxis, prevAxis]

lemma conj_mul_cons : mul (mul p (X.cons 0 x)) (conj p) = X.cons 0 (act p x) := by
  apply toQuat.injective
  rw [toQuat_mul, toQuat_mul, toQuat_conj, toQuat_cons, toQuat_cons, act,
    Global.Q.asQuat_rotation]

lemma conj_mul_cons_of_mem {p : X 4} (hp : p ∈ shell 4) :
    mul (mul p (X.cons a x)) (conj p) = X.cons a (act p x) := by
  have h (x : X 3) : X.cons a x = a • one + X.cons 0 x := by
    apply X.ext_tail <;> simp
  rw [h, mul_add', mul_smul', mul_one', add_mul', smul_mul', mul_conj_of_mem hp, conj_mul_cons,
    ← h]

lemma cross_act {p : X 4} (hp : p ∈ shell 4) :
    act p x ⨯₃ act p y = act p (x ⨯₃ y) := by
  have h :
      mul (X.cons 0 (act p x)) (X.cons 0 (act p y)) =
      mul (mul p (mul (X.cons 0 x) (X.cons 0 y))) (conj p) := by
    rw [← conj_mul_cons, ← conj_mul_cons]
    simp only [← mul_assoc']
    rw [mul_assoc' _ (conj p) p, conj_mul_of_mem hp, mul_one']
  rw [mul_cons, mul_cons, conj_mul_cons_of_mem _ _ hp] at h
  simpa only [X.tail_cons, zero_smul, zero_add] using congrArg X.tail h

/-! ## Local sections -/

/-- Half turn around the bisector. Carries x to y for unit non-antipodal x,y. -/
def between (x y : X 3) : X 4 := X.cons 0 (ang (x+y))

lemma between_mem {x y} (h : y ≠ -x) : between x y ∈ shell 4 := by
  rw [between, mem_shell_iff_dot, X.dot_cons, zero_mul, zero_add]
  exact dot_of_mem_shell (ang_mem (mt eq_neg_of_add_eq_zero_right h))

@[fun_prop] lemma smooth_between {x y} (h : y ≠ -x) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun z : X 3 × X 3 => between z.1 z.2) (x, y) := by
  unfold between
  fun_prop (disch := exact mt eq_neg_of_add_eq_zero_right h)

lemma act_between {x y} (hx : x ∈ shell 3) (hy : y ∈ shell 3) (h : y ≠ -x) :
    act (between x y) x = y := by
  have hm : mul (between x y) (X.cons 0 x) = mul (X.cons 0 y) (between x y) := by
    simp only [between, ang, mul_cons, zero_smul, zero_add, smul_dotProduct, dotProduct_smul,
      dotProduct_add, add_dotProduct, dot_of_mem_shell hx, dot_of_mem_shell hy, map_smul, map_add,
      LinearMap.smul_apply, LinearMap.add_apply, cross_self, add_zero]
    rw [add_comm 1]
  have hh := conj_mul_cons (between x y) x
  rw [hm, mul_assoc', mul_conj_of_mem (between_mem h), mul_one'] at hh
  simpa only [X.tail_cons] using congrArg X.tail hh.symm

lemma act_transitive {x y} (hx : x ∈ shell 3) (hy : y ∈ shell 3) :
    ∃ p ∈ shell 4, act p x = y := by
  have : (shell 3).Infinite := by
    have h := Set.infinite_range_of_injective
      (Function.LeftInverse.injective (stereo_unstereo (d := 2) true))
    apply h.mono
    rintro _ ⟨z, rfl⟩
    exact (unstereo_mem _ _).1
  classical
  obtain ⟨z, hz, h⟩ := this.exists_notMem_finset {-x, -y}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  have h' : y ≠ -z := fun e => h.2 (by rw [e, neg_neg])
  exact ⟨_, mul_mem (between_mem h') (between_mem h.1), by
    rw [act_mul, act_between hx hz h.1, act_between hz hy h']⟩

lemma exists_section {x y} (hx : x ∈ shell 3) (hy : y ∈ shell 3) :
    ∃ s : X 3 → X 4,
      (∀ z, z ≠ -y → ContDiffAt ℝ ⊤ s z ∧ s z ∈ shell 4) ∧
      (∀ z ∈ shell 3, z ≠ -y → act (s z) x = z) := by
  obtain ⟨p, hp, hpx⟩ := act_transitive hx hy
  refine ⟨fun z => mul (between y z) p, fun z h => ⟨?_, mul_mem (between_mem h) hp⟩,
    fun z hz h => ?_⟩
  · fun_prop (disch := assumption)
  · rw [act_mul, hpx, act_between hy hz h]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin
