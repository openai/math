module

public import OAI.NumberTheory.Langlands.Study
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Uniform algebras of analytic functions

Common interface for algebras of analytic functions (on sheets, on disks).
Membership means being in a uniform closed algebra of bounded functions on
a parameter set, closed under inverting units.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

structure Arena (K : Type*) [NontriviallyNormedField K] (Ω : Type*) where
  /-- Analytic predicate. -/
  Reg : (Ω → K) → Prop
  const (x : K) : Reg (fun _ => x)
  add {f g} : Reg f → Reg g → Reg (fun t => f t + g t)
  mul {f g} : Reg f → Reg g → Reg (fun t => f t * g t)
  inv {f c} : Reg f → 0 < c → (∀ t, c ≤ ‖f t‖) → Reg (fun t => (f t)⁻¹)
  approx {f} : (∀ ε : ℝ, 0 < ε → ∃ g, Reg g ∧ ∀ t, dist (f t) (g t) ≤ ε) → Reg f
  bdd {f} : Reg f → ∃ C, ∀ t, ‖f t‖ ≤ C

namespace Arena

variable {K : Type*} [NontriviallyNormedField K]
variable {Ω : Type*} (A : Arena K Ω)

def alg : Subalgebra K (Ω → K) where
  carrier := {f | A.Reg f}
  add_mem' := A.add
  mul_mem' := A.mul
  algebraMap_mem' := A.const
  zero_mem' := A.const 0
  one_mem' := A.const 1

lemma sub {f g} (hf : A.Reg f) (hg : A.Reg g) : A.Reg (fun t => f t - g t) :=
  A.alg.sub_mem hf hg

lemma pow {f} (hf : A.Reg f) (n : ℕ) : A.Reg (fun t => f t ^ n) :=
  A.alg.pow_mem hf n

lemma div {f g} {c : ℝ} (hf : A.Reg f) (hg : A.Reg g)
    (hc : 0 < c) (hb : ∀ t, c ≤ ‖g t‖) : A.Reg (fun t => f t / g t) := by
  simp only [div_eq_mul_inv]
  exact A.mul hf (A.inv hg hc hb)

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Ω → K} (hf : ∀ i ∈ s, A.Reg (f i)) :
    A.Reg (fun t => ∑ i ∈ s, f i t) := by
  simp only [← Finset.sum_apply]
  exact A.alg.sum_mem hf

lemma prod {ι : Type*} {s : Finset ι} {f : ι → Ω → K} (hf : ∀ i ∈ s, A.Reg (f i)) :
    A.Reg (fun t => ∏ i ∈ s, f i t) := by
  simp only [← Finset.prod_apply]
  exact A.alg.prod_mem hf

lemma poly_eval {f} (hf : A.Reg f) (p : Polynomial K) :
    A.Reg (fun t => p.eval (f t)) := by
  simp only [Polynomial.eval_eq_sum_range]
  exact A.sum (fun i _ => A.mul (A.const _) (A.pow hf i))

end Arena

variable {K : Type*} [NontriviallyNormedField K]

/-- Simple root start, ensuring a unique root in the closed ball of radius `r`. -/
structure HenselData (P : Polynomial K) (x : K) (d r : ℝ) : Prop where
  coeff (i) : ‖P.coeff i‖ ≤ 1
  norm_le : ‖x‖ ≤ 1
  nonneg : 0 ≤ r
  strict : r < d
  deriv : d ≤ ‖(Polynomial.derivative P).eval x‖
  error : ‖P.eval x‖ ≤ r * d

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
