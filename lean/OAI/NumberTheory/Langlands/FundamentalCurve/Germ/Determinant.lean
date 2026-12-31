module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.VolumeDefs
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Real determinant germ

The determinant used in the P2 volume formula. A normalized-trace
real model of the block algebra is used; this permits the real
determinant interpretation directly (including quaternionic blocks).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Germ

open Matrix MatrixVolume
open scoped ContDiff

/-- Squarefree mixed derivative at zero. On an analytic germ this is
the `[u₁⋯uₖ]` coefficient. -/
def squarefree : (k : ℕ) → ((Fin k → ℝ) → ℝ) → ℝ
| 0, f => f 0
| k + 1, f => deriv (fun t => squarefree k (fun u => f (Fin.cons t u))) 0

lemma cons_zeros (k : ℕ) :
    (Fin.cons 0 0 : Fin (k + 1) → ℝ) = 0 := by
  funext i; cases i using Fin.cases <;> simp

theorem analytic_cons {k : ℕ} :
    ContDiff ℝ ω (fun p : ℝ × (Fin k → ℝ) =>
      (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ)) := by
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases
  · simp only [Fin.cons_zero]; fun_prop
  · simp only [Fin.cons_succ]; fun_prop

/-- Regularity of an iterated partial at the origin with parameters.
Special case below gives differentiability for each `deriv` in
`squarefree`. -/
theorem analytic_squarefree {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : ℕ} {f : X → (Fin k → ℝ) → ℝ} {x : X}
    (hf : ContDiffAt ℝ ω (Function.uncurry f) (x, 0)) :
    ContDiffAt ℝ ω (fun x => squarefree k (f x)) x := by
  induction k generalizing X with
  | zero => exact hf.comp (f := fun x => (x, 0)) x (by fun_prop)
  | succ k ih =>
    let g : X × ℝ → (Fin k → ℝ) → ℝ := fun p u => f p.1 (Fin.cons p.2 u)
    let T : ((X × ℝ) × (Fin k → ℝ)) → X × (Fin (k + 1) → ℝ) :=
      fun p => (p.1.1, Fin.cons p.1.2 p.2)
    have hg : ContDiffAt ℝ ω (Function.uncurry g) ((x, 0), 0) := by
      refine ContDiffAt.comp (f := T) (g := Function.uncurry f) _ ?_ ?_
      · simpa [T, cons_zeros]
      · apply ContDiffAt.prodMk (by fun_prop)
        exact (analytic_cons.comp (f := (fun p : ((X × ℝ) × (Fin k → ℝ)) =>
          (p.1.2, p.2))) (by fun_prop)).contDiffAt
    let h (x : X) (t : ℝ) := squarefree k (g (x, t))
    have i : ContDiffAt ℝ ω (Function.uncurry h) (x, 0) := ih hg
    exact (i.fderiv contDiffAt_const le_top).clm_apply contDiffAt_const

theorem analytic_peel {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    (hf : ContDiffAt ℝ ω f 0) :
    ContDiffAt ℝ ω (fun t => squarefree k (fun u => f (Fin.cons t u))) 0 := by
  apply analytic_squarefree
  exact ContDiffAt.comp _ (by simpa [cons_zeros]) analytic_cons.contDiffAt

theorem squarefree_mul {k : ℕ} (c : ℝ) (f : (Fin k → ℝ) → ℝ) :
    squarefree k (fun u => c * f u) = c * squarefree k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [squarefree, ih, deriv_const_mul_field]

variable {n : ℕ} {J : Type} [Fintype J]

/-- A real matrix realization preserving normalized trace.
Properties needed only on the real block algebra `A`.
-/
structure Model (A : StarSubalgebra ℝ (Mat n)) (φ : Mat n → Matrix J J ℝ) : Prop where
  nonempty : Nonempty J
  add {x y} : x ∈ A → y ∈ A → φ (x + y) = φ x + φ y
  smul (c : ℝ) {x} : x ∈ A → φ (c • x) = c • φ x
  mul {x y} : x ∈ A → y ∈ A → φ (x * y) = φ x * φ y
  trace {x} : x ∈ A → (φ x).trace / Fintype.card J = theta x

open Classical in
/-- Normalized power of the absolute determinant (on expanded rows). -/
def delta {I : Type} [Fintype I] (r : ℝ) (T : Matrix I I ℝ) : ℝ :=
  |T.det| ^ r

variable {I : Type} [Fintype I]

open Classical in
/-- The determinant germ itself. We expand D then use ordinary
identity and row scaling, yielding 1 + diag(uᵢ)D in model coordinates.
-/
def raw (r : ℝ) (D : Matrix I I (Matrix J J ℝ)) (u : I → ℝ) : ℝ :=
  delta r (1 + Matrix.comp _ _ _ _ _ (of fun i j => u i • D i j))

def form (a : ℝ) (φ : Mat n → Matrix J J ℝ) (D : Sq n I) :=
  raw (a / Fintype.card J) (D.map φ)

/-- Mixed partial in any staggered ordering. -/
def top {k : ℕ} (e : I ≃ Fin k) (f : (I → ℝ) → ℝ) : ℝ :=
  squarefree k (fun u => f (u ∘ e))

/-- The forget-complex-structure example. -/
def realify (x : Mat n) :=
  fromBlocks (x.map Complex.re) (-(x.map Complex.im))
    (x.map Complex.im) (x.map Complex.re)

theorem realify_model (hn : 0 < n) (A : StarSubalgebra ℝ (Mat n)) :
    Model A realify where
  nonempty := ⟨.inl ⟨0, hn⟩⟩
  add {x y} _ _ := by
    rw [realify, realify, realify, fromBlocks_add]
    congr 1
    ext
    simp [add_comm]
  smul c {x} _ := by
    rw [realify, realify, fromBlocks_smul]
    congr 1 <;> ext <;> simp
  mul {x y} _ _ := by
    rw [realify, realify, realify, fromBlocks_multiply]
    congr 1 <;> ext <;> simp [Matrix.mul_apply, Complex.re_sum, Complex.im_sum,
      Finset.sum_add_distrib, Finset.sum_sub_distrib] <;> abel
  trace {x} _ := by
    simp [Matrix.trace, theta, realify, Complex.re_sum, ← two_mul]
    field_simp

end OAI.NumberTheory.Langlands.FundamentalCurve.Germ
