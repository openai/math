module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.RootTangents
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Components

/-!
# Flow disks

For horizontal graph sampling.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open AG Set MvPolynomial Metric

variable {ι κ : Type}

/-- Analytic parameterization on a disk, following a system
of polynomial vector fields. -/
structure Disk (ι κ : Type) where
  radius : ℝ
  g : (κ → ℂ) → ι → ℂ
  factor : MvPolynomial ι ℂ
  vector : κ → ι → MvPolynomial ι ℂ

open scoped Classical in
/-- Unit coordinate vector. -/
def unitAt (j : κ) : κ → ℂ := Pi.single j 1

/-- Polynomial vector field acts on polynomial. -/
def initialVector [Fintype ι] (v : ι → MvPolynomial ι ℂ) (p : MvPolynomial ι ℂ) :=
  ∑ i, pderiv i p * v i

namespace Disk

variable [Fintype ι] [Fintype κ] (o : Disk ι κ)

abbrev patch := ball (0 : κ → ℂ) o.radius

def push (j : κ) := initialVector (o.vector j)

structure Good (S : Set (ι → ℂ)) (x : ι → ℂ) : Prop where
  pos : 0 < o.radius
  center : o.g 0 = x
  into : MapsTo o.g o.patch S
  covers : S ⊆ zcl (o.g '' o.patch)
  analytic : AnalyticOnNhd ℂ o.g o.patch
  nonzero {t} : t ∈ o.patch → eval (o.g t) o.factor ≠ 0
  ode {t} : t ∈ o.patch → ∀ j i,
    eval (o.g t) o.factor * fderiv ℂ o.g t (unitAt j) i =
      eval (o.g t) (o.vector j i)

structure Bound (d : ℝ) : Prop where
  radius : Real.exp (-d) ≤ o.radius
  norm {t} : t ∈ o.patch → ‖o.g t‖ ≤ Real.exp d

omit [Fintype ι] in
theorem unit_norm (j : κ) : ‖unitAt j‖ = 1 := by
  classical
  simp [unitAt, Pi.norm_single]

omit [Fintype ι] in
theorem probe_mem {z : ℂ} (hz : ‖z‖ < o.radius) (j : κ) :
    z • unitAt j ∈ o.patch := by
  simpa [patch,norm_smul,unit_norm]

variable {o}

theorem Bound.mono {d e} (h : o.Bound d) (le : d ≤ e) : o.Bound e :=
  ⟨(Real.exp_le_exp.mpr (neg_le_neg le)).trans h.radius,
   fun ht => (h.norm ht).trans (Real.exp_le_exp.mpr le)⟩

end Disk

theorem initialVector_eval [Fintype ι] (v : ι → MvPolynomial ι ℂ)
    (p : MvPolynomial ι ℂ) (y : ι → ℂ) :
    eval y (initialVector v p) =
      fderiv ℂ (fun t => eval t p) y (fun i => eval y (v i)) := by
  simp_rw [initialVector,map_sum,map_mul,← aeval_eq_eval,df]

theorem analytic_eval [Fintype ι] (p : MvPolynomial ι ℂ) (y : ι → ℂ) :
    AnalyticAt ℂ (fun t => eval t p) y := by
  simp_rw [← aeval_eq_eval]
  exact analytic_poly ..

namespace Disk
variable [Fintype ι] [Fintype κ] {o : Disk ι κ} {S x}

theorem Good.mem (h : o.Good S x) : 0 ∈ o.patch :=
  mem_ball_self h.pos

theorem Good.push_eval (h : o.Good S x) (p : MvPolynomial ι ℂ) {t}
    (ht : t ∈ o.patch) (j : κ) :
    eval (o.g t) (o.push j p) =
      eval (o.g t) o.factor * fderiv ℂ (fun u => eval (o.g u) p) t (unitAt j) := by
  rw [fderiv_fun_comp t (analytic_eval ..).differentiableAt
    (h.analytic _ ht).differentiableAt,
    ContinuousLinearMap.comp_apply, ← smul_eq_mul, ← map_smul, push, initialVector_eval]
  congr 1
  exact (funext (h.ode ht j)).symm

end Disk

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
