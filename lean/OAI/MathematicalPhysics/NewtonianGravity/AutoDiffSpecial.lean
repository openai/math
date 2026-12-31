module

public import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
public import OAI.MathematicalPhysics.NewtonianGravity.Directional
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus

public section

namespace OAI.MathematicalPhysics.NewtonianGravity

open scoped ContDiff

attribute [ad_prop 2 1] Dx

variable {E : Type*} [NormedAddCommGroup E] {x v : E} {n : ℕ∞ω}

section
variable [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {a : F}

theorem Dx.toFD (h : Dx x v f a) : AutoDiff.FD ℝ f x v a :=
  ⟨h.diff, h.eq⟩

theorem AutoDiff.FD.toDx (h : AutoDiff.FD ℝ f x v a) : Dx x v f a :=
  Dx.mk h.diff h.eqn

@[ad_rule fallback]
theorem AutoDiff.toDx {b : F} (h : AutoDiff.FD ℝ f x v a) (e : a = b) :
    Dx x v f b :=
  h.toDx.congr e

end

namespace AutoDiff

/-! ### Real differentiation -/

section
variable [NormedSpace ℝ E] {f : E → ℝ} {a : ℝ}

attribute [ad_rule] ContDiffAt.sqrt ContDiffAt.exp ContDiffAt.log ContDiffAt.sin ContDiffAt.cos
-- Lower priority than the natural-powers rule.
attribute [ad_rule 900] ContDiffAt.rpow_const_of_ne

@[ad_rule]
theorem FD.exp (hf : FD ℝ f x v a) :
    FD ℝ (fun y => Real.exp (f y)) x v (Real.exp (f x) * a) :=
  hf.toDx.exp.toFD

@[ad_rule]
theorem FD.log (hf : FD ℝ f x v a) (h : f x ≠ 0) :
    FD ℝ (fun y => Real.log (f y)) x v (a / f x) :=
  (hf.toDx.log h).toFD

@[ad_rule]
theorem FD.sin (hf : FD ℝ f x v a) :
    FD ℝ (fun y => Real.sin (f y)) x v (Real.cos (f x) * a) :=
  hf.toDx.sin.toFD

@[ad_rule]
theorem FD.cos (hf : FD ℝ f x v a) :
    FD ℝ (fun y => Real.cos (f y)) x v (-Real.sin (f x) * a) :=
  hf.toDx.cos.toFD

@[ad_rule]
theorem FD.sqrt (hf : FD ℝ f x v a) (h : f x ≠ 0) :
    FD ℝ (fun y => Real.sqrt (f y)) x v (a / (2 * Real.sqrt (f x))) :=
  (hf.toDx.sqrt h).toFD

@[ad_rule 900]
theorem FD.rpow_const (hf : FD ℝ f x v a) (r : ℝ) (h : f x ≠ 0) :
    FD ℝ (fun y => f y ^ r) x v (r * f x ^ (r - 1) * a) :=
  (hf.toDx.rpow_const (.inl h)).toFD

@[ad_rule]
theorem cdOfReal (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y => (f y : ℂ)) x :=
  cdCLM Complex.ofRealCLM hf

@[ad_rule]
theorem FD.ofReal (hf : FD ℝ f x v a) :
    FD ℝ (fun y => (f y : ℂ)) x v (a : ℂ) :=
  hf.toDx.ofReal.toFD

end

section
variable [NormedSpace ℝ E] {f : E → ℂ} {a : ℂ}
open scoped ComplexConjugate

@[ad_rule]
theorem cdRe (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y => (f y).re) x :=
  cdCLM Complex.reCLM hf

@[ad_rule]
theorem cdIm (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y => (f y).im) x :=
  cdCLM Complex.imCLM hf

@[ad_rule]
theorem cdConj (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y => conj (f y)) x :=
  cdCLE Complex.conjCLE hf

@[ad_rule]
theorem FD.re (hf : FD ℝ f x v a) : FD ℝ (fun y => (f y).re) x v a.re :=
  hf.toDx.re.toFD

@[ad_rule]
theorem FD.im (hf : FD ℝ f x v a) : FD ℝ (fun y => (f y).im) x v a.im :=
  hf.toDx.im.toFD

@[ad_rule]
theorem FD.conj (hf : FD ℝ f x v a) : FD ℝ (fun y => conj (f y)) x v (conj a) :=
  hf.toDx.conj.toFD

end

section
variable [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {f g : E → F} {a b : F}
open scoped RealInnerProductSpace

@[ad_rule]
theorem cdInner (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => ⟪f y, g y⟫) x :=
  hf.inner ℝ hg

@[ad_rule]
theorem FD.inner (hf : FD ℝ f x v a) (hg : FD ℝ g x v b) :
    FD ℝ (fun y => ⟪f y, g y⟫) x v (⟪a, g x⟫ + ⟪f x, b⟫) :=
  (hf.toDx.inner hg.toDx).toFD

@[ad_rule 1100]
theorem cdNormSq (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y => ‖f y‖ ^ 2) x :=
  hf.norm_sq ℝ

@[ad_rule 1100]
theorem FD.norm_sq (hf : FD ℝ f x v a) :
    FD ℝ (fun y => ‖f y‖ ^ 2) x v (2 * ⟪f x, a⟫) :=
  hf.toDx.norm_sq.toFD

@[ad_rule]
theorem cdNorm (hf : ContDiffAt ℝ n f x) (h : f x ≠ 0) :
    ContDiffAt ℝ n (fun y => ‖f y‖) x :=
  hf.norm ℝ h

@[ad_rule]
theorem FD.norm (hf : FD ℝ f x v a) (h : f x ≠ 0) :
    FD ℝ (fun y => ‖f y‖) x v (⟪f x, a⟫ / ‖f x‖) :=
  (hf.toDx.norm h).toFD

end

/-! ### Complex functions -/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]

section
variable [NormedAlgebra 𝕜 ℂ] {f : E → ℂ} {a : ℂ}

private theorem post (hf : FD 𝕜 f x v a) {g : ℂ → ℂ} {b : ℂ}
    (h : HasDerivAt g b (f x)) :
    FD 𝕜 (fun y => g (f y)) x v (b * a) := by
  rw [mul_comm]
  exact FD.compHas (h.hasFDerivAt.restrictScalars 𝕜) hf rfl

attribute [ad_rule] ContDiffAt.cexp

@[ad_rule]
theorem FD.cexp (hf : FD 𝕜 f x v a) :
    FD 𝕜 (fun y => Complex.exp (f y)) x v (Complex.exp (f x) * a) :=
  post hf (Complex.hasDerivAt_exp _)

@[ad_rule]
theorem cdClog (hf : ContDiffAt 𝕜 n f x) (h : f x ∈ Complex.slitPlane) :
    ContDiffAt 𝕜 n (fun y => Complex.log (f y)) x :=
  ((analyticAt_clog h).contDiffAt.restrict_scalars 𝕜).comp x hf

@[ad_rule]
theorem FD.clog (hf : FD 𝕜 f x v a) (h : f x ∈ Complex.slitPlane) :
    FD 𝕜 (fun y => Complex.log (f y)) x v (a / f x) := by
  rw [div_eq_mul_inv, mul_comm]
  exact post hf (Complex.hasDerivAt_log h)

@[ad_rule]
theorem cdCsin (hf : ContDiffAt 𝕜 n f x) :
    ContDiffAt 𝕜 n (fun y => Complex.sin (f y)) x :=
  (Complex.contDiff_sin.contDiffAt.restrict_scalars 𝕜).comp x hf

@[ad_rule]
theorem FD.csin (hf : FD 𝕜 f x v a) :
    FD 𝕜 (fun y => Complex.sin (f y)) x v (Complex.cos (f x) * a) :=
  post hf (Complex.hasDerivAt_sin _)

@[ad_rule]
theorem cdCcos (hf : ContDiffAt 𝕜 n f x) :
    ContDiffAt 𝕜 n (fun y => Complex.cos (f y)) x :=
  (Complex.contDiff_cos.contDiffAt.restrict_scalars 𝕜).comp x hf

@[ad_rule]
theorem FD.ccos (hf : FD 𝕜 f x v a) :
    FD 𝕜 (fun y => Complex.cos (f y)) x v (-Complex.sin (f x) * a) :=
  post hf (Complex.hasDerivAt_cos _)

end

/-! ### Vectors -/

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {m : ℕ} {f : E → F} {g : E → Fin m → F}
variable {a : F} {b : Fin m → F}

@[ad_rule]
theorem cdVecCons (hf : ContDiffAt 𝕜 n f x) (hg : ContDiffAt 𝕜 n g x) :
    ContDiffAt 𝕜 n (fun y => Matrix.vecCons (f y) (g y)) x := by
  refine contDiffAt_pi.2 (Fin.cases hf ?_)
  exact fun i => cdApp hg i

@[ad_rule]
theorem FD.vecCons (hf : FD 𝕜 f x v a) (hg : FD 𝕜 g x v b) :
    FD 𝕜 (fun y => Matrix.vecCons (f y) (g y)) x v (Matrix.vecCons a b) := by
  refine FD.pi (Fin.cases hf ?_)
  exact fun i => hg.app i

-- End the list with ![] rather than a zero vector in the common case.
@[ad_rule 1100]
theorem FD.vecOne (hf : FD 𝕜 f x v a) :
    FD 𝕜 (fun y => ![f y]) x v ![a] := by
  refine FD.pi (Fin.cases hf ?_)
  exact fun i => i.elim0

end

section
open WithLp
variable {ι : Type*} [Fintype ι] {F : ι → Type*}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
  {p : ENNReal} [Fact (1 ≤ p)]
  {f : E → PiLp p F} {a : PiLp p F}
  {g : E → ∀ i, F i} {b : ∀ i, F i}

@[ad_rule]
theorem cdOfLp (hf : ContDiffAt 𝕜 n f x) :
    ContDiffAt 𝕜 n (fun y => ofLp (f y)) x :=
  cdCLE (PiLp.continuousLinearEquiv p 𝕜 F) hf

@[ad_rule]
theorem FD.ofLp (hf : FD 𝕜 f x v a) :
    FD 𝕜 (fun y => ofLp (f y)) x v (ofLp a) :=
  hf.const_cle (PiLp.continuousLinearEquiv p 𝕜 F)

@[ad_rule]
theorem cdToLp (hg : ContDiffAt 𝕜 n g x) :
    ContDiffAt 𝕜 n (fun y => toLp p (g y)) x :=
  cdCLE (PiLp.continuousLinearEquiv p 𝕜 F).symm hg

@[ad_rule]
theorem FD.toLp (hg : FD 𝕜 g x v b) :
    FD 𝕜 (fun y => toLp p (g y)) x v (toLp p b) :=
  hg.const_cle (PiLp.continuousLinearEquiv p 𝕜 F).symm

end

end AutoDiff

end OAI.MathematicalPhysics.NewtonianGravity
