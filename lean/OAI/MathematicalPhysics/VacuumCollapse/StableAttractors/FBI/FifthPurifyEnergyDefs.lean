module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FBI.FifthPurifyFBI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import Mathlib.Analysis.Matrix.Normed

/-!
# Setup of the FBI energy identity

See `Energy` (especially `Energy.balance`),
section “Energy balance”. Here d is the spacetime dimension (later 4),
ι indexes field components, r is the frequency unit.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FBI

set_option autoImplicit false
open scoped Matrix Matrix.Norms.Elementwise

variable {d : ℕ} {ι : Type}

/-- Semiclassical derivative Dⱼ = −i∂ⱼ/r. Index `none` denotes identity;
the corresponding frequency monomial (`freq`) is 1. -/
def D [Fintype ι] (r : ℝ) (i : Option (Fin d)) (u : X d → ι → ℂ) : X d → ι → ℂ :=
  match i with
  | none => u
  | some j => fun x => (-Complex.I * (r : ℂ)⁻¹) • pd j u x

def freq (i : Option (Fin d)) (κ : X d) : ℝ :=
  match i with
  | none => 1
  | some j => κ j

/-- Coefficients of the system. See `Op.apply`. -/
structure Op (d : ℕ) (ι : Type) where
  a : Option (Fin d) → Option (Fin d) → X d → ℝ
  b : Option (Fin d) → X d → Matrix ι ι ℝ
  c : X d → Matrix ι ι ℝ

variable (P : Op d ι)

/-- Principal symbol (after division by r), a scalar real quadratic in κ. -/
def Op.symbol (z : Ray.Phase d) : ℝ :=
  ∑ i, ∑ j, P.a i j z.1 * freq i z.2 * freq j z.2

/-- The b-part of the symbol, stripping off a factor i. -/
def Op.drift (z : Ray.Phase d) : Matrix ι ι ℝ :=
  ∑ i, freq i z.2 • P.b i z.1

variable [Fintype ι]

def act (B : Matrix ι ι ℝ) (w : ι → ℂ) : ι → ℂ :=
  fun i => ∑ j, B i j • w j

/-- The operator P. Divergence form principal
part, plus an i b D term, plus potential. -/
def Op.apply (r : ℝ) (u : X d → ι → ℂ) (x : X d) : ι → ℂ :=
  r • (∑ i, ∑ j, D r i (fun y => P.a i j y • D r j u y) x) +
  Complex.I • (∑ i, act (P.b i x) (D r i u x)) +
  act (P.c x) (u x)

/-- Real energy form. For symmetric A, writing U for `P.drift`, this is the
quadratic form of H_p A + A U + Uᵀ A. -/
def Op.form (A : Ray.Phase d → Matrix ι ι ℝ) (z : Ray.Phase d) (v : ι → ℝ) : ℝ :=
  v ⬝ᵥ (fderiv ℝ A z (Ray.hamil P.symbol z) *ᵥ v) +
    2 * (v ⬝ᵥ (A z *ᵥ (P.drift z *ᵥ v)))

/-- Its extension to complex vectors. -/
def Op.cform (A : Ray.Phase d → Matrix ι ι ℝ) (z : Ray.Phase d) (v : ι → ℂ) : ℝ :=
  P.form A z (fun i => (v i).re) + P.form A z (fun i => (v i).im)

/-- Set up to test Pu against u with phase-space multiplier A. -/
structure Energy (d : ℕ) (ι : Type) where
  K : Scale
  r : ℋ ℝ
  P : ℋ (Op d ι)
  u : ℋ (X d → ι → ℂ)
  center : ℋ (X d)
  A : ℋ (Ray.Phase d → Matrix ι ι ℝ)
  weight : ℋ (Ray.Phase d → ℝ)
  γ : ℝ

namespace Energy

variable (e : Energy d ι)

omit [Fintype ι] in
def ball : ℋ (Set (Ray.Phase d)) :=
  Metric.closedBall (e.center, 0) (e.K.val ^ (0.0001 : ℝ))

/-- Coefficient, support and multiplier budgets in powers of K up to subpower
factors. A costs K^{.0005} times the weight, each derivative costing K^γ; coefficients
a, b cost K^{.0005} with derivative loss K^{.004}; the potential is tiny. We suppose
r has exponent ≥ 3γ+.013 to absorb error terms. The field just needs C² and moderate
values (and support bound). -/
structure Sound : Prop where
  pos : Ev (0 < e.r)
  -- For concreteness; in fact we need only lower bounds on r.
  modt : e.K.Modt e.r
  lo : e.K.Lo (3*e.γ + 0.013) e.r
  gap : 0.01 ≤ e.γ
  s_a : Ev (∀ i j, e.P.a i j = e.P.a j i)
  a (i j : Option (Fin d)) (x : ℋ (X d)) :
    e.K.g.Sym ⊤ (e.P.a i j) x (fun _ => e.K.val ^ (0.004 : ℝ)) (e.K.val ^ (0.0005 : ℝ))
  b (i : Option (Fin d)) (x : ℋ (X d)) :
    e.K.g.Sym ⊤ (e.P.b i) x (fun _ => e.K.val ^ (0.004 : ℝ)) (e.K.val ^ (0.0005 : ℝ))
  c (x : ℋ (X d)) :
    e.K.g.Sym ⊤ e.P.c x (fun _ => e.K.val ^ (0.004 : ℝ)) (e.K.val ^ (-0.01 : ℝ))
  uc : Ev (∀ x, CAt 2 e.u x)
  us : Ev (Function.support e.u ⊆ Metric.closedBall e.center (e.K.val ^ (0.0001 : ℝ)))
  ub : ∃ B : ℝ, Ev (∀ x, ‖e.u x‖ ≤ e.K.val ^ B)
  transpose : Ev (∀ z, (e.A z).transpose = e.A z)
  range : Ev (∀ z, e.weight z ∈ Set.Icc 0 1)
  support : Ev (Function.support e.A ⊆ e.ball)
  A (z : ℋ (Ray.Phase d)) :
    e.K.g.Sym ⊤ e.A z (fun _ => e.K.val ^ e.γ) (e.K.val ^ (0.0005 : ℝ) * e.weight z)

end Energy

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FBI
