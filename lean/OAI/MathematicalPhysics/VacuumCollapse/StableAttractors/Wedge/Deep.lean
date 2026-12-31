module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Operator
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs

/-!
# Deep energy: setup

Setup for the weighted energy estimate (`Wedge.Deep.energy`, in
`Third.Wedge.Energy`; cf. ESlow.6 / [V] H3). One comoving chart,
coordinates t,z,y; angular label y localized at a center; depth d
increasing exponentially in t; whole region deep (`¬ G.Dom 1 d`).
Estimates at all `Cur` sequences in the region.

An operator on fields, close through all derivatives to
`∂z(∂t−M) − A^{ij} s_i s_j ∂i∂j`, i,j transverse.
The model depends only on t; an indicial growth bound is imposed.
Field smooth (all fixed orders) up to an outflow graph and
vanishing towards low z.

* Base decay to order N+30 and crude high derivative bounds.
* Decay of the residual to order n, through scale-priced derivatives.
  A conditional form allows absorption, e.g., of quadratic terms.

It follows that we have this last decay estimate (through scale-priced
derivatives with **both** angular costs) on the field itself, with a
fixed R-loss.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Matrix action. -/
def matOp {ι : Type} [Fintype ι] : (ι → ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    Matrix.mulVecBilin ℝ ℝ ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap)

theorem matOp_apply {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (v : ι → ℝ) (i : ι) :
    matOp M v i = ∑ j, M i j * v j := rfl

/-- Setup, with fields indexed by `ι`. `b` standard (fixed rates). -/
structure Deep (ι : Type) where
  G : Gauge
  b : Cyl.Rates
  /-- Decay order used against the indicial term. -/
  N : ℝ
  /-- Final decay order. -/
  n : ℝ
  /-- Center label. -/
  y : ℋ (X 2)
  /-- Chart time offset. -/
  c : ℋ ℝ
  /-- Ending time. -/
  e : ℋ ℝ
  /-- Stripe width. -/
  l : ℋ ℝ
  /-- Derivative cap relative to frame. -/
  R : ℋ ℝ
  /-- Envelope. -/
  w : ℋ (ℝ → ℝ)
  /-- Upper graph. -/
  graph : ℋ (ℝ × X 2 → ℝ)
  /-- Lower vanishing width. -/
  B : ℋ ℝ
  /-- Model principal. -/
  A : ℋ (ℝ → Mat 2)
  /-- Model indicial. -/
  M : ℋ (ℝ → ι → ι → ℝ)
  /-- Actual operator. -/
  a : ℋ (X 4 → ShellOp ι)
  /-- Field. -/
  u : ℋ (X 4 → ι → ℝ)

namespace Deep
variable {ι : Type} (D : Deep ι)

/-- Depth. -/
def d : ℋ (ℝ → ℝ) := depth D.b D.c

/-- Price for derivatives, with transverse cost `min(R/s_i, l⁻¹)`. -/
def costs : ℋ (ℝ → X 4) := fun t ↦ twoCap D.b (D.d t) D.R D.l

/-- Frame scales: transverse `d^(1/2−α_i)`, otherwise one. -/
def s : ℋ (ℝ → X 4) := fun t ↦ sVec D.b (D.d t)

/-- Amount of graph outflow margin. -/
def rise : ℋ (ℝ → ℝ) := fun t ↦ D.d t ^ barrierExp D.b

/-- The model operator. -/
def model : ℋ (X 4 → ShellOp ι) :=
  fun x ↦ ShellOp.model (D.A (x 0)) (D.M (x 0))

/-- Size adjusted by decay order and R-loss. -/
def size (n : ℝ) (p : ℕ) : ℋ (ℝ → ℝ) :=
  fun t ↦ D.w t * D.R ^ p * D.d t ^ n

/-- Past of end. -/
def Time (t : ℋ ℝ) : Prop := Ev (t ≤ D.e)

/-- Angular probe near fixed center. -/
def Near (y : ℋ (X 2)) : Prop := ¬ D.G.Dom (1 : ℋ ℝ) ‖y - D.y‖

/-- Event test region. -/
structure Region (x : ℋ (X 4)) : Prop where
  time : D.Time (x 0)
  near : D.Near (X.tail (X.tail x))
  z : D.G.Dom (x 1) 1
  below : Ev (x 1 ≤ D.graph (x 0, X.tail (X.tail x)))

/-- Scalar and geometric conditions. -/
structure Ok : Prop where
  κ : 0 < D.b.κ
  rates : ∀ i, αs D.b i ∈ Set.Ioo 0 0.01
  N : 0 < D.N
  n : D.N + 30 ≤ D.n
  deep : ¬ D.G.Dom (1 : ℋ ℝ) (D.d D.e)
  R : Ev (1 ≤ D.R)
  l : Ev (0 < D.l)
  width : D.G.Dom (D.R * D.l) 1
  w {t : ℋ ℝ} : D.Time t → Ev (0 ≤ D.w t)
  past {t r : ℋ ℝ} : D.Time t → Ev (r ≤ t) →
    D.G.Dom (D.w r) (D.w t * Real.exp (D.b.κ * (t - r)))
  B : D.G.Dom D.B 1
  graph {t : ℋ ℝ} {y : ℋ (X 2)} : D.Time t → D.Near y →
    D.G.Sym ⊤ D.graph (t, y) 1 1
  margin {t : ℋ ℝ} {y : ℋ (X 2)} : D.Time t → D.Near y →
    Ev (pd (.inl ()) D.graph (t, y) < 0) ∧
    D.G.Dom (D.rise t) (pd (.inl ()) D.graph (t, y))

variable [Fintype ι]

/-- Operator conditions. -/
structure Wave : Prop where
  a {x : ℋ (X 4)} : D.Region x →
    D.G.Sym ⊤ (D.a - D.model) x 1 (D.rise (x 0) ^ 2)
  principal {x : ℋ (X 4)} : D.Region x →
    Ev ((D.a x).1.Symm ∧ 0 ≤ (D.a x).1 0 0)
  A {t : ℋ ℝ} : D.Time t → D.G.Sym ⊤ D.A t 1 1
  positive {t : ℋ ℝ} : D.Time t →
    Ev ((D.A t).PosDef) ∧ D.G.Dom (D.A t).inv 1
  M {t : ℋ ℝ} : D.Time t → D.G.Sym ⊤ D.M t 1 1
  flow {t r : ℋ ℝ} : D.Time t → Ev (r ≤ t) →
    D.G.Dom (Ode.prop (fun v ↦ matOp (D.M v)) r t)
      (Real.exp ((D.N - 1) * D.b.κ * (t - r)))

/-- Equation left side. -/
def lhs : ℋ (X 4 → ι → ℝ) :=
  fun x ↦ (D.a x).apply (D.s (x 0)) D.u x

/-- Field assumptions. -/
structure Field : Prop where
  vanishes {x : ℋ (X 4)} : D.Region x → Ev (x 1 < -D.B) →
    ∀ I : List (Fin 4), Ev (pds I D.u x = 0)
  low {x : ℋ (X 4)} : D.Region x → D.G.Dom (D.u x) (D.size (D.N + 30) 0 (x 0))
  crude : ∃ C : ℝ, ∀ x : ℋ (X 4), D.Region x →
    D.G.Sym ⊤ D.u x (fun _ ↦ D.R / D.d (x 0) ^ 2) (D.size C 0 (x 0))
  /-- Equation RHS estimate. May use a weak bootstrap two orders higher. -/
  rhs (k : ℕ) {x : ℋ (X 4)} : D.Region x →
    D.G.Sym (k+2) D.u x (D.costs (x 0)) (D.size (D.N + 5) 4 (x 0)) →
    D.G.Sym k D.lhs x (D.costs (x 0)) (D.size D.n 0 (x 0))

end Deep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
