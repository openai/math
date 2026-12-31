module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEstAttr

/-!
# Plots

To simplify the calculus of nonlinear operations (especially radiation regeneration), we
develop an analytic category in powers. Its workhorse is the `Plot`, a curve polynomial
through every order of accuracy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section
@[expose] public section

/-- Two kinds of plots: arcs (nonnegative powers) and Laurent in half-powers. -/
inductive PlotKind
  | arc
  | laur
deriving DecidableEq

def PlotKind.adm (m : PlotKind) (j : ℤ) : Prop := m = .laur ∨ 0 ≤ j

/-- Admissible indices through degree `n` (absolute). -/
def PlotKind.range (m : PlotKind) (n : ℕ) : Finset ℤ :=
  Finset.Icc (if m = .arc then 0 else -(n : ℤ)) n

def PlotKind.mono (m : PlotKind) (j : ℤ) (t : ℝ) : ℝ :=
  match m with
  | .arc => t ^ j
  | .laur => (Real.sqrt t) ^ j

end

namespace Scale

@[expose] public section
open scoped Est

variable (K : Scale) (m : PlotKind)

/-- Plot parameter domain. -/
def PlotDom (t : ℋ ℝ) : Prop :=
  match m with
  | .arc => K.Bd 0 t
  | .laur => Ev (t ∈ Set.Icc (0.8 : ℝ) 1.2)

variable {E : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup E] [∀ [Cur], NormedSpace ℝ E]

/-- A curve polynomial through every accuracy.
`bound`: uniformly moderate on the plot domain.
`approx`: for each power accuracy, an approximating polynomial (of standard finite degree,
with possibly nonstandard coefficients) on that domain. -/
@[estimate f]
structure Plot (f : ℋ (ℝ → E)) : Prop where
  bound : ∃ b : ℝ, ∀ t : ℋ ℝ, K.PlotDom m t → K.Bd b (f t)
  approx (b : ℝ) : ∃ S : Finset ℤ, (∀ j ∈ S, m.adm j) ∧ ∃ c : ℋ (ℤ → E),
    ∀ t : ℋ ℝ, K.PlotDom m t → K.Bd b (f t - ∑ j ∈ S, m.mono j t • c j)

end

-- Dual realizing each coefficient extraction on monomials. The properties guide a
-- noncomputable choice of nodes + weights; unexposed. Not part of public API.

private abbrev Dual := ℋ (Finset ℝ × (PlotKind → ℤ → ℝ → ℝ))

private def Dual.onMono [Cur] (d : Dual) (m : PlotKind) (k : ℤ) : Prop :=
  ∀ j : ℤ, ∑ t ∈ d.1, d.2 m j t * m.mono k t = if k = j then 1 else 0

private structure IsDual (K : Scale) (d : Dual) : Prop where
  loc [Cur] : ∀ t ∈ d.1, t ∈ Set.Icc (0.8 : ℝ) 1.2
  card : K.Bd 0 (Nat.cast (R := ℝ) d.1.card)
  bd (m : PlotKind) (j : ℋ ℤ) (t : ℋ ℝ) : K.Bd 0 (d.2 m j t)
  low [Cur] (m : PlotKind) : ∀ k ∈ m.range 2, Dual.onMono d m k
  high (m : PlotKind) (k : ℤ) : m.adm k → Ev (Dual.onMono d m k)
  inadmiss [Cur] (m : PlotKind) (k : ℤ) : ¬m.adm k → ∀ t, d.2 m k t = 0

private def dual (K : Scale) : Dual :=
  @Classical.epsilon Dual _ (IsDual K)

public def plotNodes (K : Scale) [Cur] : Finset ℝ := (dual K).1

public def plotWeight (K : Scale) [Cur] : PlotKind → ℤ → ℝ → ℝ := (dual K).2

@[expose] public section

variable {E : Type*} [AddCommMonoid E] [SMul ℝ E]

/-- Coefficient extraction for plots, defined by internal finite quadrature.
For vector-space-valued curves: exact on polynomials of degree ≤ 2 (absolute degree index),
and commutes with linear maps. Can also be used e.g. for function-valued curves, where
it commutes with pointwise evaluation. See `Nodes`. -/
def pcoeff (K : Scale) [Cur] (m : PlotKind) (f : ℝ → E) (j : ℤ) : E :=
  ∑ t ∈ K.plotNodes, K.plotWeight m j t • f t

end

end Scale
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
