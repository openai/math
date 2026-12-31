module
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.Real.Sqrt

/-!
# Antipodal splitting

Mass-one Kerr in outgoing coordinates on the compact exterior slab from the past
horizon (away from bifurcation) to future scri. With a radial rotation
(`G` controls its speed).

A weak form of the Kerr lens splitting (Paper VI, “Splitting of the antipodal
rays in Kerr”): for a point on the past face not too near either pole and
small nonzero spin, there is a path of target angles where the earliest-arrival
directions are separated into two classes, with opposite winners at the two ends.
This suffices for the contact argument; in particular one need not study the
degeneracies at the ends of a tie arc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split

set_option autoImplicit false

@[expose] public noncomputable section

open Set
open scoped Matrix ContDiff

abbrev E := Fin 3 → ℝ

/-- The past face is `w = horizon a`. -/
def horizon (a : ℝ) : ℝ := (1 + Real.sqrt (1 - a^2))⁻¹

/-- Metric square on a velocity (`dt,dw,dn`), conformal to Kerr on the slab interior.
`t` is temporal, retarded time minus reciprocal radius `w`.
`A` is the dimensionless spin vector. `G` relates to an axial angular coordinate shift. -/
def form (G : ℝ → ℝ) (A : E) (w : ℝ) (n : E) (dt dw : ℝ) (dn : E) : ℝ :=
  let r := A ⨯₃ n
  let q := 1 + w^2 * (A ⬝ᵥ n)^2
  let f := w^2 * (1 - 2*w + w^2 * (A ⬝ᵥ A)) / q
  let dN := dn - (G w * dw) • r
  let θ := dt + dw - r ⬝ᵥ dN
  let δ := dN - (w^2 / q * θ) • r
  (-f) * θ^2 + 2 * θ * dw + q * (δ ⬝ᵥ δ)

/-- Path on unit interval, including velocities. No time origin required. -/
structure Trip where
  t : ℝ → ℝ
  w : ℝ → ℝ
  n : ℝ → E
  dt : ℝ → ℝ
  dw : ℝ → ℝ
  dn : ℝ → E

namespace Trip

def cost (c : Trip) : ℝ := c.t 1 - c.t 0

def test (c : Trip) (G : ℝ → ℝ) (A : E) (s : ℝ) : ℝ :=
  form G A (c.w s) (c.n s) (c.dt s) (c.dw s) (c.dn s)

/-- `C¹`, time increasing, specified source and target. -/
structure Good (c : Trip) (a : ℝ) (p z : E) : Prop where
  hasT : ∀ s ∈ Icc 0 1, HasDerivWithinAt c.t (c.dt s) (Icc 0 1) s
  hasW : ∀ s ∈ Icc 0 1, HasDerivWithinAt c.w (c.dw s) (Icc 0 1) s
  hasN : ∀ s ∈ Icc 0 1, HasDerivWithinAt c.n (c.dn s) (Icc 0 1) s
  ct : ContinuousOn c.dt (Icc 0 1)
  cw : ContinuousOn c.dw (Icc 0 1)
  cn : ContinuousOn c.dn (Icc 0 1)
  forward : ∀ s ∈ Icc 0 1, 0 < c.dt s
  slab : ∀ s ∈ Icc 0 1, c.w s ∈ Icc 0 (horizon a)
  unit : ∀ s ∈ Icc 0 1, c.n s ⬝ᵥ c.n s = 1
  sourceW : c.w 0 = horizon a
  targetW : c.w 1 = 0
  sourceN : c.n 0 = p
  targetN : c.n 1 = z

/-- Timelike competitor. We can test against just those paths whose radius strictly increases. -/
structure Quick (c : Trip) (G : ℝ → ℝ) (a : ℝ) (e p z : E) : Prop
    extends c.Good a p z where
  out : ∀ s ∈ Icc 0 1, c.dw s < 0
  timed : ∀ s ∈ Icc 0 1, c.test G (a • e) s < 0

/-- Causal, temporal parametrization, arriving no later than competitors.
Assumes a speed and acceleration bound in that parametrization (e.g. for unbroken light rays). -/
structure Wins (c : Trip) (G : ℝ → ℝ) (C a : ℝ) (e p z : E) : Prop
    extends c.Good a p z where
  causal : ∀ s ∈ Icc 0 1, c.test G (a • e) s ≤ 0
  rate : ∀ s ∈ Icc 0 1, c.dt s = c.cost
  speed : ∀ s ∈ Icc 0 1, |c.dw s| + ‖c.dn s‖ ≤ C * c.cost
  accel : ∀ s ∈ Icc 0 1, ∀ r ∈ Icc 0 1,
    |c.dw s - c.dw r| + ‖c.dn s - c.dn r‖ ≤ C * c.cost^2 * |s - r|
  wins : ∀ d : Trip, d.Quick G a e p z → c.cost ≤ d.cost

/-- End slope tested on the axial field (axis `e`). Here `G 0 = -1`. -/
def mark (c : Trip) (e : E) : ℝ :=
  ((e ⨯₃ c.n 1) ⬝ᵥ c.dn 1) / (- c.dw 1)

end Trip

def Separates (G : ℝ → ℝ) (C a : ℝ) (e p : E) : Prop :=
  ∃ z : ℝ → E, Continuous z ∧ (∀ s, z s ⬝ᵥ z s = 1) ∧
    ∀ s ∈ Icc (-1) 1, ∀ c : Trip, c.Wins G C a e p (z s) →
      c.dw 1 < 0 ∧
      2 < |c.mark e| ∧
      (s = -1 → 2 < c.mark e) ∧ (s = 1 → c.mark e < -2)

/-- There is a gauge giving the antipodal split. -/
def Result : Prop :=
  ∃ G : ℝ → ℝ,
    (∀ w, -1/10 < w → ContDiffAt ℝ ∞ G w) ∧
    G 0 = -1 ∧
    ∀ C : ℝ, ∃ a₀ : ℝ, 0 < a₀ ∧
      ∀ a ∈ Ioo 0 a₀, ∀ e p : E,
        e ⬝ᵥ e = 1 → p ⬝ᵥ p = 1 → |e ⬝ᵥ p| ≤ 1/2 →
        Separates G C a e p

class Law : Prop where
  result : Result

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split
