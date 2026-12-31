module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Gentle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Run
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Fields
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym

/-!
# Background hypotheses for cylinder propagation

We only need metric and launch amplitude. The other cell fields are
ignored in the cylinder construction. Bounds are tested along a D run. In particular, `N`-subpower losses readily absorb
any fixed power of the period, and `bank` is much slower still.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll

open scoped Accelerate FastAdditive

set_option autoImplicit false

attribute [local instance] Run.curr

variable [Run]

/-- Bounds common to background and variation. `cost` is an inverse length
at unit scale for symbol estimates; we allow this loss in amplitude estimates
for variations. -/
structure Inputs (cost size : ℋ ℝ) (g : ℋ Met) (β : ℋ GasDir) : Prop where
  metric (x : ℋ (X 4)) : Ev (x ≠ 0) →
    N.g.Sym ⊤ g x (fun _ => cost / len x) size
  symm : Ev (∀ x, x ≠ 0 → (g x).Symm)
  gas : Ev (Red.Gas 2 β)
  launch (x ξ : ℋ (X 3)) : Ev (x ≠ 0) → Ev (ξ ≠ 0) →
    N.g.Sym ⊤ (Function.uncurry β) (x, ξ)
      (Sum.elim (fun _ => cost / len x) (fun _ => cost / len ξ)) (size * (len ξ)⁻¹ ^ 2)
  per_g : Ev (DSS.Per per g)
  zero : Ev (g 0 = 0)
  per_β : Ev (DSS.Per per β)

/-- The main propagation hypotheses on a metric, including gentleness. -/
structure Climate (g : ℋ Met) : Prop where
  metric (x : ℋ (X 4)) : Ev (x ≠ 0) →
    N.g.Sym ⊤ g x (fun _ => 1 / len x) 1
  temporal : Ev (∀ x, x ≠ 0 → Temporal (g x) ∧
    temporalSize (g x) ≤ bank ^ (0.01 : ℝ))
  gentle : Ev (Red.GentleBound g (((depth : ℝ)^2)⁻¹) bank)

/-- Background cell. -/
structure Background (b : ℋ Cell) : Prop where
  inputs : Inputs 1 1 b.g b.β
  climate : Climate b.g

/-- Cell variation. -/
def Variation (j : ℋ Cell) (cost size : ℋ ℝ) : Prop :=
  Inputs cost size j.g j.β

/-- Joint regularity in a family through every fixed order on the given
domain, no estimates. -/
def Family {A : ℋ Type} [∀ [Cur], TopologicalSpace A] {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : ℋ (A → Set E)) (f : ℋ (A → E → F)) : Prop :=
  ∀ k : ℕ, Ev (∀ a, ∀ x ∈ s a, Joint k f a x)

variable {A : ℋ Type} [∀ [Cur], TopologicalSpace A]

/-- Family regularity for metrics on punctured spacetime. -/
def JMet (g : ℋ (A → Met)) : Prop :=
  Family (fun _ => {x | x ≠ 0}) g

/-- Family regularity: in addition to the metrics, the launch amplitudes
(at nonzero spatial points and frequencies). -/
structure JCell (b : ℋ (A → Cell)) : Prop where
  metric : JMet (fun a => (b a).g)
  launch : Family (fun _ => {x | x.1 ≠ 0 ∧ x.2 ≠ 0})
    (fun a => Function.uncurry (b a).β)

/-! ## Solutions -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Symbol with damping weight. -/
def Damped (a : ℋ (P → E)) (cost size : ℋ ℝ) : Prop :=
  ∀ p : ℋ P, N.g.Sym ⊤ a p (fun _ => cost) (w p.1 * size)

/-- Negligible jet. -/
def TinyAt (a : ℋ (P → E)) (p : ℋ P) : Prop :=
  ∀ r : ℝ, N.g.Sym ⊤ a p 1 (freq ^ r)

/-- Hard frequency region. -/
def Hard (s : ℋ (Set P)) : Prop :=
  ∀ p : ℋ P, Ev (p ∈ s) → N.Mag 0 p.2

/-- Regular, subpower skew matrix coefficient on a domain. -/
structure SkewOn {ι : Type} [Fintype ι] (K : ℋ (P → ι → ι → ℝ)) (s : ℋ (Set P)) : Prop where
  skew : Ev (∀ p ∈ s, ∀ i j, K p i j = -K p j i)
  sym (p : ℋ P) : Ev (p ∈ s) → N.g.Sym ⊤ K p 1 1

/-! ## Patching -/

/-- Recenter a cell by the dyadic shift; only first two components matter here. -/
def patch (i : ℤ) (b : Cell) : Cell :=
  (DSS.patch i b.g, DSS.patch i b.β, DSS.patch i b.a, DSS.patch i b.S)

/-- Finite set covering the possibly active patch indices near `x`.
Injective modulo the period. -/
def patches [Trial] (x : X 4) : Finset ℤ :=
  let i := ⌊Real.log (len x) / Real.log 2⌋
  Finset.Icc (i - per / 10) (i + per / 10)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll
