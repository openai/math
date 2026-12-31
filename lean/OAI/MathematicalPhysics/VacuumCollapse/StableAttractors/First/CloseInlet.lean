module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.Taylor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBasic

/-!
# Inputs to the statistical proposition, and residual splitting

Two parts of the statistical interface:
* An `Inlet` carries *adaptive* inputs, eventually chosen via Picard iteration.
  Only require statistics on an `Admits` domain (`Feeds`: launch regular,
  metric packets controlled with slice and slab estimates; domain compactness
  and zero input).
* The moderate residual goal uses `Pass` (and `PassCap` for the cap quadratic).
  `Clears` allows splitting off L applied to a small lift; the lift could be
  nonsymmetric, L uses the extended local linearization `Tay.L`. Use
  `FBall` (residual budget), `XBall` (metric budget) to measure smallness.
  We ask extra regularity on the lift, useful in the Picard iteration.

See [V] D0.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Budget exponent for statistical inputs and residual. -/
def radExp : ℝ := -1 - 1e-12

/-- Cut exponent above which we use the quasilinear operator. -/
def Uexp [Cut] : ℝ := 1 + 1e-18 / (baseReg + 1 : ℝ)

/-- Top input index. -/
def Ktop [Cut] [Trial] : ℕ := DSS.index (freq ^ Uexp)

/-- Adaptive inputs: list of metric variations by scale (use 0 to Ktop), launch variation. -/
abbrev Inlet := (ℕ → Met) × GasDir

abbrev Inlet.piece (p : Inlet) (j : ℕ) : Met := p.1 j

abbrev Inlet.launch (p : Inlet) : GasDir := p.2

def Inlet.sum [Cut] [Trial] (p : Inlet) : Met :=
  ∑ j ∈ Finset.range (Ktop+1), p.piece j

def Inlet.cell [Cut] [Trial] (p : Inlet) : Cell :=
  (p.sum, p.launch, 0, 0)

attribute [local instance] Run.curr

/-- Inputs on budget, to be read simultaneously even at varying noise. -/
structure Feeds [Cut] [Run] (g : ℋ Met) (p : ℋ Inlet) : Prop where
  launch (s : ℝ) :
    Ev (Gear.Has per s p.launch) ∧ N.Bd radExp (Gear.norm per s p.launch)
  sym : Ev (∀ j ≤ Ktop, (p.piece j).Symm)
  size {j : ℋ ℕ} {i : ℝ} : Ev (j ≤ Ktop) → N.Mag i (DSS.level j) →
    Cost i i .slice (radExp - 1.505*i) (p.piece j)
  eqn {j : ℋ ℕ} {i : ℝ} : Ev (j ≤ Ktop) → N.Mag i (DSS.level j) →
    Cost i i .slab (radExp + 0.465*i) (Tay.L g g (p.piece j))

def inletGraph (q : X 4 → Set Inlet) : Set (X 4 × Inlet) :=
  {z | z.1 ∈ cube ∧ z.2 ∈ q z.1}

/-- A compact domain of adaptive inputs, varying over the macro parameter. -/
structure Admits [Cut] [Run] (g : ℋ (X 4 → Met)) (q : ℋ (X 4 → Set Inlet)) : Prop where
  compact : Ev (IsCompact (inletGraph q))
  metrizable : Ev (TopologicalSpace.MetrizableSpace (inletGraph q))
  zero : ∀ [Cur], ∀ x, 0 ∈ q x
  feeds {x : ℋ (X 4)} {p : ℋ Inlet} : Ev (x ∈ cube) → Ev (p ∈ q x) → Feeds (g x) p

section
variable [Trial]

/-- Weight-shifted residual bounds, using a low and a high Sobolev norm. -/
structure FBall {E : Type} [Gear E] (m h : ℝ) (f : E) (b : ℝ) : Prop where
  lo : Gear.Bd per (0.505 + h) f b
  hi : Gear.Bd per (m + h) f (b * freq ^ (m - 0.505))

/-- Ball for metric variations. Includes an equation and dyadic traces. -/
structure XBall (g : Met) (m : ℝ) (f : Met) (b : ℝ) : Prop where
  metric : FBall m 1 f b
  eqn : Gear.Bd per (-0.465) (Tay.L g g f) b
  trace (j : ℕ) : DSS.level j ≤ freq^2 → ∀ (s : ℤ) (t : ℝ),
    Torus.mass (fun y => DSS.loc DSS.χ s (DSS.dy j f) (X.cons t y)) ≤
      b * DSS.level j ^ (-1.505 : ℝ) / max 1 ((DSS.level j / freq) ^ (m - 2))

/-- Splitting cost for the statistical residual. -/
def Clears [Cut] (g f : Met) (b : ℝ) : Prop :=
  ∃ v, XBall g (baseReg + 1 : ℝ) v b ∧ FBall baseReg 0 (f - Tay.L g g v) b

end

/-- Residual with a power gain over budget, after allowing lift. -/
def Pass [Cut] [Run] (g f : ℋ Met) : Prop :=
  ∃ e < radExp, Ev (Clears g f (freq ^ e))

/-- Cap-divergence residual with power gain; no lifting needed. -/
def PassCap [Cut] [Run] (f : ℋ Vec) : Prop :=
  ∃ e < radExp, Ev (FBall baseReg (-1) f (freq ^ e))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
