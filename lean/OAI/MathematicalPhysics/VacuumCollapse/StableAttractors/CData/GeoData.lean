module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.GeoAtlasClosed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalHL

/-!
# Validity and topology of constraint data

These definitions are for use on a smooth atlas without boundary; for the topology,
an atlas on a compact manifold. We work with actual fields and the usual local Sobolev
regularity/norms in charts. Constraints are imposed classically, since we work at high
regularity only.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CData

set_option autoImplicit false

/-- Regularity and constraints. Taking `J = ⊤` specifies smooth constraint data. -/
structure Valid (M : Atlas 3) (Λ : ℝ) (J : ℕ∞) (d : CData M) : Prop where
  pos : ∀ p ∈ M.pts, (d.1 p).PosDef
  symm : ∀ p ∈ M.pts, (d.2 p).Symm
  hreg : ∀ e ∈ M.charts, ∀ x ∈ e.box, HLAt J (e.metric d.1) x
  kreg : ∀ e ∈ M.charts, ∀ x ∈ e.box, HLAt (J - 1) (e.metric d.2) x
  constraints : ∀ e ∈ M.charts, ∀ x ∈ e.box, ConstraintsAt Λ (e.metric d.1) (e.metric d.2) x

/-- Sobolev seminorm on a chart subdomain. -/
def chartNorm {P : Type} (e : Chart 3 P) (J : ℕ) (s : Set (X 3)) (d : CData P) : ℝ :=
  hNorm J (e.metric d.1) s + hNorm (J - 1) (e.metric d.2) s

/-- Basic tests for the local Sobolev topology. -/
structure Test (M : Atlas 3) where
  chart : Chart 3 M
  mem : chart ∈ M.charts
  set : Set (X 3)
  compact : IsCompact set
  sub : set ⊆ chart.box

/-- Close in the indicated chart seminorms. -/
def Close (M : Atlas 3) (J : ℕ) (ts : Finset (Test M)) (ε : ℝ) (d d' : CData M) : Prop :=
  ∀ t ∈ ts, chartNorm t.chart J t.set (d' - d) < ε

/-- A nonempty relatively open set with smooth members dense. -/
structure Basin (M : Atlas 3) (Λ : ℝ) (J : ℕ) (U : Set (CData M)) : Prop where
  nonempty : U.Nonempty
  valid : ∀ d ∈ U, Valid M Λ J d
  isOpen : ∀ d ∈ U, ∃ ts, ∃ ε > 0, ∀ d', Valid M Λ J d' → Close M J ts ε d d' → d' ∈ U
  dense : ∀ d ∈ U, ∀ ts, ∀ ε > 0, ∃ d' ∈ U, Valid M Λ ⊤ d' ∧ Close M J ts ε d d'

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CData
