module

public import OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship.Cauchy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchModelAF
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.NewsPowerAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsRCE

/-!
# Paper I.B: the radiation problem (statement); joint statement with I.A
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship

set_option autoImplicit false
@[expose] public section

open SmoothBranching

open SmoothBranching.News

/-- The MG development is the universal smooth retarded solution of
the news. In particular:
* regular conformal equations through the vertex (automatic even on
  competitors)
* marked Minkowski early past in the case of pulses.

Asserted for all MG developments with datum `d`; existence is included
in our Cauchy result. -/
def Gives (f : News) (d : Data) : Prop :=
  ∀ (N : Mfd 4) (g : Lor N) (M : Set N) (σ : V 3 → N),
    g.MG M σ → g.data σ = d →
    ∃ X e, Universal g M X e f ∧ X.CE ∧ (CompactTime f → X.EarlyMinkowski)

/-- Infinite-dimensional family (embedded Hilbert cube) in `s`.

`Cube` includes common support bound, same shear change, even
pointwise equality of power (so in particular the same integrated
energy flux at each angle). The recovered data have one common
positive mass, zero momentum and strong decay to all orders after
mass subtraction. -/
def HasFamily (s : Set News) (recover : News → Data) : Prop :=
  ∃ (m : ℝ) (F : Power.HilbertCube → News), 0 < m ∧ Power.Cube 0 0 F ∧
    ∀ t, F t ∈ s ∧ (recover (F t)).Fine m ∧ (recover (F t)).HasADM (tx m 0)

/-- I.B, for open set of data `u` from I.A.

`s`: the open set of Schwartz news (openness at one finite order);
`PulseDense`: even in Schwartz topology.
-/
def RadiationResult (u : Set Data) : Prop :=
  ∃ (k : ℕ) (s : Set News) (recover : News → Data),
    s.Nonempty ∧ OpenAtOrder k s ∧ PulseDense s ∧
    (∀ f ∈ s, recover f ∈ u ∧ Gives f (recover f)) ∧
    HasFamily s recover

/-- Theorems I.A and I.B, with the same `u`. Thus for every news
in I.B (including the special family), we have the universal
solution *and* the Cauchy conclusions for the same development. -/
def Joint : Prop :=
  ∀ r ≥ 100, ∃ j ≥ 100, ∃ u, CauchyResult r j u ∧ RadiationResult u

end

end OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship
