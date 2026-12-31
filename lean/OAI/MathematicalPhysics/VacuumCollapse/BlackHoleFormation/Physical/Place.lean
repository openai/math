module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchNews
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorGeoDefs

/-!
# The whole development

`Place` is where we place a computed region as an open past set.
The whole spacetime may be strictly bigger, e.g., beyond the
outflow wall of the exterior stability problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped ContDiff

@[expose] public section
open SmoothBranching

structure Place (N : Mfd 4) where
  M : Mfd 4
  g : Lor M
  e : N → M

variable {N : Mfd 4}

structure Place.Good (p : Place N) (g : Lor N) (R : Set N) (f : News) : Prop where
  mg : ∃ σ, p.g.MG univ σ
  retarded : p.g.Retarded univ f
  complete : p.g.PastComplete univ
  iso : g.IsoEmb p.g 40 R univ p.e
  past : p.g.PastSet univ (p.e '' R)

/-- Past runs out through the given collar.
Unlike `News.Retarded`, no separation or full ambient regularity hypothesis here.
We will use this on both the strict early piece and the whole computed
region. -/
def Sourced (g : Lor N) (R : Set N) (f : News) (ambient : Set N := R) : Prop :=
  ∃ (X : News.Collar) (e : V 4 → N), X.Valid f ∧
    X.lor.IsoEmb g 1 X.body R e ∧
    ∀ p, g.reverse.Ray ambient p →
      ∃ x ∈ NP.scri, ∃ z : ℝ → V 4,
        Tendsto z atTop (𝓝 x) ∧
        (∀ᶠ t in atTop, z t ∈ X.body ∧ e (z t) = p t)

class PlaceAPI : Prop where
  place {N : Mfd 4} {g : Lor N} {R T : Set N} {f : News} :
    g.RicciFlat 40 R → T ⊆ R → Sourced g T f R → g.GH R ∧
      ∃ p : Place N, p.Good g R f ∧
        (∃ C ⊆ p.e '' T, p.g.Cauchy univ C) ∧ ∀ x, ∃ y ∈ T, p.g.Causal univ (p.e y) x

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
