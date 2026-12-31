module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat.Hit
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Beat: extracting one field

A local visibility argument in Hj, after the resonance calculation.
We want `y = qX` over the entire open visibility set (`vis`), for a
*single* field `X`. There is no connectedness requirement on `vis`.

We use the resonance identity on curves (`OnPath`). In the configurations
available over a given `x`, the probe directions span the cotangent space,
and we may smoothly reparameterize each probe phase at will. This will
enable tuning to get resonance along a whole timelike transversal. We can
even tolerate an exceptional set `bad` on phase space of codimension 2,
allowing for later privacy requirements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Filter Set Topology
open Ultra Generic Distr EAlg
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

open scoped ContDiff

/-- Pointwise challenge. Given finitely many directions through `x`, find
four probes that serve simultaneously: any arc covector among these,
any pair of probes, any tuning. -/
def Challenge (a : Shade) (x : V 4) (arcs : Finset (V 3)) : Prop :=
  ∃ φ : Fin 4 → V 4 → ℝ,
    (∀ i, φ i x = 0 ∧ Eik a.g (φ i) x) ∧
    (∀ i (r : ℝ), 0 < r →
      let v := (graph (φ i) x).dilate r
      a.Good v ∧ a.Clear v) ∧
    (Matrix.of (fun i => grad (φ i) x)).det ≠ 0 ∧
    ∀ p ∈ arcs,
      (∀ i, 0 < speed a.g (φ i) (x,p)) ∧
      ∀ (j : Bool → Fin 4), j false ≠ j true →
        ∀ (f : Bool → ℝ → ℝ), (∀ b, ContDiff ℝ ∞ (f b) ∧ 0 < deriv (f b) 0) →
          let ψ : Phases := fun b => f b ∘ φ (j b)
          speed a.g (diff ψ) (x,p) = 0 → OnPath a ψ (x,p)

/-- Availability hypotheses for extracting `X`. -/
structure Offers (a : Shade) (vis bad : Set Sky) : Prop where
  open_vis : IsOpen vis
  good : ∀ z ∈ vis, a.Good z ∧ a.Clear z
  thin : dimH bad ≤ 5
  challenge (x : V 4) : (∃ p, (x,p) ∈ vis) → Dense {p | (x,p) ∉ bad} →
    (∀ p, (x,p) ∈ vis → a.y =ᵈ[(x,p)] 0) ∨
    (∀ arcs : Finset (V 3), (∀ p ∈ arcs, (x,p) ∈ vis \ bad) → Challenge a x arcs)

class ChallengeAPI : Prop where
  rigid {a : Shade} {vis bad : Set Sky} (h : Offers a vis bad) :
      ∃ X : Sq (V 4 → V 4), ∀ z ∈ vis, Weak X z.1 ∧
        a.y =ᵈ[z] qdot a.g X ∧ (a.y =ᵈ[z] 0 → X =ᵈ[z.1] 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat
