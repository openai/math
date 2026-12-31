module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.ConstraintAdj
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManKillingPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.LaunchSliceData

/-!
# From a Killing witness to a constraint repair witness

See Zd1 (Killing initial data). Here the spacetime witness lies in a
sufficiently short window so that we do not need a hypothesis about every
collar of the slice. Also recording stability, to allow transferring from a
reference slice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint

set_option autoImplicit false

@[expose] public section
noncomputable section

open Coord Filter
open scoped Topology Matrix.Norms.Elementwise

class KID_API : Prop where
  witness {g : V 4 → Mat 4 4} {Λ t : ℝ} {x : V 3} {r c : ℝ}
    (hr : r ∈ Set.Ioo 0 (1/4)) (hc : 1 < c)
    (hg : ∀ z ∈ Metric.ball (tx t x) r, IsMetricAt 40 g z)
    (hs : ∀ z ∈ Metric.ball (tx t x) r, Sliced (g z))
    (hv : ∀ z ∈ Metric.ball (tx t x) r, ricci g z = Λ • g z)
    (hspeed : ∀ z ∈ Metric.ball (tx t x) r,
      ∀ v, bil (g z) v v ≤ 0 → ‖v‖ ≤ c * |v 0|)
    (w : NoKilling g (Metric.ball (tx t x) (r / (16 * c)))) :
    ∀ y, AdjKernel Λ (sliceData g t) y (Metric.ball x r) → Set.EqOn y 0 (Metric.ball x r)
  stable {ι : Type} {l : Filter ι} {Λ : ℝ} {w : Pair} {L : ι → ℝ} {v : ι → Pair}
    {U W : Set (V 3)}
    (ho : IsOpen U) (hc : IsPreconnected U)
    (hw : ∀ x ∈ U, ContDiffAt ℝ 2 w x ∧ (w x).1.PosDef)
    (ho' : IsOpen W) (hne : W.Nonempty) (hsub : W ⊆ U)
    (h : ∀ y, AdjKernel Λ w y W → Set.EqOn y 0 W)
    (ht : Tendsto L l (𝓝 Λ)) (hv : TendsCOn 2 l v w U)
    (he : ∀ᶠ i in l, ∀ x ∈ U, ContDiffAt ℝ 2 (v i) x ∧ (v i x).1.PosDef) :
    ∀ᶠ i in l, ∀ y, AdjKernel (L i) (v i) y U → Set.EqOn y 0 U

lemma KID_API.witness_of_wBall [KID_API] {g : V 4 → Mat 4 4} {Λ t : ℝ} {x : V 3} {r : ℝ}
    (hr : r ∈ Set.Ioo 0 (1/4))
    (hg : ∀ z ∈ Metric.ball (tx t x) r, IsMetricAt 40 g z)
    (hs : ∀ z ∈ Metric.ball (tx t x) r, Sliced (g z))
    (hv : ∀ z ∈ Metric.ball (tx t x) r, ricci g z = Λ • g z)
    (w : WBall g (tx t x) r) :
    ∀ y, AdjKernel Λ (sliceData g t) y (Metric.ball x r) → Set.EqOn y 0 (Metric.ball x r) := by
  obtain ⟨c, hc, hs', hh⟩ := w
  exact KID_API.witness hr hc hg hs hv
    (fun z hz => (hs' z (Metric.ball_subset_closedBall hz)).self_of_nhds)
    hh.noKilling

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint
