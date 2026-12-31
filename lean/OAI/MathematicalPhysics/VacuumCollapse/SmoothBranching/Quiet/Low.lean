module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CoreAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeDefs

/-!
# Cone update at low regularity

Pole lemma, derived solely from the parallel null tractor.
Use also with the connection after subtracting the oscillatory potential
term, since this preserves parallelism and the induced metric.

We also give a negative time extension lemma to get open neighborhoods even
for developments originally controlled on a slab.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet

set_option autoImplicit false

public section

noncomputable section

open Cartan CEFE Set Filter
open scoped Topology FastInstances FastInstances.Normed

abbrev FrameData := Tcr × Frm TAlg

/-- Companion fields: parallel null tractor for a frame connection
(no curvature or torsion requirements). -/
structure FrameAt (c : Cap) (u : V 4 → FrameData) (p : V 4) : Prop where
  cd : ContDiffAt ℝ 2 u p
  metric : c.g p = pull (eta 4) (legsMat (legs (u p).2))
  sliced : Sliced (c.g p)
  Ω : c.Ω p = (u p).1.Ω
  norm : (u p).1.dot (u p).1 = 0
  parallel : par (u p).1 (u p).2 (parts (fun q => (u q).1) p) = 0

/-- Past shape persists given low-order control of frame data.

Bottom unchanged: same Ω on time-zero slice. For the perturbed data,
neighborhood identities are required on the half-region
(in particular, holding on **open germs** even at the edge);
closeness only required on the half-region. -/
class Pole : Prop where
  persists {c K v u} (cap : PastShape c K v)
    (frame : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, FrameAt c u q)
    {U : Set (V 4)} (hU : U ∈ 𝓝ˢ K) :
    ∃ δ > 0, ∀ (c' : Cap) (u' : V 4 → FrameData),
      (∀ p ∈ U, p 0 = 0 → c'.Ω p = c.Ω p) →
      (∀ p ∈ U, 0 ≤ p 0 → ∀ᶠ q in 𝓝 p, FrameAt c' u' q) →
      (∀ p ∈ U, 0 ≤ p 0 → dist (u' p) (u p) < δ) →
      ∃ K' v', PastShape c' K' v' ∧ K' ⊆ U ∧
        ∀ p : V 4, p 0 = 0 → (p ∈ K' ↔ p ∈ K)

/-- Extend a vacuum evolution through the time-zero slice. -/
class Extend : Prop where
  negative {k : ℕ} (hk : 6 ≤ k) {K : Set (V 4)} (hK : IsCompact K)
    (time : ∀ p ∈ K, 0 ≤ p 0) (X : V 4 → Raw)
    (reg : ∀ p ∈ K, ContDiffAt ℝ (k + 20) X p ∧ TimeFrame (X p).cof)
    (vac : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, 0 ≤ q 0 → Exact X 0 q 0) :
    ∃ X' : V 4 → Raw, (∀ q : V 4, 0 ≤ q 0 → X' q = X q) ∧
      ∀ p ∈ K, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k X' q ∧ TimeFrame (X' q).cof ∧ Exact X' 0 q 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet
