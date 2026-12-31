module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallDirectExperiment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsTensor

/-!
# Input to "Independent limits of the two radiation fields"

The diagonal argument applies to any rectangle of diamonds and news-derived signals
with the specified convergence and availability of regular resolutions.
This interface only includes what's needed for that argument. In particular the
interpretation of the diamonds (conformal completion, marked news of the displayed
spacetime itself, nontrivial singularity at O) is not needed in the diagonal argument;
it's specified and proved separately, on the side constructing the rectangle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cor

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Matrix.Norms.Elementwise ContDiff
open ADS ADS.Tangent

/-- Hilbert cube. -/
abbrev Label := ℕ → Set.Icc (-1 : ℝ) 1

/-- Pair of labels (a,b); false for past (a), true for future (b). -/
abbrev Pair := Bool → Label

def pol : Bool → Pol
  | false => .past
  | true => .future

abbrev Signal := cyl → Mat 3 3

/-- Common slice marking σ (for the AF resolutions; e.g., time zero),
limiting spacetimes g, limiting incoming/outgoing signals F.
We work in a smooth global chart on the open diamond, with
coordinate 0 a monotone reparametrization of cylinder time, event O at zero. -/
structure Canvas where
  σ : V 3 → V 4
  g : Pair → Lor (flat 4)
  F : Bool → Label → Signal

def Canvas.pair (C : Canvas) (a : Pair) (p : Bool) : Signal :=
  C.F p (a p)

/-- One resolved spacetime; both signals available together in one tangent experiment. -/
structure Resolution where
  g : Lor (flat 4)
  F : Bool → Signal
  E : Experiment

def Temporal (g : Lor (flat 4)) (x : V 4) : Prop :=
  (g.cone x).temporal (Pi.single 0 1)

/-- Covariant or contravariant components, depending on d. -/
def field (d : Bool) (g : Lor (flat 4)) (x : V 4) : Mat 4 4 :=
  match d with
  | false => g.mat x
  | true => (g.mat x)⁻¹

/-- Uniform subpower bounds near O, through order 2, on both metric
and inverse. The neighborhood may depend on δ. -/
def Subpower {ι : Type} (g : ι → Lor (flat 4)) : Prop :=
  ∀ d, ∀ j : ℕ, j ≤ 2 → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, ∀ᶠ x : V 4 in 𝓝[≠] 0, ∀ i,
      ‖x‖ ^ ((j : ℝ) + δ) * ‖iteratedFDeriv ℝ j (field d (g i)) x‖ ≤ C

structure Resolution.Valid (r : Resolution) (σ : V 3 → V 4) : Prop where
  dev : r.g.Dev univ σ
  temporal : ∀ x, Temporal r.g x
  eligible : r.E ∈ Eligible
  data : r.g.data σ = r.E.data
  waves (p) : ∀ K : Set cyl, IsCompact K →
    ∃ w ∈ r.E.waves, w.pol = pol p ∧ K ⊆ w.dom ∧ ∀ q ∈ K, w.signal =ᶠ[𝓝 q] r.F p

/-- Resolving sequence at one label pair. -/
structure Canvas.Resolves (C : Canvas) (a : Pair) (r : ℕ → Resolution) : Prop where
  valid (n) : (r n).Valid C.σ
  metric : ∀ x : V 4, x ≠ 0 →
    TendsCAt ∞ atTop (fun n => (r n).g.mat) (C.g a).mat x
  subpower : Subpower (fun n => (r n).g)
  signal : ∀ p q,
    cyl.TendsTensorAt ∞ atTop (fun n => (r n).F p) (C.pair a p) q

structure Canvas.Input (C : Canvas) : Prop where
  vacuum (a) : (C.g a).Vacuum ∞ ({0}ᶜ : Set (V 4))
  temporal (a) : ∀ x : V 4, x ≠ 0 → Temporal (C.g a) x
  metric (a) : ∀ x : V 4, x ≠ 0 →
    TendsCAt ∞ (𝓝 a) (fun b => (C.g b).mat) (C.g a).mat x
  subpower : Subpower C.g
  signal : ∀ p a q, cyl.TendsTensorAt ∞ (𝓝 a) (C.F p) (C.F p a) q
  injective (p) : Function.Injective (C.F p)
  resolves (a) : ∃ r, C.Resolves a r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cor
