module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Pattern
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Chain

/-!
# Entrance and exit analysis contracts

The many-stage induction between them carries spectral and amplitude
and localization invariants through all rounds and resets costs.

These contracts concern a *single* execution point (real physical
fields), with no mention of the physical continuation. The entrance
and exit analysis (see Edges) receives transcripts, not physical
equations. Compare Paper I, §§37–38.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Purify.Executive

open Set Metric VortexLayer
open scoped FastVector

variable {p : TierBudgets}

/-! ## Load

The single PM transcript of an entire scrub, starting with the
memory specification. Entrance indexing convention: (g_0=`Stage.load`)
ends at stage index 1. So we ask for tracks at index 1.
For the gauge head stamp, we have two books: whole list and quiet.
-/

/-- Hall of Cartesian cells, including well beyond those on which we'll track. -/
def hall (p : TierBudgets) (d : Port) := {x : R3 | d.h * ‖x‖ ≤ p.tierBudget 39000}

/-- Paid after the initial scrub. -/
structure Lit (d : Port) (Λ : Finset ℝ)
    (M : ℝ → Amp.Packet) (main quiet : SpectralBudget p) (z : Pair) : Prop where
  size (j x) : d.h * ‖x‖ ≤ p.tierBudget 37000 →
    ‖z.get j x‖ ≤ p.D ^ (-0.01 : ℝ)
  tracks (x) : d.h * ‖x‖ ≤ p.tierBudget 37000 → ∀ k ∈ Λ,
    Amp.TracksAt p (carrier p 0 k) 1 1 z (M k) x
  stamp (x) : d.h * ‖x‖ ≤ p.tierBudget 37000 →
    main.HeadAt 0 x z ∧ (2 * d.e ≤ d.h * x 0 → quiet.HeadAt 0 x z)

/-! ## Exit

Input is a PM transcript quartet and estimates nicely tailored
to handling both spectrum and fidelity over the two changes of
labels. No separate pilot or weak-localization analysis needed
here.

Only inside the port screen do we finally care about fidelity
or spectrum. Thus we only request detailed slide analysis at Cartesian
labels with `d.h * ‖X‖ ≤ p.cash 33000`, nowhere near the pilot parking
spot.

On data rows, near the port screen, the slide
transition is the identity. Elsewhere we pay like through
a huge shear but can use the spectral account's tiny-field
discount to switch to the exit weight.
-/

structure ExitLog where
  /-- First half of slide. -/
  out : Log
  /-- Returning half. -/
  back : Log
  /-- Final Cartesian scrub. -/
  scrub : Log
  /-- Final heat, in port cells. -/
  port : Log

/-- Fields A and B on new and old frames. Along a plotting interval
in x they are related by a constant matrix with the given cost. -/
def From (A : Pair) (X : R3) (B : Pair) (Y : R3) (cost : ℝ) : Prop :=
  ∀ j, ∃ m : Mat 3 3, ‖m‖ ≤ cost ∧
    ∀ t : ℝ, |t| ≤ 1000 →
      A.get j (X + t • unitVec 0) = m (B.get j (Y + t • unitVec 0))

/-- Matrix on a straight port arc. -/
def bar : Mat 3 3 := 1 + outer (unitVec 1) (unitVec 2)

lemma bar_apply (x) : bar x = x + x 2 • unitVec 1 := by simp [bar]

lemma bar_norm : ‖bar‖ ≤ 2 := by
  refine bar.opNorm_le_bound (by norm_num) fun x => ?_
  rw [bar_apply, two_mul]
  refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
  simpa [norm_smul] using PiLp.norm_apply_le x 2

def Straight (P : Pair) (X : R3) (C : Pair) (Y : R3) : Prop :=
  ∀ z, ‖z‖ ≤ 100 →
    P.m (X + z) = transp bar (C.m (Y + bar z)) ∧
    P.W (X + z) = bar.inverse (C.W (Y + bar z))

structure ExitLog.Ready (g : ExitLog) (d : Port) (K : Set R3)
    (v : R3 → R3) (main quiet : SpectralBudget p) : Prop where
  out : g.out.Good p (.shear .slide) (hall p d)
  back : g.back.Good p (.shear .slide) (hall p d)
  scrub : g.scrub.Good p .scrub (hall p d)
  joint : g.scrub.start = g.back.stop
  port : ∀ X ∈ d.inside,
    g.port.Good p .finish (closedBall X (p.V ^ (0.66 : ℝ)))

  stamp (x) : d.h * ‖x‖ ≤ p.tierBudget 36000 →
    main.HeadAt p.rounds x g.out.start ∧
      (2.1 * d.e ≤ d.h * x 0 → quiet.HeadAt p.rounds x g.out.start)

  -- At each relevant point after the slide changes labels, either
  -- the transfer is locally trivial and we know m well there,
  -- or the fields are locally tiny and we just pay one matrix loss
  -- for slicing in x.
  across (X) : d.h * ‖X‖ ≤ p.tierBudget 33000 →
    ((∀ x ∈ closedBall X 1000, ∀ j, g.back.start.get j x = g.out.stop.get j x) ∧
      ∀ x ∈ closedBall X 1000, ‖g.out.start.m x - v x‖ ≤ p.D ^ (1.87 : ℝ)) ∨
    (v X = 0 ∧ PairBound g.back.start (closedBall X 1000) (p.V ^ (-200 : ℝ)) ∧
     ∃ Y, d.h * ‖Y‖ ≤ p.tierBudget 35500 ∧ X 0 ≤ Y 0 ∧
       From g.back.start X g.out.stop Y p.V)

  -- At split: straight or tiny; slice description even of the
  -- bent arc. Here All y,z etc are cell coords. `d.cart` goes
  -- from port to Cartesian.
  slices : ∀ X ∈ d.inside, ∀ Y ∈ closedBall X (p.V ^ (0.655 : ℝ)),
    d.h * ‖d.cart Y‖ ≤ p.tierBudget 32000 ∧ d.cart Y 0 = Y 0 ∧
    From g.port.start Y g.scrub.stop (d.cart Y) (p.tierBudget 110000)
  window : ∀ X ∈ d.inside,
    Straight g.port.start X g.scrub.stop (d.cart X) ∨
    (PairBound g.port.start (closedBall X 100) (p.V ^ (-200 : ℝ)) ∧
      ∀ y ∈ K, 100 ≤ dist (d.cart X) y)

end VorticityPreparation.LayerGeneration.Purify.Executive

end

end OAI.MathematicalPhysics.NavierStokes
