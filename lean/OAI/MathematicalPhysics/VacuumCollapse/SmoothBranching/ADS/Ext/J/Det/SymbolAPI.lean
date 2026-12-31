module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMARelay

/-!
# Ordinary action measurement

A symbol theorem for the action of a primitive interaction of
ordinary (full-size, possibly many) hard leaves. In the reserve this
is applied **after** collapsing the pole chains.

ADS: jfabric, "Distinguishing the collisions in one circuit",
"Variation of the symbol at an event", and scalar measurements in
the recovery section.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast] [Stencil] [Chime] [Zoom]

namespace Battle

variable {N : ℕ} (B : Battle (Quire N))

/-- Word data at the given pitch site. -/
def score (y : K) : Score N := localReed y ∘ B.t.reed ∘ B.n

/-- Ordinary hard interaction. No channels skipped. -/
structure Ordinary (s : Stage) (y c : K) : Prop extends B.Ready s where
  full (I) : B.live I
  resonance (i) : Price (prefixGap s) (s.Λ (B.n i))
  pitch : Price (-s.pitchR) y
  plays : (B.score y).Plays s c

end Battle

/-- Signal scale. -/
def songScale (s : Stage) (N : ℕ) : K :=
  s.n / (K.sqrt (s.n * s.τ)) ^ (5 + N)

/-- Response law for a chosen ray.

The common price-unit factor in the two formulas comes from
normalizing Hermite functions and is not included in `ping`.
-/
def Soloist (s : Stage) (k : K) (Lstar : MF) (R : Response) : Prop :=
  ∀ {N : ℕ} {B : Battle (Quire N)} {y c : K} {g : Duel (Quire N)}
    {H T : MF} {Z : Wind} {χ : KC} {A : K} {L : MF},
    B.Ordinary s y c →
    B.Matches s k →
    HardCombat s B g →
    Lawn s k H T →
    Pose s (tag s k).ell (s.siteF y T) Z χ A L →
    Balm (s.ny (s.v 230.20)) (L - Lstar) →
    ∃ f : K, ExactPrice 0 f ∧
      (B.Still → Price (s.ny 0.1)
        (B.signal g / songScale s N - f * ping s (B.score y) c)) ∧
      Price (s.ny 0.09)
        ((B.test g H - B.adjustment χ (φ s k y Z) * B.signal g) /
            (songScale s N * A * s.n : K) -
          f * KC.I * echo s R (B.score y) c)

/-- Measurement of ordinary words. A single ray works for all
words and all nearby poses (same residual to high accuracy). -/
class SymbolTheory : Prop where
  songScale_pos [Zoom] {s : Stage} (valid : s.Valid) (N : ℕ) : 0 < songScale s N
  signal [Zoom] {s : Stage} {N : ℕ} {B : Battle (Quire N)} {y c : K} {g : Duel (Quire N)} :
    B.Ordinary s y c → B.Still → HardCombat s B g →
    ∃ f : K, ExactPrice 0 f ∧ Price (s.ny 0.1)
      (B.signal g / songScale s N - f * ping s (B.score y) c)
  response [Zoom] {s : Stage} {k : K} {Lstar : MF} :
    s.Valid → OkTag s k → Bud s (tag s k).ell Lstar → Silenced s k Lstar →
    ∃ R, Ray s (tag s k).ell Lstar R ∧ Soloist s k Lstar R

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
