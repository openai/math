module

public import OAI.NumberTheory.Langlands.BTProb.Prob
public import OAI.NumberTheory.Langlands.BTIntervalCompleteness
public import OAI.NumberTheory.Langlands.CAT0ResidualMetric
public import OAI.NumberTheory.Langlands.EN.CapDefs
public import OAI.NumberTheory.Langlands.EN.ReadingDefs
public import Mathlib.Probability.Distributions.Gaussian.Real
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Projecting one label to a passive BT space

We give small, ultralimit-friendly
axes to the passive lift needed in P7 W/E and Period.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab ProbabilityTheory

variable {K : LabelKit}

/-- The viewpoint of a passive BT space on one entropy geometry label.
Distances are in common units, though possibly with a loss ("ghosts").
See `Screen.Guard`. -/
structure Screen (G : Geo K) (A : Lab K) (X : BTProb) where
  view : State G A → X
  zero : view 0 = 0
  hasResidual : HasResidual view

namespace Screen

variable {G : Geo K} {A : Lab K} {X : BTProb}

section
variable (s : Screen G A X)

/-- View another label via a bijective recoding. -/
def pull {B : Lab K} (e : Gate B A) : Screen G B X where
  view x := s.view (push e x)
  zero := by rw [push_zero, s.zero]
  hasResidual := by
    constructor
    · intro x y
      simpa using s.hasResidual.dist_le (push e x) (push e y)
    · intro x y z
      simpa [residual] using s.hasResidual.triangle (push e x) (push e y) (push e z)

/-- No norm loss from viewing. -/
def Tight (x : State G A) : Prop :=
  dist (s.view x) 0 = dist x 0

/-- Tight with centered Gaussian law of displacement. -/
structure Normal (x : State G A) : Prop where
  tight : s.Tight x
  gaussian : Langlands.displacement 0 (s.view x) = gaussianReal 0 (dist x 0 ^ 2).toNNReal

/-- Tailed loss at strike t: root-sum-square of residual distance
and BT tail distance. -/
def loss (x : State G A) (t : ℝ) : ℝ :=
  √(residual s.view x 0 ^ 2 + tail₂ (s.view x) 0 t ^ 2)

/-- Gate action on the screen. -/
structure Keys where
  act : Gate A A → X → X
  refl (x) : act (.refl _) x = x
  trans (e f x) : act (e.trans f) x = act f (act e x)
  view (e x) : s.view (push e x) = act e (s.view x)
  zero (e) : act e 0 = 0
  mono (e) : Monotone (act e)
  map_shift (e x t) : act e (shift x t) = shift (act e x) t
  map_rk (e x) : rk (act e x) = rk x

end

/-- The screen preserves anchors with Gaussian displacement, and has a
quantitative loss bound in terms of how closely a point is capped.
In particular all emitters are tight. Crucially the condition can be
pushed through ultralimits. -/
structure Guard (B : ALab K) (s : Screen G B.lab X) : Prop where
  anchor_normal (t : ℝ) : s.Normal (anchor G _ t)
  bound (x : State G B.lab) (l h : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    s.loss x (6 * t) ≤
      6 * (disp B (.id _) x (anchor G _ l) + disp B (.id _) (anchor G _ h) x +
        s.loss (anchor G _ l) t + s.loss (anchor G _ h) t)

/-- The screen preserves piece-readings with Gaussian displacement,
and guards any additive recoding. -/
structure Solid (s : Screen G A X) : Prop where
  normal {B : Lab K} (p : Piece A B) (t : ℝ) : s.Normal (readLine G p t)
  guard (B : ALab K) (e : Gate B.lab A) : (s.pull e).Guard B

end Screen

end OAI.NumberTheory.Langlands.EN
