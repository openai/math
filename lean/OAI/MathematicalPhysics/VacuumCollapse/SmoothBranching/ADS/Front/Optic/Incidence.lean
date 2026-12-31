module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRound

/-!
# Incidence contraction for early rays

Contract: compare ADS and the crossing test of X.
If we localize to a short time interval and look at relevant rays
that ever enter a narrow tube there, the angular area of their labels
is small. We use a version with smooth cutoff for testing packet
energy.

Relevance + tube meeting need not be simultaneous. The restriction
`ground` to base scales ensures we are separated from the marked
events unless we are working on a tiny spatial scale. This is
important: on a much larger scale, mixing with incidences around
a marked event could cost the full area.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Years

def slot (c : ESU) (R : ℝ) : Set ℝ :=
  {t | |t - c.1| ≤ 0.001 * R}

variable [Request] [Design]

/-- Local parameters for tube incidence.

As in other optical estimates the early window uses line time.
No regularity requirement on the test path.
-/
structure Ward [Moment] [Tempo] (c : ESU) (R δ : ℝ) (q : ℝ → S3) : Prop where
  radius : 0 < R ∧ R ≤ 1
  low : A ≤ nu * R
  width : |Real.sin c.1| + ‖S3.xyz c.2‖ ≤ 8 * R
  ground : R ≤ nu * A ∨ 0.08 * R ≤ |Real.sin c.1| + ‖S3.xyz c.2‖
  day : ∀ t ∈ slot c R, Day t
  onset : rho ≤ c.1 + R
  speed : ∀ t ∈ slot c R, ∀ t' ∈ slot c R, rad ((q t).1 - (q t').1) ≤
    (if R ≤ N⁻¹ then 1 else 100) * |t - t'| + R * N ^ (-δ)

variable [Scene] [Pace] [WGeo.Yard]

/-- Label condition: relevant, and hitting the tube.

Here distances to the center and the path are taken with the
ambient sup norm. The speed condition itself used `rad`.
-/
structure Hit [UIdx] (c : ESU) (R δ : ℝ) (q : ℝ → S3) (a : Bool) (n : V 3) : Prop where
  unit : rad n = 1
  relevant : ∃ t ∈ slot c R, dist (off a n t).1 c.2 ≤ 0.01 * R
  meeting : ∃ t ∈ slot c R, dist (off a n t).1 (q t) ≤ 2 * (R * N ^ (-δ))

class Incidence : Prop where
  cutoff (δ : ℝ) (lo : 10 ^ 9 * tau ≤ δ) (hi : δ ≤ 0.01)
    (c : Hy ESU) (R : Hy ℝ) (q : Hy (ℝ → S3)) (h : Ev (Ward c R δ q)) :
    ∃ f : Hy (Bool → V 3 → ℝ),
      Spice (4 * δ) f ∧
      Ev (∀ a n, |f a n| ≤ 1) ∧
      Ev (∀ a n, Hit c R δ q a n → f a n = 1) ∧
      Ev (∀ a, (roundArea 3).real (Function.support (f a)) ≤ N ^ (-δ / 1000))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic
