module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Lexicon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.TrainerTraining

/-!
# Resetting the Gaussian data

Stationary vacuum response to a choice of linear MID readings (the
badge, in Darboux variables). Nonlinear counterpart to
`Soft.ResetFacts`. See ADS J, especially “Stationary data and the
neutral equations”.

* Use the unscaled sleeve coordinates. A response field `h` is a
  perturbation of the pilot `G`; we record it as an `MF`, with
  real version `Reset.real h`.
* Response on a wide sleeve (`full`) is indexed by a price width
  describing the allowed frequencies in the pilot and data. It is
  unambiguous in the sense of compatibility on overlaps.
* We also supply a short version (`brief`) clipped at a fixed width
  independent of pilot changes.
* `ResetTheory` gives badge correctness, hot vacuum, and quantitative
  control through differences (including mixed differences across
  pilots). It also gives the local polishing theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open Soft (Ribbon core Awake AwakeData badge)
open scoped FastAdd

variable [Request] [Design] [Forecast]

class ResetKit where
  full [Zoom] (s : Stage) (G : Rest) (w : ℝ) (v : Ribbon) : MF
  brief [Zoom] (s : Stage) (G : Rest) (v : Ribbon) : MF

namespace Reset

variable [Zoom]

def real (h : MF) : Metric :=
  fun y => (h y).map KC.re

abbrev tiny (s : Stage) := s.fy s.cost
abbrev toll (s : Stage) := s.fy (s.v 40)
abbrev fee (s : Stage) := s.ny (s.v 230.37)
abbrev ceiling (s : Stage) := s.fy (s.v 242)⁻¹
abbrev span (s : Stage) := 1000 * ceiling s

/-- Input data for reset. -/
structure Legal (s : Stage) (G : Rest) (w : ℝ) (v : Ribbon) : Prop where
  trains : s.Trains G w
  pos : 0 < w
  width : w ≤ 100 * ceiling s
  data : AwakeData s w v
  price : Price (tiny s) v

/-- Reset output with normal width `z`. -/
structure Response (s : Stage) (G : Rest) (w z : ℝ) (v : Ribbon) (h : MF) : Prop where
  awake : Awake w z h
  normal : NormalF h
  badge : badge s G h = v
  price : Price (tiny s - toll s) h
  uniform : UniformZ z (real h)
  vacuum : ∀ y ∈ sleeve z, EE.Spot.ricci (G.g + real h) y = G.lam • (G.g y + real h y)

/-- Price after fixed loss; `h, k` are expressions in
the full and brief reset, respectively. -/
structure Bound (s : Stage) (w p : ℝ) (h k : MF) : Prop where
  full : ∀ y ∈ sleeve (2 * w), Price (p - toll s) (h y)
  brief : Price (p - toll s) k

end Reset

open ResetKit Reset

class ResetTheory [ResetKit] : Prop where
  full_spec [Zoom] {s : Stage} {G w v} :
    Legal s G w v → Response s G w (2 * w) v (full s G w v)

  brief_spec [Zoom] {s : Stage} {G w v} :
    Legal s G w v → Response s G w (span s) v (brief s G v)

  brief_eq [Zoom] {s : Stage} {G w v} :
    Legal s G w v → Set.EqOn (brief s G v) (full s G w v) (sleeve (span s))

  short [Zoom] {s : Stage} {G w v} :
    Legal s G w v → Short (brief s G v)

  zero [Zoom] {s : Stage} {G w} :
    Legal s G w 0 →
    Set.EqOn (full s G w 0) 0 (sleeve (2 * w)) ∧ brief s G 0 = 0

  diff [Zoom] {s : Stage} {G w v u w'} {p : ℝ} :
    Legal s G w v → Legal s G w' u →
    Price p (v - u) →
    Reset.Bound s (max w w') p
      (full s G w v - full s G w' u) (brief s G v - brief s G u)

  cheap [Zoom] {s : Stage} {G w v u w'} {p : ℝ} :
    Legal s G w v → Legal s G w' u →
    Price p (v - u) →
    ∀ y ∈ core s, Price (p - fee s) (penF s.α (brief s G v - brief s G u) y)

  mixed [Zoom] {s : Stage} {G w v u G' w' v' u'} {p δ q : ℝ} :
    Legal s G w v → Legal s G w u →
    Legal s G' w' v' → Legal s G' w' u' →
    tiny s / 2 ≤ δ → G.Close G' δ →
    Price δ (u - u') →
    Price p (v - u) → Price p (v' - u') →
    Price q (v - u - (v' - u')) →
    q ≤ p + δ →
    Reset.Bound s (max w w') q
      (full s G w v - full s G w u - (full s G' w' v' - full s G' w' u'))
      (brief s G v - brief s G u - (brief s G' v' - brief s G' u'))

  polish [Zoom] {s : Stage} {G : Rest} {w z p : ℝ} {h : Metric} :
    s.Trains G w →
    0 < w → w ≤ s.fy s.geom → w < z → z ≤ s.bandN →
    SymF h → Still h → revF h = h → UniformZ w h →
    Price (tiny s) (h - G.g) →
    (∀ y ∈ sleeve z, Price p (EE.Spot.ricci h y - G.lam • h y)) →
    ∃ g : Metric, SymF g ∧ Still g ∧ revF g = g ∧ UniformZ z g ∧
      ∀ y ∈ sleeve z, EE.Spot.ricci g y = G.lam • g y ∧
        Price (p - toll s) (g y - h y)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
