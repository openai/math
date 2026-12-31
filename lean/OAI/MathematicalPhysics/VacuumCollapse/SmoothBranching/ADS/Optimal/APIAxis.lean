module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.APIBase

/-!
# Long smooth evolution — bootstrap

The central bootstrap and three inputs.

* `AxisAPI`: start from smoothly small history and candidate energy E.
  Can continue for a long time staying small. If a coercive estimate
  from E holds, even just at **one** slice selected after that
  continuation, then we have gone long enough.
* `TideAPI`: long-term a priori estimate for curvature, away from ends
  of the slab.
* `RepairAPI`: recover gauge-dependent variables.
* `UnrollAPI`: open-closed principle for the bootstrap bounds.

Here k and d are standard orders and all asymptotics are uniform
in the boxes or points specified.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Action CEFE Set MeasureTheory
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

open scoped NoPump

/-- Uniformly infinitesimal through k jets on the slab. -/
def TinyJets {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ)
    (a b : Hy ℝ) (v : Hy (ESU → F)) : Prop :=
  ∀ w : List (Fin 4), w.length ≤ k →
    ∀ p : Hy ESU, Ev (p ∈ iSlab (Icc a b)) → ‖Ederivs w v p‖ ≺ 1

variable [RM.Primitive]

structure Bud (s : Hy Script) : Prop where
  seed : Ev (Seed s)
  tiny (k : ℕ) : TinyJets k 0 400 s

structure Branch (θ : ℝ) (k : ℕ) (s : Hy Script) (E : Hy ℝ)
    (f : Hy Script) (T ε x : Hy ℝ) : Prop where
  through : Ev (Through s T f)
  tiny : TinyJets k 0 T (toRaw f - still)
  eps_pos : Ev (0 < (ε : ℝ))
  eps_tiny : ε ≺ 1
  x_big : 1 ≺ x
  fits : Ev (Fits 400 T x)
  price (w : List (Fin 4)) (hw : w.length ≤ k) (p : Hy ESU)
      (hp : Ev (p ∈ iSlab (box x))) :
    ‖Ederivs w (weyl (toRaw f)) p‖ ≲ ε ∧ ‖Ederivs w (conn (toRaw f)) p‖ ≲ ε
  duration :
    (slice x (weyl (toRaw f)) ^ 4 ≲ ε ^ 2 * (E + ε ^ 3)) →
      ((E : ℝ) ^ (-1 + θ) ≺ T ∧ ε ^ 3 ≺ E)

class AxisAPI : Prop where
  grow {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (k : ℕ)
      {s : Hy Script} (seed : Bud s)
      {E : Hy ℝ} (pos : Ev (0 < (E : ℝ))) (tiny : E ≺ 1) :
    ∃ (f : Hy Script) (T ε x : Hy ℝ), Branch θ k s E f T ε x

/-! ## Long-term estimate -/

/-- Key property afforded by gauges. -/
def Turns (d : ℕ) (ε a b : Hy ℝ) (g : Hy Reel) : Prop :=
  ∀ t : Hy ℝ, Ev (Fits (a+100) (b-100) t) →
    (∀ s : Hy ℝ, Ev (Fits (t-50) (t+50) s) → cost (d-1) s (Δweyl g) ≲ ε^2) →
    cost d t (Δconn g) ≲ ε^2

class TideAPI : Prop where
  long {d : ℕ} (hd : 1000 ≤ d) {ε a b : Hy ℝ} {g : Hy Reel}
      (pos : Ev (0 < (ε : ℝ))) (tiny : ε ≺ 1)
      (wide : Ev ((a : ℝ) + 30000 ≤ b))
      (length : (b - a) * ε^2 ≺ 1)
      (live : Ev (Live a b g)) (cool : Cool d ε a b g)
      (turn : Turns d ε a b g)
      (left : ∀ t : Hy ℝ, Ev (Fits a (a + 10000) t) → cost d t (weyl g) ≺ ε)
      (t : Hy ℝ) (fit : Ev (Fits (a + 10000) (b - 10000) t)) :
    cost d t (weyl g) ≺ ε

/-! ## Gauge recovery -/

class RepairAPI : Prop where
  improve {d : ℕ} (hd : 1000 ≤ d) {t T r : Hy ℝ} {f : Hy Script}
      (pos : Ev (0 < (r : ℝ))) (tiny : r ≺ 1)
      (solo : Ev (Solo T f))
      (fit : Ev (Fits 200 T t))
      (curve : ∀ s : Hy ℝ, Ev (Fits (t-100) (t+1) s) → core d s f ≺ r)
      (bound : ∀ s : Hy ℝ, Ev (Fits (t-100) (t+1) s) → silk d s f ≲ r) :
    silk d t f ≺ r
  turns {d : ℕ} (hd : 1000 ≤ d) {ε a b : Hy ℝ} {f : Hy Script}
      (pos : Ev (0 < (ε : ℝ))) (tiny : ε ≺ 1)
      (start : Ev (10 ≤ (a : ℝ))) (solo : Ev (Solo b f))
      (bound : ∀ t : Hy ℝ, Ev (Fits a b t) → silk d t f ≲ ε)
      (cool : Cool d ε a b (toRaw f)) :
    Turns d ε a b (toRaw f)

/-! ## Bootstrap criterion -/

/-- Envelope to allow for initial transient. -/
def envelope (ε β t : ℝ) : ℝ := ε + β * Real.exp (-t)

structure Bounded (d : ℕ) (ε β c t : ℝ) (f : Script) : Prop where
  curvature (u : ℝ) : Fits 10 t u → core d u f ≤ c * ε
  history (u : ℝ) : Fits 0 t u → silk d u f ≤ c * envelope ε β u

class UnrollAPI : Prop where
  criterion : ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∃ r : ℝ, 0 < r ∧
    ∀ {ε β T : ℝ} {s : Script},
      ε ∈ Ioo 0 r → β ∈ Ioo 0 r → 400 ≤ T → Seed s →
      Bounded d ε β 1 400 s →
      (∀ t ≤ T, ∀ f, Through s t f → Bounded d ε β 1 t f →
        Bounded d ε β (1/2) t f) →
      ∃ f, Through s T f ∧ Bounded d ε β 1 T f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal
