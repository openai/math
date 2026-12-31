module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Wet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Bits
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Gauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.CoreSun

/-!
# AV Peel: finite ticket to fly

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel

open scoped Gait.Echo.Low

open scoped NNReal
open Studio Light Gait Real

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Final-seat box, widths h by 1, via first place. -/
def seat (d : Desk K) (x y : ℕ) (h : ℝ) : ℕ →₀ Pole K :=
  d.sun x h - Finsupp.single y (coin K (firstPlace d.S) (d.width y - 1))

variable {J : Type} [Fintype J] (D : Cadre K) (dye : D.Pigment)

/-- Finite touch-down inputs, in ambient pulse-module language.

* Desk widths actually just need to be positive.
* θ adjusts the unit and has a lower bound. a is a multiplier influencing
  the final constant.
* y-side: cheap on every requested prefix.
* x-side: prefix agrees with target z, up to a possible y suffix if μ<1.
* z decomposes as a narrower pulse plus low tail.
-/
structure Boarding (d : Desk K) (x y n h : ℕ) (μ a θ : ℝ)
    (m : ℕ) [NeZero m] (gx gy z : J → D.M (Coef.pair m)) : Prop where
  same : d.b = D.b
  valid : d.Valid
  diff : x ≠ y
  depth : 1 ≤ h
  pos : 0 < μ
  small : μ ≤ 1
  pitch : √h * exp (n/4:ℝ) ≤ θ
  ySide (j) (k : ℕ) : 1 ≤ k → k ≤ (n+1)^30 →
    ∃ u ∈ dye.low m (d.sun y k) (a*θ*exp ((k:ℝ)^(1/1000:ℝ))), ∃ t : ℝ,
      gy j - u ∈ D.X (Coef.pair m) (d.sun y t - Finsupp.single y (ink K k))
  xSide (i) : ∃ head, (∃ t : ℝ,
      gx i - head ∈ D.X (Coef.pair m) (d.sun x t - Finsupp.single x (ink K h))) ∧
    (head = z i ∨ (μ < 1 ∧
      head - z i ∈ D.X (Coef.pair m) (d.sun x h - Finsupp.single y (ink K 1))))
  tail (i) : ∃ u ∈ dye.low m (seat d x y h) (a*θ / √h),
    z i - u ∈ D.X (Coef.pair m)
      (seat d x y h - Finsupp.single y (coin K (firstPlace d.S) (1-μ)))

/-- The estimate: uniformly in desk, modulus, frequency, depth, etc.;
charge by volume of the seat itself (depth × spectator multiplier).
Given tickets and pulse inputs, force a bound. -/
def Flight (R : Rates K) (L : ℕ) (a : ℝ) (C : ℝ) (J : Type) [Fintype J] : Prop :=
  ∀ {d : Desk K} {x y n h : ℕ} {μ θ : ℝ}
    {r : Echo.Radar K J} {e : Seam K} {m : ℕ} [NeZero m] {gx gy z},
    Boarding D dye d x y n h μ a θ m gx gy z →
    Wet r D dye d.v x y n h e m gx gy →
    r.R = R → Tickets r n h L μ e →
    ∀ {H : ℝ}, 0 ≤ H →
      D.E.Force (C*boxVol d.b (seat d x y h) * exp (-H))
        (fun t => ∀ i, t • (Echo.factor n • z i) ∈
          dye.low m (seat d x y h) (Echo.factor n * θ / √h * exp (C*(1+H)^2)))

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel
