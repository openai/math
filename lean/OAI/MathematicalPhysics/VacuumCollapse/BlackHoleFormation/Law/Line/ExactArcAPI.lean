module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.LawExactLine
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourceCarrier

/-!
# Two clocks at the threshold; curvature at the crossing

Deterministic conclusions on a single measuring line. See `Paired` and `Transit`.
The premise about the emitter (`Carrier.Good`) packages properties of the emitters;
in particular both conclusions apply throughout the timelike arc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Line

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open Filter Set Real
open scoped Topology

variable (l : Line) (x : Carrier)

/-- Set of cluster points of `P_d/d` for this segment. -/
def Exponents : Set ℝ := {r | MapClusterPt r atTop (fun d => l.peak d / d)}

/-- Mark on this emitter (a proper time). -/
def mark : Option Bool → ℝ → ℝ := x.mark l.g

/-- The calendar matches marks to infalling-clock readings. -/
abbrev Calendar := Option Bool → (l.s 0).Clock → sph 2 → ℝ → ℝ

/-- Elapsed times between levels. Uniform in
Y sufficiently large, all Z above ΛY, choice of reading, sky direction
and infalling clock (in the patch). -/
def Elapsed (threshold : V 4 → ℝ) (p : l.Patch) (cal : l.Calendar) (Λ : ℝ) : Prop :=
  ∃ C, ∀ᶠ Y in atTop, ∀ σ, ∀ Z ≥ Λ * Y,
    Accurate C (l.mark x σ Z - l.mark x σ Y) (log Y / l.γ) ∧
    ∀ w ∈ p.set, ∀ n,
      Accurate C (cal σ w n Z - cal σ w n Y) (l.B ⌊log Y / (4 * l.L)⌋₊) ∧
      Accurate C (cal σ w n Z - cal σ w n Y)
        (-log (threshold (x.base (l.mark x σ Y))))

/-- "Paired clocks" (§20), with `cal` relative to crossing time.
Here `threshold`, `T`, `p` are the same threshold, lateness bound, patch used in
the exact-threshold and clock calibration statements.
`σ = none`: absolute; `σ = some b`: positive/negative. -/
structure Paired (threshold : V 4 → ℝ) (T : ℝ) (p : l.Patch)
    (cal : l.Calendar) (Λ : ℝ) : Prop where
  /-- Any fixed later starting emission works too since marks converge to the future endpoint. -/
  mark_end (σ) : Tendsto (l.mark x σ) atTop (𝓝[<] 0)
  procedure : ∀ᶠ Y in atTop, ∀ σ,
    IsLeast {t ∈ Ioo x.a 0 | polarity σ (x.k l.g t) = Y} (l.mark x σ Y) ∧
    x.base (l.mark x σ Y) ∈ late T ∧
    ∀ w ∈ p.set, ∀ n t,
      ((l.s 0).Matches w (l.place 0 (x.base (l.mark x σ Y))) n t ↔
        t = p.τ w + cal σ w n Y)
  /-- Matches are before crossing and approach the crossing time
  (indeed B grows linearly up to constants). -/
  approach : ∃ C, ∀ᶠ Y in atTop, ∀ σ, ∀ w ∈ p.set, ∀ n,
    Accurate C (-cal σ w n Y) (l.B ⌊log Y / (4 * l.L)⌋₊)
  /-- A single `Λ` suffices, including throughout this patch. -/
  gap : 1 < Λ
  elapsed : l.Elapsed x threshold p cal Λ

/-- Feeding the paired elapsed times into the laws. `Z Y` is level Y'.
See also `Paired.squared` (VI.B). -/
def BothScales (p : l.Patch) (cal : l.Calendar) (Z : ℝ → ℝ) : Prop :=
  ∀ σ, MarkScale l.γ (fun Y => l.mark x σ (Z Y) - l.mark x σ Y) ∧
  ∀ w ∈ p.set, ∀ n,
    ClockScale (4 * l.L) l.B (fun Y => cal σ w n (Z Y) - cal σ w n Y)

namespace Paired

variable {l x} {θ : V 4 → ℝ} {T Λ : ℝ} {p : l.Patch} {cal : l.Calendar}

lemma scales (h : l.Paired x θ T p cal Λ) {Z : ℝ → ℝ} (hz : ∀ᶠ Y in atTop, Λ * Y ≤ Z Y) :
    l.BothScales x p cal Z :=
  let ⟨C, a⟩ := h.elapsed
  fun σ =>
    ⟨⟨C, (a.and hz).mono fun _ b => (b.1 σ _ b.2).1⟩, fun w hw n =>
      ⟨C, (a.and hz).mono fun _ b => ((b.1 σ _ b.2).2 w hw n).1⟩⟩

lemma squared (h : l.Paired x θ T p cal Λ) : l.BothScales x p cal (fun Y => Y ^ 2) := by
  apply h.scales
  filter_upwards [eventually_ge_atTop Λ] with Y hy
  rw [sq]
  exact mul_le_mul_of_nonneg_right hy (zero_le_one.trans (h.gap.le.trans hy))

end Paired

def signedLog (k : ℝ) : ℝ := if k < 0 then -log (1 + |k|) else log (1 + |k|)

def visiblePeaks (h : ℝ) : Set ℝ :=
  (fun p => 1 + |(l.s h).g.kretsch p|) '' (l.s h).sky.visible

def Crosses (h t₀ : ℝ) : Prop :=
  t₀ ∈ Ioo x.a 0 ∧
  ∀ t ∈ Ioo x.a 0,
    (l.place h (x.base t) ∈ (l.s h).sky.visible ↔ t < t₀) ∧
    (l.place h (x.base t) ∈ (l.s h).sky.horizon (l.s h).R ↔ t = t₀)

/-- Sweeping across the horizon, also estimating visible peak via two crossings.
The sweep uses endpoints d, d+A (so d gives the stronger pulse here).
c d is the crossing timestamp, −c d the remaining time at crossing. -/
structure Sweep (c : ℝ → ℝ) (A C d : ℝ) : Prop where
  earlier : 2 * (-c (d+A)) ≤ -c d
  /-- A full period even in the intervening open stretch -/
  period : l.c.decay * l.c.T < log (-c d) - log (-c (d+A))
  stable : ∀ d' ∈ Icc d (d+A), |l.peak d' - l.peak d| ≤ C
  remaining : Accurate C (-c d) (l.peak d / l.γ)
  elapsed : Accurate C (c (d+A) - c d) (l.peak (d+A) / l.γ)
  /-- Whole range at the crossing, also in that open stretch -/
  covers : ∀ K : ℝ, |K| ≤ exp (l.peak d) →
    ∃ d' ∈ Ioo d (d+A), c d' ∈ Ioo (c d) (c (d+A)) ∧ x.k l.g (c d') = K

/-- Curvature at the crossing (§30). -/
structure Transit (c : ℝ → ℝ) : Prop where
  contact : ∀ t ∈ Ioo x.a 0, l.place 0 (x.base t) ∈ (l.s 0).sky.visible
  crossing : ∀ᶠ d in atTop, l.Crosses x (exp (-d)) (c d)
  late : Tendsto c atTop (𝓝[<] 0)
  growth : Tendsto l.peak atTop atTop
  sup_peak : ∀ᶠ d in atTop, IsLUB (l.visiblePeaks (exp (-d))) (exp (l.peak d))
  sweep : ∃ A > 0, ∃ C, ∀ᶠ d in atTop, l.Sweep x c A C d
  joint (r q : ℝ) :
    MapClusterPt (r,q) atTop (fun d => (l.peak d / d, signedLog (x.k l.g (c d)) / d)) ↔
      r ∈ l.Exponents ∧ |q| ≤ r

/-- Conclusions on every timelike emitter of the arc (in fact on every
carrier with the profile properties). -/
def Arises (h₀ T : ℝ) (threshold : V 4 → ℝ) (p : l.Patch) : Prop :=
  ∀ x : Carrier, x.Good l.g l.ρ l.c.T l.c.decay true →
    -- Readings on the common metric of the isometric embeddings are physical readings
    (∀ h ∈ Icc 0 h₀, ∀ t ∈ Ioo x.a 0, (l.s h).g.kretsch (l.place h (x.base t)) = x.k l.g t) ∧
    (∃ cal Λ, l.Paired x threshold T p cal Λ) ∧
    (∃ c, l.Transit x c)

class ArcAPI : Prop where
  arises {l : Line} {h₀ T} {threshold} {p : l.Patch} :
    l.Regular → l.Exact h₀ T threshold → p.Valid → l.Arises h₀ T threshold p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Line
