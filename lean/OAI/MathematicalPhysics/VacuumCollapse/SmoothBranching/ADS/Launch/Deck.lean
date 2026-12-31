module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastFleet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Spark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Arena
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Launch families

Reversal missions (`Fleet`), with hypotheses for each mission and a
comprehensiveness requirement over missions. Compare the launch theorem
and launch families (ADS, cap exit and Y degree), also ADg of SB.
Conventions at launch as in `Launch.Spark`, in particular the short
launch slab `deck` (in the macroscopic chart; clock toward physical past).

* `Motives`: the linear knob perturbations, for unstable-mode and
  charge control.
* `Flotilla`: original reference launches (before putting on knobs).
* `Decks`: launch families; one per mission, including a path starting
  in a smoother regime and allowing knob perturbations.
* `DeckBase`: the launches are genuine and continuous in the knobs.
* `DeckPrice`: sizes, including smooth regime.
* `DeckEnd`: agreement near the pulse despite knob changes; at zero
  knob agreement on the wall with a common reference. At end of path.
* `DeckRef`: on the flagship the original launches are recovered exactly
  for zero knob (and the density even with knobs).
* `DeckAD`: the other missions suffice to handle any launch pulse with
  the specified exterior, updating it in sync with launch knobs.

These contracts serve in the reversal with further specific facts on
knob calibration, flagship density, etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Filter Years Canvas Align
open scoped ContDiff Real Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable [Dial]

/-- Amplitudes: unstable-mode and compact-charge knobs. -/
abbrev Axle := Dial.V × EuclideanSpace ℝ (Fin 4)

/-- Localized waves as compact metric perturbations.
These are on empty space, **not** satisfying linearized equations on
the actual exterior. -/
class Motives where
  light [UIdx] : Axle → V 4 → Mat 4 4

export Motives (light)

/-- Reference pulse family indexed by the probe. -/
class Flotilla where
  flagshipZ [UIdx] : Dial.V → V 4 → Mat 4 4

export Flotilla (flagshipZ)

/-- The launch metrics. -/
class Decks [Fleet] where
  launch [Voyage] [UIdx] : Control → V 4 → Mat 4 4

export Decks (launch)

/-- Control with perturbations turned off (path and probe untouched). -/
def dry (q : Control) : Control := (q.1, 0, q.2.2.1, 0)

theorem dry_mem {q : Control} (hq : q ∈ controlSet) : dry q ∈ controlSet := by
  have hk := hq.2
  refine ⟨hq.1, ?_⟩
  simp only [dry, Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hk ⊢
  exact ⟨by simp, hk.2.1, by simp, by simp⟩

variable [Request] [Design]

section
variable [Moment]

/-- Actual amplitudes. The final six extra coordinates, for boosting,
do not enter. -/
def amp (q : Control) : Axle := (m / M) • (q.2.1, q.2.2.2.1)

theorem amp_dry (q : Control) : amp (dry q) = 0 := smul_zero _

theorem amp_eq_zero {q : Control} :
    amp q = 0 ↔ q.2.1 = 0 ∧ q.2.2.2.1 = 0 := by
  rw [amp, smul_eq_zero, or_iff_right (div_pos m_pos M_pos).ne', Prod.ext_iff]
  rfl

theorem amp_bound {q : Control} (hq : q ∈ controlSet) : ‖amp q‖ ≤ m / M := by
  have h := (div_pos m_pos M_pos).le
  rw [amp, norm_smul, Real.norm_of_nonneg h]
  refine mul_le_of_le_one_right h ?_
  have hk := hq.2
  simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hk ⊢
  exact ⟨hk.1, hk.2.2.1⟩

theorem amp_continuous : Continuous amp := by
  unfold amp; fun_prop

/-- Region for localized waves, both directions of time. -/
def lightRegion : Set (V 4) :=
  {p | |p 0| ≤ 100 * r0 ∧ rad (sp p) ≤ π / 2}

/-- Permitted error scale after subtracting the linear perturbation. -/
def slack (q : Control) : ℝ :=
  m + M ^ (0.1 : ℝ) * ‖amp q‖

end

variable [Scene]

/-- Basic regularity, support and price (equations and
calibration handled separately). -/
class LightBase [Motives] : Prop where
  add : Ev (∀ a b, light (a + b) = light a + light b)
  smul : Ev (∀ (s : ℝ) a, light (s • a) = s • light a)
  smooth : Ev (∀ a, ∀ p ∈ lightRegion, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (light a) q)
  inner : Ev (∀ a, ∀ p ∈ lightRegion, rad (sp p) ≤ 10 ^ 4 * r0 → light a =ᶠ[𝓝 p] 0)
  price {p : Hy (V 4)} (a : Hy Axle) :
    Ev (p ∈ lightRegion) → AllJetAt b0 ‖a‖ (light a) p

/-- Reference sparks. -/
class FlotillaBase [Arenas] [Flotilla] : Prop where
  spark {v : Hy Dial.V} : Ev (‖v‖ ≤ 1) → Spark arena.cap arena.fill (flagshipZ v)
  tends : Ev (∀ v : Dial.V, ‖v‖ ≤ 1 → ∀ p ∈ sparkSlab,
    TendsCAt ∞ (𝓝[Metric.closedBall 0 1] v) flagshipZ (flagshipZ v) p)

variable [Fleet] [Decks]

class DeckBase : Prop where
  valid [Voyage] : Ev (∀ q ∈ controlSet, ∀ p ∈ deck, Valid 1 ∞ (launch q) p)
  normalized [Voyage] : Ev (∀ q ∈ controlSet, ∀ p ∈ deck, Normalized (launch q) p)
  tends [Voyage] : Ev (∀ q ∈ controlSet, ∀ p ∈ deck,
    TendsCAt ∞ (𝓝[controlSet] q) launch (launch q) p)

variable [Arenas]

/-- Errors are conormal, with sharper bounds in the pulse strip; in
the smoother regime the estimates are ordinary. -/
class DeckPrice [Motives] : Prop where
  price [Voyage] {q : Hy Control} {p : Hy (V 4)} :
    Ev (q ∈ controlSet ∧ p ∈ deck) →
      Con b1 (slack q) (launch q - arena.fill - light (amp q)) p
  smooth [Voyage] {q : Hy Control} {p : Hy (V 4)} :
    Ev (q ∈ controlSet ∧ p ∈ deck ∧ q.1 ≤ 0.6) →
      AllJetAt b1 (slack q) (launch q - arena.fill - light (amp q)) p
  strip [Voyage] {q : Hy Control} {p : Hy (V 4)} :
    Ev (q ∈ controlSet ∧ p ∈ deck ∧ |u p| ≤ r1 ^ 2) →
      Con b1 m (launch q - arena.fill) p
  strip_smooth [Voyage] {q : Hy Control} {p : Hy (V 4)} :
    Ev (q ∈ controlSet ∧ p ∈ deck ∧ |u p| ≤ r1 ^ 2 ∧ q.1 ≤ 0.6) →
      AllJetAt b1 m (launch q - arena.fill) p

/-- End of deformation; useful for computing charges. -/
class DeckEnd : Prop where
  wall [Voyage] : Ev (∀ q ∈ controlSet, q.1 = 1 → amp q = 0 →
    ∀ p ∈ deck, rad (sp p) = π / 2 → launch q =ᶠ[𝓝 p] arena.cap)
  inner [Voyage] : Ev (∀ q ∈ controlSet, q.1 = 1 →
    ∀ p ∈ deck, rad (sp p) ≤ 100 * r0 → launch q =ᶠ[𝓝 p] launch (dry q))

/-- Flagship matching. -/
class DeckRef [Flotilla] : Prop where
  match_pulse [Voyage] : target = flagship → Ev (∀ q ∈ controlSet, q.1 = 1 → amp q = 0 →
    launch q = flagshipZ q.2.2.1)
  density [Voyage] : target = flagship → Ev (∀ q ∈ controlSet, q.1 = 1 →
    ∀ s : ℝ, |s - r0| ≤ 100 * r2 → ∀ θ : V 3, rad θ = 1 →
      launchDensity (launch q) arena.fill s θ =
        launchDensity (flagshipZ q.2.2.1) arena.fill s θ)

/-- For any spark with the AD exterior, a non-flagship mission
that can produce the corresponding launches at the end of the path.
At that endpoint we get actual updates extending in both time
directions. -/
class DeckAD : Prop where
  ad {z : Hy (V 4 → Mat 4 4)} :
    Spark arena.seed arena.fill z → ∃ _ : Voyage, target ≠ flagship ∧
      ∀ q : Hy Control, Ev (q ∈ controlSet ∧ q.1 = 1) →
        ∃ y : Hy (V 4 → Mat 4 4), EqualClose arena.seed y ∧ Ev (launch q = overcoat y z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch
