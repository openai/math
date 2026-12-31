module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIBlocks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIMosaic

/-!
# Geometry at an event

Consequences of the tiling by shells. We also collect some elementary
estimates here for the smoothed sign.

* `Site`: shape and weight estimates. These work also at overflow
  frequency. In particular, the signed weight only costs a power
  of `N^thicken * (kR)` for its Lipschitz norm in shell units.
* Estimates relative to the local frequency (`Playing`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra RM Years Action
open scoped ContDiff

variable [Request] [Design]

section

variable [Moment]

structure SignRules (C k : ℝ) : Prop where
  wall : 0 < hWall k ∧ hWall k ≤ 0.01
  smooth : Cm ESU ∞ (smoothSign k)
  le (x) : |smoothSign k x| ≤ 1
  lip (x y) : |smoothSign k x - smoothSign k y| ≤ C / hWall k * |ESU.z x - ESU.z y|
  outer {x} : hWall k ≤ |ESU.z x| → smoothSign k x = sideSign x
  inner {x} : |ESU.z x| ≤ hWall k / 2 → smoothSign k x = 0
  mirror (x) : smoothSign k (ESU.mirror x) = -(smoothSign k x)
  per : Per (smoothSign k)
  deriv_bound {q : ℝ → ESU} {t : ℝ} (h : DifferentiableAt ℝ (ESU.z ∘ q) t) :
    DifferentiableAt ℝ (smoothSign k ∘ q) t ∧
    |deriv (smoothSign k ∘ q) t| ≤ C / hWall k * |deriv (ESU.z ∘ q) t| ∧
    (hWall k < |ESU.z (q t)| → deriv (smoothSign k ∘ q) t = 0)

def Event.fuse (e : Event) : ℝ :=
  N ^ (Dwall * thicken) * (e.k * e.tile.R) ^ Dwall

structure Site (C : ℝ) (e : Event) : Prop extends Tile.Shape e.tile e.k where
  one : 1 ≤ e.k
  gear : 1 ≤ e.tile.G
  short : N ≤ e.tile.G * e.tile.R
  freq : 1 ≤ e.k * e.tile.R
  bump : Cm ESU ∞ e.tile.bump
  bump_lip (x y) : |e.tile.bump x - e.tile.bump y| ≤ C / e.tile.R * cdist x y
  place : Leak.width e.center ≤ 4 * e.tile.R
  turn (x y) : cdist (e.turn x) (e.turn y) = cdist x y
  per [Horizon] : Per e.weight
  range [Horizon] (x) : 0 ≤ e.weight x ∧ e.weight x ≤ 1
  smooth [Horizon] : Cm ESU ∞ e.weight
  support [Horizon] {x} : e.weight x ≠ 0 → cdist x e.center ≤ 0.000001 * e.tile.R
  lip [Horizon] (x y) : |e.weight x - e.weight y| ≤ C / e.tile.R * cdist x y
  sign : SignRules C e.k
  fuse : 1 ≤ e.fuse
  small {x} (h : e.tile.R ≤ 0.01) (hd : cdist x e.center ≤ 0.001) :
    0.4 ≤ ESU.z (e.turn x) ∧ smoothSign e.k (e.turn x) = 1
  signed_lip [Horizon] (x y) :
    |e.weight x * smoothSign e.k x - e.weight y * smoothSign e.k y| ≤
      C * e.fuse / e.tile.R * cdist x y

end

variable [Scene] [Mosaic]

theorem mem_events [UIdx] (e : Event) :
    e ∈ events ↔ e.k ∈ dyads ∧ e.tile ∈ tiles e.k := by
  classical
  cases e
  simp [events]

variable [Pace]

class SiteAPI : Prop where
  sites : ∃ C : ℝ, 1 ≤ C ∧
    Ev ((∀ k : ℝ, 1 ≤ k → SignRules C k) ∧
      (∀ e : Event, 1 ≤ e.k → e.tile ∈ tiles e.k → Site C e) ∧
      (∀ e ∈ events, 1 ≤ e.k))
  card : ↑events.card ≲[faint] 1

  gear [Span] [GoodSpan] {i : HPane} {e : Hy Event} (h : Playing i e) :
    Ev (P (mark i) / 16 ≤ e.tile.G ∧ e.tile.G ≤ 16 * P (mark i))
  site [Span] {i : HPane} {e : Hy Event} (h : Playing i e) :
    ∃ C : ℝ, 1 ≤ C ∧ Ev (Site C e)
  visit [Span] [GoodSpan] {i : HPane} {e : Hy Event} (h : Playing i e) :
    Visit i ⟨e.center, e.tile.R⟩

namespace Playing
export SiteAPI (gear site visit)
end Playing

theorem exists_site [SiteAPI] {e : Hy Event} (he : Ev (e ∈ events)) :
    ∃ C : ℝ, 1 ≤ C ∧ Ev (Site C e) := by
  obtain ⟨C, hC, h⟩ := SiteAPI.sites
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, he] with _ hh he
  exact hh.2.1 _ (hh.2.2 _ he) ((mem_events _).mp he).2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
