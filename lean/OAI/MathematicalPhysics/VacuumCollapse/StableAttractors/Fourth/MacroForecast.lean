module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Margin.MacroMargin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroWeather
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Deck.MacroPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysScene
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.ThirdKitRulings
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTape

/-!
# Certificate of good macro geometry

Bundles a number of the installation hypotheses used up to ERun; in particular,
a deterministic family of optical decks at all centers with margin. Not including
the more global geometry (e.g. for fan turns) or more detailed installation properties
(e.g. to unpack at registered decks).

This is the concrete definition behind `Scope`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K)

/-- Internal supply of dummy and crossing decks. -/
structure Atlas where
  plain : X 4 → X 3 → Deck
  cross : Ruling → ℝ → Deck

variable [Epoch]

/-- A stage over times near s along ruling l, tracking the ruling line
on its central optical axis. -/
structure Situated (R : Region) (δ : ℋ ℝ) (S : Scale) (l : ℋ Ruling) (s : ℋ ℝ)
    (d : ℋ Deck) : Prop where
  stage : Deck.Stage R δ S false d
  around : Ev (Set.Icc (s - S.val⁻¹) (s + S.val⁻¹) ⊆ l.times)
  base : Ev (d.host.y 0 0 = s)
  tracks : Opt.Tracks l s d.host

structure Atlas.Good (R : Region) (δ : ℋ ℝ) (S : Scale) (a : ℋ Atlas) : Prop where
  plain (p : ℋ (X 4)) (dir : ℋ (X 3))
      (hp : Ev (R.safeAt (0.5*δ) p)) (hdir : Ev (len dir = 1)) :
    let d : ℋ Deck := a.plain p dir
    Deck.Stage R δ S true d ∧
      Ev (d.host.y 0 = p ∧ d.host.genDir 0 = dir)
  cross (l : ℋ Ruling) (s : ℋ ℝ)
      (hl : Ev (l ∈ R.rulings)) (hs : Ev (s ∈ l.times))
      (hp : Ev (R.safeAt (0.5*δ) (l.pt s))) :
    Situated R δ S l s (a.cross l s)

def Isolated (R : Region) (δ : ℋ ℝ) (S : Scale) : Prop :=
  ∀ {l k : ℋ Ruling} {s t : ℋ ℝ},
    Ev (l ∈ R.rulings) → Ev (k ∈ R.rulings) →
    Ev (s ∈ l.times) → Ev (t ∈ k.times) → Ev (l ≠ k) →
    Ev (R.safeAt δ (l.pt s)) → S.Lo 0 (l.pt s - k.pt t)

/-- Relations between actual, host, and scene (coarse scanner) geometries. -/
structure Horizon (R : Region) (x : ℋ (X 4)) : Prop where
  away : Ev (Away R.rulings (Ep.shutter ^ (0.8 : ℝ)) x) → Ev (R.actual x = R.host x)
  zone : Ev (x ∈ R.scene.zone)
  shadow : K.Bd (-(Ep.a * Ep.dr))
    (tape 1 R.scene.g x - tape 1 (ER.tensor R.host) x)

/-- Geometry scale S controlling low costs (`Weather`), isolation and chart radii.
The input clearance δ determines where we receive these estimates.
Higher order estimates are still at K. -/
structure Forecast (R : Region) (δ : ℋ ℝ) (S : Scale) : Prop where
  margin : Margin δ
  sub : K.Bd 0 S.val
  inv : S.Bd 0 δ⁻¹
  price : Ep.a * Ep.dr ≤ R.soft
  atlas : ∃ a, Atlas.Good R δ S a
  isolated : Isolated R (0.25*δ) S
  regular : ∃ C : ℝ, Ev (Ray.Regular R.scene.g C)
  weather (x : ℋ (X 4)) : Ev (R.safeAt (0.25*δ) x) → Weather R S x
  horizon (x : ℋ (X 4)) : Ev (R.safeAt (0.25*δ) x) → Horizon R x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
