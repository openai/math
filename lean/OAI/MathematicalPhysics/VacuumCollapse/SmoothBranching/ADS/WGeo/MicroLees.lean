module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOpticDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIBasics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Prime

/-!
# Ray data grouped by site

Reflecting proof, ADS (`isynth`, `hgeo`). Here the regular state furnishes,
at each fixed phase, the cell data and smallness estimates one needs
for control on the full probe space. We group the packet entries per
cell before applying optical estimates; the primary cell is singled
out. Unlike in phase averages, we keep all mixed terms (distinct
sites) in the optical potential.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Pack

variable [Request] [Design] [Book] [Block] [Loom]

/-- Mixed contribution to the optical potential.
The full sum runs over ordered pairs. -/
def leesPair (v : Boat) (g : Site → Rad) (Z : Zond) (i j : Site) : K :=
  K.sqrt (v.grid.u i) * K.sqrt (v.grid.u j) *
    (optic (inst (v.grid.q i) (v.grid.u i) (g i))
      (inst (v.grid.q j) (v.grid.u j) (g j)) Z).re

variable [Prime]

local notation "choir(" φ ")" =>
  (fun z => ∫ᶻ w, KC.phase (φ ⬝ᵥ w) • Prime.stem.X w z ∂gridZ)

structure Lees (v : Boat) (θ : Phase) (g : Site → Rad) (φ : Word) : Prop where
  start : v.grid.q 0 = 0
  d0 : Price (-2 * Vv) v.speed.d0
  omega : Price (-2 * Vv) v.speed.Ω
  primary : Narrow Vv (Bb + Jj) (v.grid.u 0)
  ordinary {i} : i ≠ 0 → ∃ U ≤ Vv + 2 * Jj, Narrow Vv U (v.grid.u i)
  across {i j} : i ≠ j → Across (c 81) (v.grid.q i) (v.grid.q j)
  small (i) : RadSmall (c 65) (g i)
  flip : rflip (g 0) = g 0
  ideal : RadSmall (c 65) choir(φ)
  close : Price (c 70) (g 0 - choir(φ))
  joint : LiftPacket (fun i => K.sqrt (v.grid.u i) •
    inst (v.grid.q i) (v.grid.u i) (g i)) Set.univ
  wave : v.wave θ = fun z => ∫ᶻ i, K.sqrt (v.grid.u i) •
    inst (v.grid.q i) (v.grid.u i) (g i) z ∂siteZ
  lifts (Z) : Lifts (Function.uncurry (leesPair v g Z))
  sum (Z) : (optic (v.wave θ) (v.wave θ) Z).re =
    ∫ᶻ i, (∫ᶻ j, leesPair v g Z i j ∂siteZ) ∂siteZ

variable [Loft] [Vapor] [Cleared]

class LeesTheory : Prop where
  data (θ) : ∃ g φ, Lees Cleared.x.boat θ g φ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
