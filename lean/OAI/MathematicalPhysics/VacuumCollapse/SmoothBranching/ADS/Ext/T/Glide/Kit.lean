module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Ore

/-!
# The naked gliders

Interfaces in order of construction:

* `Gold`: the main metric family
* `Tuned`: main tuning; gliders available on suitable adjustments
* `DiskBase`: private metrics
* `BareDisk`: naked private gliders
* `MainBase`: the choice after determinant adjustment
* `BareMain`: naked main glider
* `Fleet`: collecting the naked gliders onto one track

The tuning is on acceleration and a rank condition, internal to the
glider proofs. Here we express its effects, not the actual equations on
strength parameters. `Tuned` is arranged to allow detailing the
determinant adjustment somewhat independently: it supplies geometry for
an entire range of adjustments. On selection of one, it must still be the
very same glider made available in `BareMain`.

A naked glider comes with a first junction placement. This allows for
feedback in preparing the stationary germs. Note: the annulus here
isn't yet used for taking depth. The off-center markings are meaningful
on main (to meet the determinant tests), but the pocket margins can
still change when we pass to a final annulus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop]

/-- Comparisons used to pass between annuli. -/
structure Spine.Compare (lane : Lane) (b b' : Spine K) (r : ℝ) : Prop where
  wide : b.wide = b'.wide
  pitch (X) : Price r (b.pitch X - b'.pitch X)
  chart {q} : q ∈ b.band → q ∈ b'.band → Price r (b.chart q - b'.chart q)
  pose {p} (t) : b.Wide p → b'.Wide p →
    Price r (b.pose (.base lane) p t - b'.pose (.base lane) p t)
  k {p} (t) : b.Wide p → b'.Wide p → Price r (b.k p t - b'.k p t)

/-- Common requirements on the naked annulus geometry. -/
structure Kit (lane : Lane) (b : Ann K) : Prop where
  regular : b.Regular (s 410)
  flown : b.toSpine.Flown (s 410)
  half : Half.Ready b.toSpine
  position : b.toSpine.Position (.base lane)
  bow : lane = .main → b.toSpine.Bow hZ
  pose : Adapted (s 282) b.toSpine.cyl
    (Function.uncurry (b.toSpine.pose (.base lane)))
  wide : Limited b.wide⁻¹
  quiet : b.quiet = hZ ^ 5
  vacuum : b.toSpine.Vacuum 0
  door : b.door = if lane = .main then hZ ^ 3 else 0.0001
  pdag : b.pdag = b.p₀
  dummy_off : lane ≠ .main → b.offR = 0.004 ∧ b.offL = 0.004

/-! ## Main tuning -/

/-- On main, set center and marks for the naked glider. -/
def Spine.mark (b : Spine K) (p R L : K) : Ann K :=
  ⟨{ b with p₀ := p }, p, R, L, hZ ^ 3⟩

def Window (c : ℝ) (t : K) : Prop :=
  t ∈ Set.Icc (K.real c / 2 * unitOff .base) (K.real c * unitOff .base)

class Tuned [Gold] where
  θ : KV 2
  ref : K
  c : ℝ
  run : MetricK → Spine K

  tuned : θ ∈ knobs
  θ_price : Price (s 288) θ
  c_pos : 0 < c
  c_small : c < 0.01

  center {g} : Adjusted θ g → (run g).p₀ = ref
  gCart {g} : Adjusted θ g → (run g).gCart = g
  boost {g} : Adjusted θ g → (run g).boost = Gold.boost θ
  kit {g} : Adjusted θ g →
    ∀ p R L, Price (s 550) (p - ref) → Window c R → Window c L →
      Kit .main ((run g).mark p R L)
  compare {g g'} : Adjusted θ g → Adjusted θ g' →
    ∀ r : ℝ, s 550 ≤ r →
      (∀ X ∈ (Belt.base .main).area, Price r (g X - g' X)) →
      Spine.Compare .main (run g) (run g') (r - s 408)

/-! ## Naked gliders with first placement -/

abbrev firstF (l : Lane) : ℝ := l.startWt * (firstMenu.ratio : ℝ)

structure Naked where
  ann : Ann K
  spot : Spot K
  pitchR : Hy (V 4 → ℝ)

abbrev Naked.spine (n : Naked) : Spine K := n.ann.toSpine

structure Naked.Good (lane : Lane) (n : Naked) : Prop extends Kit lane n.ann where
  pitch_raw : n.spine.PitchRaw (s 410) n.pitchR
  j : n.spot.JOK n.spine firstMenu (firstF lane)
  pJ_price : Price (lane.startWt / 2) (n.spot.pJ - n.ann.p₀)

class BareDisk [DiskBase] where
  naked : Center → Naked
  good (i) : Naked.Good (.disk i) (naked i)
  gCart (i) : (naked i).ann.gCart = DiskBase.g i
  boost (i) : (naked i).spine.boost = DiskBase.boost i

/-- Adjustment and choice of markings on main. -/
class MainBase [Gold] [Tuned] where
  g : MetricK
  p₀ : K
  offR : K
  offL : K
  adjusted : Adjusted Tuned.θ g
  center : Price (s 550) (p₀ - Tuned.ref)
  right : Window Tuned.c offR
  left : Window Tuned.c offL

def MainBase.ann [Gold] [Tuned] [MainBase] : Ann K :=
  (Tuned.run g).mark p₀ offR offL

class BareMain [Gold] [Tuned] [MainBase] where
  naked : Naked
  good : Naked.Good .main naked
  ann : naked.ann = MainBase.ann

class Fleet where
  naked : Lane → Naked
  good (l) : Naked.Good l (naked l)

class Fleet.True [Gold] [Tuned] [DiskBase] [BareDisk] [MainBase] [BareMain] [Fleet] : Prop where
  disk (i) : Fleet.naked (.disk i) = BareDisk.naked i
  main : Fleet.naked .main = BareMain.naked

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
