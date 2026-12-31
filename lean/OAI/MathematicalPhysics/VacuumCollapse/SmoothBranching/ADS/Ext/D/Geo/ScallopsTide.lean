module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsLap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spindle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year

/-!
# Footprints of the annular short-chord actuators

Vocabulary and specifications. See ADS `dann`, *Coverage and
direction of propagation*; also `breact`, leak argument and later
coverage questions.

* Four rows of short chords. Two rows (lip and low) can occupy
  the same rank of the ordinary spectrum.
* Pocket coordinates of a spatial point: `x` via `a.level`, `Y`
  via `Sight`. We frequently work modulo infinitesimal displacements
  on the relevant scale.
* D footprints: masked depth zones reached at each rank, used
  cumulatively and with the other actuators. They come with real slack
  thresholds. Each has a core version (parabolic scallops) and an
  envelope over those scallops. We'll exploit the stability of the
  envelope to control leakage, rather than keeping track of how
  many scallops one might have to cross. `Foam`: basic geometry
  and the fee for envelopes.
* `Swoop` concerns a transmission on a short chord from the point
  feeding a calculation to the point of observation. `Surf`
  summarizes movement relative to D footprints. `Tide`:
  per-wing eligibility, end taper and directed transport.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc
open T.Glide

/-! ## The four rows -/

set_option backward.isDefEq.respectTransparency.types false in
/-- Radial scales are ordered smallest first.
The Lip row is omitted in ring geometry. -/
inductive Row
  | lip
  | low
  | out
  | high
deriving DecidableEq, Inhabited, Fintype

namespace Row

def tier : Row → ℤ
  | lip | low => 0
  | out => 1
  | high => 2

theorem tier_range (k : Row) : k.tier ∈ Set.Icc 0 2 := by
  cases k <;> constructor <;> decide

variable {R : Type} [Field R]

/-- Center aperture rung. -/
def rung : Row → R
  | lip => 100
  | low => 190
  | out => 270
  | high => 340

/-- Lip only present in pocket geometry. -/
def Present (k : Row) (a : Ann R) : Prop := k = .lip → a.orient = -1

variable [Request] [Design]

/-- Depth unit of the row. -/
def diam (k : Row) (d : Dial R) : R :=
  match k with
  | lip => d.lipDiam
  | low => d.Ldiam
  | out => d.Odiam
  | high => d.Hdiam

/-- Angular unit (square root of depth unit). -/
def ℓ [Roots R] (k : Row) (d : Dial R) : R :=
  root (k.diam d)

end Row

section
variable [Request] [Design]

/-- Which row for a short-chord ordinary packet.
Used when rank is at most two. -/
def row (b : Year.Cell) : Row :=
  if b.rank.val = 0 then if c 49 ≤ b.color.val then .lip else .low
  else if b.rank.val = 1 then .out else .high

theorem tier_row (b : Year.Cell) (h : b.rank.val ≤ 2) :
    (row b).tier = b.rank.val := by
  unfold row
  split
  · split <;> change (0 : ℤ) = _ <;> omega
  · split
    · change (1 : ℤ) = _
      omega
    · change (2 : ℤ) = _
      omega

end

/-! ## Pocket sightings -/

variable [Zoom]

/-- A sighting of the pocket `Y`, shifts by turns allowed. -/
def Sight (a : Ann K) (X : Vec K) (Y : K) : Prop :=
  ∃ q, a.Wide (q 2) ∧ a.chart q = X ∧ a.a * q 3 = Y

namespace Sight

variable {a : Ann K} {d : Dial K} {X : Vec K} {Y t : K} {w : ℝ}

theorem admit (h : Sight a X Y) (g : d.Ap a t Y) : d.Admit a t X := by
  obtain ⟨q,hq,rfl,rfl⟩ := h
  exact ⟨q,hq,rfl,g⟩

theorem exists_of_admit (h : d.Admit a t X) : ∃ Y, Sight a X Y ∧ d.Ap a t Y := by
  obtain ⟨q,hq,rfl,g⟩ := h
  exact ⟨_, ⟨q,hq,rfl,rfl⟩, g⟩

theorem of_pocket (ha : a.Regular w) {u : Vec K} (hu : u ∈ a.pocketBand) :
    Sight a (a.pocketChart u) (u 3) :=
  ⟨a.pocket u, hu, rfl, mul_div_cancel₀ _ ha.a.pos.ne'⟩

theorem via_pocket (ha : a.Regular w) (h : Sight a X Y) :
    ∃ u ∈ a.pocketBand, a.pocketChart u = X ∧ u 3 = Y := by
  obtain ⟨q,hq,rfl,rfl⟩ := h
  refine ⟨a.unpocket q, ?_, ?_, mul_comm ..⟩
  · change a.Wide (a.pocket (a.unpocket q) 2)
    rwa [ha.pocket_unpocket]
  · exact congrArg a.chart (ha.pocket_unpocket q)

end Sight

/-! ## Footprints -/

/-- `false` for core, `true` for envelope; cumulative D reach score. -/
abbrev Sounding := Bool → ℤ → Vec K → K

/-- D footprint test. `shell=false`: core; `shell=true`: envelope. -/
def Reached (f : Sounding) (shell : Bool) (j : ℤ) (t : ℝ) (X : Vec K) : Prop :=
  AtLeast (f shell j X) t

section
variable (a : Ann K)

/-- `Y'` nearer the same aperture center to scale `r`, not overshooting it. -/
def Easing (r Y Y' : K) : Prop :=
  ∃ i v, Turn v ∧
    let b := a.a * (a.center i + v)
    |Y - b| ≤ 0.7 * (a.a * a.door) ∧
    ((b ≤ Y' ∧ Lap r Y' Y) ∨ (Y' ≤ b ∧ Lap r Y Y'))

variable [Request] [Design] (d : Dial K)

/-- Facts about a point reached via row k, expressed directly as
propagation rules. The drift rule is stronger for envelope footprints:
there the "comb" of parabolic roofs is filled in even at very small
scales. -/
structure Beach (f : Sounding) (shell : Bool) (j : ℤ) (t : ℝ) (X : Vec K) (k : Row) :
    Prop where
  tier : k.tier ≤ j
  present : k.Present a
  lower : -0.86 * d.Ldiam ≤ a.level X
  upper : a.level X ≤ 1.001 * k.diam d
  admit : d.Admit a k.rung X

  persists {X' Y Y'} : Sight a X Y → Sight a X' Y' →
    LapEq (k.ℓ d) Y Y' → Lap (k.diam d) (a.level X') (a.level X) →
    (-0.64 * d.Ldiam ≤ a.level X' ∨ Lap d.Ldiam (a.level X) (a.level X')) →
    Reached f shell j t X'

  drift {X'} : (shell = true ∨ a.level X ≤ 0.9 * k.diam d) →
    -0.64 * d.Ldiam ≤ a.level X' → Lap (k.diam d) (a.level X') (a.level X) →
    (d.Admit a (k.rung + 12) X' ∨
      ∃ Y Y', Sight a X Y ∧ Sight a X' Y' ∧ Easing a (k.ℓ d) Y Y') →
    Reached f shell j t X'

  nudge {X' Y Y'} : Sight a X Y → Sight a X' Y' →
    0 ≤ a.level X' → Lap (k.diam d) (a.level X') (a.level X - 100 * k.ℓ d * |Y' - Y|) →
    Reached f shell j t X'

/-- A movement so shallow and tiny (in meridian angle) that even
lip footprints aren't put at risk. -/
structure Wisp (X X' : Vec K) : Prop where
  start : LapEq d.lipDiam (a.level X) 0
  stop : LapEq d.lipDiam (a.level X') 0
  angle : ∃ Y Y', Sight a X Y ∧ Sight a X' Y' ∧ LapEq (Row.lip.ℓ d) Y Y'

/-- Summary of a short-chord movement in the direction of propagation,
usable without knowing which row or era. Besides preserving D footprints
it respects an edge in the main geometry, with an exception which is
deep inside even the zeroth core footprint. -/
structure Surf (f : Sounding) (X X' : Vec K) : Prop where
  start : a.level X ∈ Set.Icc (-0.3 * d.Ldiam) (1.01 * d.Hdiam)
  stop : a.level X' ∈ Set.Icc (-0.3 * d.Ldiam) (1.01 * d.Hdiam)
  angle : ∃ Y Y', Sight a X Y ∧ Sight a X' Y' ∧ |Y' - Y| ≤ 10 * Row.high.ℓ d
  cart : (0.9 * d.Hdiam ≤ a.level X ∨ 0.9 * d.Hdiam ≤ a.level X') →
    ∀ i, LapEq d.Δ (X i) (X' i)
  carry {shell j t} : t ∈ Set.Icc (-10 : ℝ) 10 →
    Reached f shell j t X → Reached f shell j t X'
  edge {θ : K} : a.orient = -1 → θ ∈ Set.Icc 0.04 0.06 →
    Lap d.lipDiam (θ * d.lipDiam) (a.level X) →
    Lap d.lipDiam (θ * d.lipDiam) (a.level X') ∨ Reached f false 0 10 X'

/-- Static D footprints. -/
structure Foam (f : Sounding) : Prop where
  lifts (shell j) : Lifts (f shell j)
  time (shell j t X) : f shell j (AxK.shiftT t X) = f shell j X
  rot (shell j t X) : f shell j (AxK.rot t X) = f shell j X
  rev : a.orient = -1 → ∀ shell j X, f shell j (AxK.rev X) = f shell j X
  range (shell j X) : f shell j X ∈ Set.Icc (-20) 20
  mono (shell) {i j : ℤ} : i ≤ j → ∀ X, f shell i X ≤ f shell j X
  bottom (shell) {j : ℤ} : j < 0 → ∀ X, f shell j X = -20
  top (shell) {j : ℤ} : 2 ≤ j → f shell j = f shell 2
  sub (j X) : f false j X ≤ f true j X
  fee (j X) : f true j X ≤ f false j X + 1 / 2^4080

  split {shell j t X} : t ∈ Set.Icc (-10 : ℝ) 10 → Reached f shell j t X →
    ∃ k, Beach a d f shell j t X k
  acquire {k : Row} {j t X} : k.Present a → k.tier ≤ j → t ∈ Set.Icc (-10 : ℝ) 10 →
    -0.64 * d.Ldiam ≤ a.level X → a.level X ≤ 0.99 * k.diam d →
    d.Admit a (k.rung + 12) X →
    ∀ shell, Reached f shell j t X
  wisp {X X'} : Wisp a d X X' → Surf a d f X X'

end

/-! ## Movement -/

/-- A lit spot. This is not yet asking for `shine` or `canvas`. -/
def Lamp (w : Wing K) (X : Vec K) : Prop :=
  ∃ b, 0 < w.chart.light b ∧ w.chart.pos b = X

/-- Propagation from an input `X` to an observation point `X'`. -/
def Swoop (w : Wing K) (X X' : Vec K) : Prop :=
  ∃ l s t,
    0 < w.chart.light (l, s) ∧ 0 < w.chart.light (l, t) ∧
    w.chart.pos (l, s) = X ∧ w.chart.pos (l, t) = X' ∧
    ((s ≤ t ∧ 0 < w.warp.minus (w.warp.bend (l, s))) ∨
     (t ≤ s ∧ 0 < w.warp.plus (w.warp.bend (l, s))))

namespace Swoop

variable {w : Wing K} {X X' : Vec K}

theorem lamp_start (h : Swoop w X X') : Lamp w X :=
  let ⟨_,_,_,hs,_,e,_⟩ := h
  ⟨_,hs,e⟩

theorem lamp_stop (h : Swoop w X X') : Lamp w X' :=
  let ⟨_,_,_,_,ht,_,e,_⟩ := h
  ⟨_,ht,e⟩

end Swoop

section
variable [Request] [Design] (a : Ann K) (d : Dial K)

/-- Taper scale for a high or outer chord. Whether cropped
matters only for the high row. -/
def shoal (k : Row) (crop : Bool) : K :=
  if k = .high ∧ crop = true then 1e-9 * d.W else 1e-20 * d.Ldiam

/-- Facts at a lit point of a D wing. -/
structure Splash (f : Sounding) (k : Row) (crop : Bool) (X : Vec K) : Prop where
  present : k.Present a
  lower : -0.25 * k.diam d ≤ a.level X
  upper : a.level X ≤ 1.001 * k.diam d
  admit : d.Admit a k.rung X
  positive : 0 < k.tier → 0.1 * shoal d k crop ≤ a.level X
  through_main : a.orient = -1 → a.level X ≤ 0.9 * d.lipDiam → Reached f false 0 (-5) X
  through_ring : a.orient = 1 → Reached f false k.tier (-5) X

/-- Movement facts for a D wing. -/
structure Wavelet (f : Sounding) (k : Row) (X X' : Vec K) : Prop where
  surf : Surf a d f X X'
  depth : k ≠ .lip → Lap (k.diam d) (a.level X') (a.level X)
  gap : ∃ Y Y', Sight a X Y ∧ Sight a X' Y' ∧
    |Y' - Y| ≤ 10 * k.ℓ d ∧
    ((a.level X ≤ 1e-7 * k.diam d ∨ a.level X' ≤ 1e-7 * k.diam d) →
      a.level X' ≤ a.level X - 1e-4 * k.ℓ d * |Y' - Y|)

/-- Footprint laws for one wing of a D actuator. -/
structure Tide (f : Sounding) (k : Row) (crop : Bool) (w : Wing K) : Prop where
  lamp {X} : Lamp w X → Splash a d f k crop X
  taper {b} : 0 < w.chart.light b → 0 < w.shine b.1 → w.canvas b ≠ 1 →
    ((k.tier = 0 → a.level (w.chart.pos b) ≤ -0.09 * k.diam d) ∧
     (0 < k.tier → a.level (w.chart.pos b) ≤ 3 * shoal d k crop))
  swoop {X X'} : Swoop w X X' → Wavelet a d f k X X'

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
