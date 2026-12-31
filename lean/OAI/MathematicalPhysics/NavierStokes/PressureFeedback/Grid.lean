module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Calendar


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback

open Excursion Analysis.AsymptoticField BufferedCylinder
open scoped FastCol

variable [Scale] [p : Params]

namespace Cadence

/-! ## The two winding schedules

### T1 -/

abbrev delta := p.B 800
abbrev rLaunch := 0.29 * delta
abbrev rNeck := 0.55 * delta
abbrev rStart := p.B 1000 * p.S 920

section
variable [Day]

def t1 [Hall] : LaunchDepth.Track := dayTrack

def R₁ (i : ℕ) := Real.sqrt (Day.rest i)

def neck := Day.launch - 0.01

def node (L : Loom) (x : ℝ) :=
  L.passes - ⌈2 * x / Real.log L.turns⌉₊

def nodeB := node Day.loom (4 * p.B 700)
abbrev nodeH := Day.h
def nodeQ := node Day.loom (p.B 512)
def activateQ := node Day.loom (p.B 510)
def nodeStar := node Day.loom (p.B 450)
def nodeN := node Day.loom (p.B 420)
def nodeJ := node Day.loom (p.B 357)
def nodeP := node Day.loom (p.B 337)
def activateP := node Day.loom (p.B 335)
def nodeD := node Day.loom (p.B 306)
def nodeE := node Day.loom (p.B 304)

end

/-! ### T2 -/

class Encore where
  deck : LaunchDepth.Deck
  ratio : 𝓡

abbrev encoreW := Real.exp (p.S 219.5)

class EncoreOK [Encore] : Prop where
  deck : Encore.deck.Law encoreW 1
  width : Real.exp (-p.S 213) ≤ Encore.deck.width
  pos : 0 < Encore.ratio
  norm : ‖Encore.ratio‖ = 1

class Act where
  theater : LaunchDepth.Theater
  extra : Hyper ℕ
  extra' : Hyper ℕ

section
variable [Day] [Hall] [Encore] [Act]

abbrev Act.loom := Act.theater.L

def toSplit := Day.loom.steps Day.passes + Act.extra

def kappa := Day.deck.s.len toSplit

def beforeSplit := Hall.r * Day.deck.s.size toSplit

def afterSplit := beforeSplit * Encore.ratio

def root₂ := afterSplit * Encore.deck.s.size Act.extra'

def t2 : LaunchDepth.Track where
  theater := { Act.theater with D := Encore.deck }
  r := root₂
  β := loopScale
  launch := neck - loopScale * (Act.loom.deep Act.loom.passes).time

def R₂ (i : ℕ) :=
  Real.exp rNeck * Real.sqrt (Act.loom.turns ^ (Act.loom.passes - i))

def nodeF := node Act.loom (p.B 870 - rNeck)
def nodeV := node Act.loom (p.B 811 - rNeck)

/-! ### Schedule law -/

structure Timed (c : LaunchDepth.Track) (W ε : ℝ) : Prop where
  setup : c.Setup W ε
  theater : c.theater.Law W ε
  laws : c.Laws W ε
  speed : ‖c.β‖ = Real.exp (-p.S 214)
  mesh : c.L.turns ≤ Real.exp (p.S 270)
  mesh_min : Real.exp (p.S 271) ≤ c.L.turns
  wide : Real.exp (-p.S 212.5) < c.width

/-- Gate strictly interior, depth near a desired marker.
Log-depth error within a mesh budget, on the deep side. -/
structure Near (R : ℕ → ℝ) (m i : ℕ) (x : ℝ) : Prop where
  pos : 0 < i
  lt : i < m
  lo : Real.exp x ≤ R i
  hi : R i ≤ Real.exp (x + p.S 270)

/-- Exact placements at endpoints and split; intermediate markers
in order with `Near` precision. -/
class GridOK : Prop where
  timed₁ : Timed t1 aperture scoreErr
  top₁ : R₁ 0 = Real.exp rLaunch
  b : Near R₁ Day.passes nodeB (4 * p.B 700)
  h : Near R₁ Day.passes nodeH (p.B 525)
  q : Near R₁ Day.passes nodeQ (p.B 512)
  actQ : Near R₁ Day.passes activateQ (p.B 510)
  star : Near R₁ Day.passes nodeStar (p.B 450)
  n : Near R₁ Day.passes nodeN (p.B 420)
  j : Near R₁ Day.passes nodeJ (p.B 357)
  nodeP_near : Near R₁ Day.passes nodeP (p.B 337)
  actP : Near R₁ Day.passes activateP (p.B 335)
  d : Near R₁ Day.passes nodeD (p.B 306)
  e : Near R₁ Day.passes nodeE (p.B 304)
  bh : nodeB < nodeH
  hq : nodeH < nodeQ
  q_act : nodeQ < activateQ
  act_star : activateQ < nodeStar
  star_n : nodeStar < nodeN
  nj : nodeN < nodeJ
  jp : nodeJ < nodeP
  p_act : nodeP < activateP
  act_d : activateP < nodeD
  de : nodeD < nodeE

  fits_extra : Day.deck.s.fits Act.extra
  fits_split : Day.deck.s.fits toSplit
  fits_extra' : Encore.deck.s.fits Act.extra'
  len_extra : ‖Day.deck.s.len Act.extra‖ = Real.exp (0.42 * delta)
  norm_kappa : ‖kappa‖ = Real.exp delta
  len_extra' : ‖Encore.deck.s.len Act.extra'‖ = Real.exp (0.1 * delta)
  pos_before : 0 < beforeSplit
  norm_before : ‖beforeSplit‖ = 1
  pos_after : 0 < afterSplit
  norm_after : ‖afterSplit‖ = 1

  timed₂ : Timed t2 encoreW 1
  top₂ : R₂ 0 = Real.exp rStart
  f : Near R₂ Act.loom.passes nodeF (p.B 870)
  v : Near R₂ Act.loom.passes nodeV (p.B 811)
  fv : nodeF < nodeV
  mark₁ : t1.gate nodeH = 0.30
  finish₂ : t2.gate t2.m = neck

end

namespace GridOK

section
variable [Day] [Hall] [Encore] [Act] [GridOK]

theorem launch_near₁ : ‖t1.launch - 0.30‖ < 1 := by
  rw [← mark₁, norm_sub_rev, timed₁.laws.norm_launch h.lt.le]
  exact norm_loopScale_lt

theorem neck_near : ‖neck - 0.29‖ < 1 := by
  rw [neck, sub_sub, show (0.01 : 𝓡) + 0.29 = 0.30 by norm_num]
  exact launch_near₁

theorem launch_near₂ : ‖t2.launch - 0.29‖ < 1 := by
  refine um_trans_lt ?_ neck_near
  rw [← finish₂, norm_sub_rev, timed₂.laws.norm_launch le_rfl]
  exact norm_loopScale_lt

end

omit p in
private theorem small_offset {t : 𝓡} (ht : ‖t‖ < 1) : t < 0.005 := by
  apply col_lt (by norm_num)
  exact ht.trans_eq (by norm_num)

omit p in
theorem centered {b t : 𝓡} (lo : 0.29 ≤ b) (hi : b ≤ 0.30)
    (ht : ‖t - b‖ < 1) : t ∈ Set.Ioo 0.28 0.31 := by
  constructor
  · linarith [small_offset (um_symm_lt ht)]
  · linarith [small_offset ht]

variable [Day] [Hall] [Encore] [Act] [GridOK]

theorem neck_lt : neck < 0.295 := by linarith [small_offset neck_near]

theorem launch₂ : 0.28 < t2.launch :=
  (centered le_rfl (by norm_num) launch_near₂).1

end GridOK

end Cadence

/-!
## Paths with alternative launches

Paths through the winding with entry at gate i, 0 ≤ i ≤ m.
Used for early geometry, virtual comparisons and emission supplements.
In particular this is **not** the neck interlude between windings.

* The timeline of a launch is its short band `short i` to gate i
  followed by the common suffix path from gate i onward.
  The suffix uses actual `join j` bands up to the parking gate.
  So different paths agree from their first common gate on.
  No requirement comparing the various short-band times.
* Every band carries an open time collar on both sides. Right-
  unbounded sets intended intersected with engine clock domain;
  here just the lower bounds.
* `site` numbers (for depth weights): i during launch,
  the final gate of a join during its interior, whichever gate
  we're parked at during overlap. Constant after.
* The path's play, through parking, gives the pure pulse/deformation.
  Its commands agree on bands with relative plays. It is not used
  for after-park equations.

In particular the pair band corresponds to the long schedule for the
next gate; its relative play replays that schedule from the shallower
coordinates. Used in threading.
-/

open Cadence Set

abbrev Cadence.collar := Real.exp (-p.S 210)

theorem Cadence.collar_self {x : 𝓡} : ‖x - x‖ < Cadence.collar := by
  rw [sub_self, norm_zero]
  exact Real.exp_pos _

namespace LaunchDepth.Track

open Asymptotic.Wind

variable (c : LaunchDepth.Track)

/-- The whole launch path. -/
def path (i : ℕ) := thicken Cadence.collar (Ici (c.start i))

/-- Suffix, common from this gate. -/
def suffixBand (i : ℕ) := thicken Cadence.collar (Ici (c.gate i))

def toGate (i : ℕ) := thicken Cadence.collar (Iic (c.gate i))

/-- The early part (through parking). -/
abbrev early := toGate c c.m

/-- Launch into gate i. -/
def shortBand (i : ℕ) := thicken Cadence.collar (Icc (c.start i) (c.gate i))

def joinBand (i : ℕ) := thicken Cadence.collar (Icc (c.gate i) (c.gate (i + 1)))

/-- Launch into i then join to i+1. -/
def pairBand (i : ℕ) := thicken Cadence.collar (Icc (c.start i) (c.gate (i + 1)))

/-- Which gate do we still have to reach? Count its collar as pending. -/
def firstSite (t : 𝓡) :=
  sInf {k | k = c.m ∨ t ∈ (toGate c) k}

def site (i : ℕ) (t : 𝓡) :=
  max i (firstSite c t)

def play (i : ℕ) : Play :=
  let p := (c.short i).pre (c.anchor i) (c.inv i)
  Play.cut (c.gate i) p c.whole

structure Routing (W ε : ℝ) : Prop extends LaunchDepth.Track.PairLaws c W ε where
  gate_overlap (i t) :
    t ∈ (toGate c) i ∩
      (suffixBand c) i ↔ ‖t - c.gate i‖ < Cadence.collar
  split (i t) : t ∈ (toGate c) i ∨ t ∈ (suffixBand c) i
  to_mono {i j} : i ≤ j → j ≤ c.m → (toGate c) i ⊆ (toGate c) j
  suffix_anti {i j} : i ≤ j → j ≤ c.m →
    (suffixBand c) j ⊆ (suffixBand c) i
  disjoint {i j} : i < j → j ≤ c.m → Disjoint (toGate c i)
    (suffixBand c j)

  path {i} : i ≤ c.m → (path c) i =
    (shortBand c) i ∪ (suffixBand c) i
  short {i} : i ≤ c.m → (shortBand c) i =
    (Track.path c) i ∩ (toGate c) i
  suffix {i} : i < c.m → (suffixBand c) i =
    (joinBand c) i ∪ (suffixBand c) (i + 1)
  join {i} : i < c.m → (joinBand c) i =
    (suffixBand c) i ∩ (toGate c) (i + 1)
  pair {i} : i < c.m → (pairBand c) i =
    (Track.path c) i ∩ (toGate c) (i + 1)
  pair_union {i} : i < c.m → (pairBand c) i =
    (shortBand c) i ∪ (joinBand c) i

  site_mono (i) : Monotone (site c i)
  site_bounds {i} : i ≤ c.m → ∀ t, site c i t ∈ Icc i c.m
  site_local (i) {s t} : ‖s - t‖ < Cadence.collar →
    (site c) i s = (site c) i t
  site_to {i j t} : i ≤ j → t ∈ (toGate c) j → (site c) i t ≤ j
  site_from (i) {j t} : j ≤ c.m → t ∈ (suffixBand c) j →
    j ≤ (site c) i t
  site_same {i j t} : i ≤ j → j ≤ c.m → t ∈ (suffixBand c) j →
    (site c) i t = (site c) j t
  classify {i t} : i ≤ c.m → t ∈ (Track.path c) i ∩ (early c) →
    t ∈ (shortBand c) i ∧ (site c) i t = i ∨
      ∃ j, i ≤ j ∧ j < c.m ∧ t ∈ (joinBand c) j ∧
        (site c) i t = j + 1

  play_zero : (play c) 0 = c.whole
  play_initial {i t} : i ≤ c.m → t ∈ (toGate c) i →
    (play c i).Same ((c.short i).pre (c.anchor i) (c.inv i)) t
  play_suffix {i t} : i ≤ c.m → t ∈ (suffixBand c) i →
    (play c i).Same c.whole t
  pair_play {i t} : i < c.m → t ∈ (pairBand c) i →
    (play c i).Same ((c.pairPlay i).pre (c.anchor (i + 1)) (c.inv (i + 1))) t

end LaunchDepth.Track

namespace Cadence

class Routes [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] : Prop where
  routes₁ : (LaunchDepth.Track.Routing t1) BufferedCylinder.aperture BufferedCylinder.scoreErr
  routes₂ : (LaunchDepth.Track.Routing t2) encoreW 1

/-- Depths at the gates of one track, priced in sharp norms. -/
structure Gearing (c : LaunchDepth.Track) (R : ℕ → ℝ) : Prop where
  one_le (i) : 1 ≤ R i
  anti : Antitone R
  step {i} : i < c.m → R i = R (i + 1) * Real.sqrt c.L.turns

/-- A depth through the track and continuing through the day.
The API is for launches `i ≤ c.m`, all times (so in particular
we may start a little *before* launch). -/
structure GaugeLine (c : LaunchDepth.Track) (R : ℕ → ℝ) (d : ℕ → 𝓡 → ℝ) : Prop where
  one_le {i} : i ≤ c.m → ∀ t, 1 ≤ d i t
  nearby {i s t} : i ≤ c.m → ‖s - t‖ < collar → d i s = d i t
  same {i j t} : i ≤ j → j ≤ c.m → t ∈ (LaunchDepth.Track.suffixBand c) j → d i t = d j t
  early {i t} : i ≤ c.m → t ∈ (LaunchDepth.Track.early c) → d i t = R (LaunchDepth.Track.site c i t)
  ceiling {i} : i ≤ c.m → ∀ t, d i t ≤ R i
  toGate {i j t} : i ≤ j → j ≤ c.m → t ∈ (LaunchDepth.Track.toGate c) j → R j ≤ d i t
  suffixBand {i j t} : i ≤ c.m → j ≤ c.m → t ∈ (LaunchDepth.Track.suffixBand c) j → d i t ≤ R j

section
variable {c : LaunchDepth.Track} {R : ℕ → ℝ} {d : ℕ → 𝓡 → ℝ}
  {W ε : ℝ}

theorem GaugeLine.gate (r : (LaunchDepth.Track.Routing c) W ε) (h : GaugeLine c R d) {i j t}
    (hij : i ≤ j) (hj : j ≤ c.m) (ht : ‖t - c.gate j‖ < collar) :
    d i t = R j :=
  have hs := (r.gate_overlap _ _).mpr ht
  le_antisymm (h.suffixBand (hij.trans hj) hj hs.2) (h.toGate hij hj hs.1)

theorem GaugeLine.pair (r : (LaunchDepth.Track.Routing c) W ε) (h : GaugeLine c R d) {i t}
    (hi : i < c.m) (ht : t ∈ (LaunchDepth.Track.pairBand c) i) :
    d i t ∈ Set.Icc (R (i + 1)) (R i) :=
  ⟨h.toGate (Nat.le_succ _) hi ((r.pair hi).subset ht).2, h.ceiling hi.le t⟩

/-- To price a depth continuation, certify late prices.
Transition at the last gate; across its collar both formulas hold. -/
theorem gaugeLine (r : (LaunchDepth.Track.Routing c) W ε) (g : Gearing c R)
    (znear : ∀ {i s t}, i ≤ c.m → ‖s - t‖ < collar → d i s = d i t)
    (zearly : ∀ {i t}, i ≤ c.m → t ∈ (LaunchDepth.Track.early c) →
      d i t = R (LaunchDepth.Track.site c i t))
    (zlate : ∀ {i t}, i ≤ c.m → t ∈ (LaunchDepth.Track.suffixBand c) c.m →
      d i t ∈ Set.Icc 1 (R c.m) ∧ d i t = d 0 t) :
    GaugeLine c R d where
  nearby := znear
  early := zearly
  one_le hi t := by
    rcases r.split c.m t with he | hl
    · rw [zearly hi he]
      exact g.one_le _
    · exact (zlate hi hl).1.1
  same {i j t} hij hj ht := by
    rcases r.split c.m t with he | hl
    · rw [zearly (hij.trans hj) he, zearly hj he, r.site_same hij hj ht]
    · rw [(zlate (hij.trans hj) hl).2, (zlate hj hl).2]
  ceiling hi t := by
    rcases r.split c.m t with he | hl
    · rw [zearly hi he]
      exact g.anti (r.site_bounds hi t).1
    · exact (zlate hi hl).1.2.trans (g.anti hi)
  toGate hij hj ht := by
    rw [zearly (hij.trans hj) (r.to_mono hj le_rfl ht)]
    exact g.anti (r.site_to hij ht)
  suffixBand {i j t} hi hj ht := by
    rcases r.split c.m t with he | hl
    · rw [zearly hi he]
      exact g.anti (r.site_from _ hj ht)
    · exact (zlate hi hl).1.2.trans (g.anti hj)
end

section
variable [Day] [Hall]

def d₁ (i : ℕ) (t : 𝓡) := R₁ (LaunchDepth.Track.site t1 i t)

/-- Depth pricing through track 1. -/
class Depth₁ : Prop where
  gear : Gearing t1 R₁
  line : GaugeLine t1 R₁ d₁
  anti (i) : Antitone (d₁ i)
  endR : R₁ t1.m = 1
  sq (i) : R₁ i ^ 2 = Day.rest i

end

omit [Scale] p in
theorem geo_anti (m : ℕ) {t a : ℝ} (ht : 1 ≤ t) (ha : 0 ≤ a) :
    Antitone (fun i => a * Real.sqrt (t ^ (m - i))) :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (pow_le_pow_right₀ ht (Nat.sub_le_sub_left h _))) ha

omit p in
theorem gearing (c : LaunchDepth.Track) (ht : 1 ≤ c.L.turns) {a : ℝ} (ha : 1 ≤ a) :
    Gearing c (fun i => a * Real.sqrt (c.L.turns ^ (c.m - i))) where
  one_le i :=
    one_le_mul_of_one_le_of_one_le ha (Real.one_le_sqrt.mpr (one_le_pow₀ ht))
  anti := geo_anti c.m ht (zero_le_one.trans ha)
  step {i} hi := by
    rw [show c.m - i = c.m - (i + 1) + 1 by omega, pow_succ,
      Real.sqrt_mul (by positivity), mul_assoc]

omit [Scale] p in
theorem depthFirst : WStep (DayOK Routes) (: Depth₁) := by
  filter_upwards
  intros
  have r := Routes.routes₁
  have g : Gearing t1 R₁ := by
    simpa only [one_mul] using! gearing t1 one_lt_turns.le (le_refl 1)
  exact {
    gear := g
    line := gaugeLine r g
      (fun {_ _ _} _ h => congrArg R₁ (r.site_local _ h))
      (fun _ _ => rfl)
      (by
        intro i t hi ht
        have he : d₁ i t = R₁ t1.m := congrArg R₁
          (le_antisymm (r.site_bounds hi t).2 (r.site_from i le_rfl ht))
        refine ⟨he.symm ▸ ⟨g.one_le _, le_rfl⟩, ?_⟩
        exact (congrArg R₁ (r.site_same (Nat.zero_le i) hi (r.suffix_anti hi le_rfl ht))).symm)
    anti := fun i => g.anti.comp_monotone (r.site_mono i)
    endR := by
      change Real.sqrt (Day.rest Day.passes) = 1
      rw [rest_passes, Real.sqrt_one]
    sq := fun i => Real.sq_sqrt (zero_le_one.trans (one_le_rest i))
  }

section
variable [Day] [Hall] [Encore] [Act]

theorem R₂_end : R₂ t2.m = Real.exp rNeck := by
  rw [R₂, show t2.m = Act.loom.passes from rfl, Nat.sub_self, pow_zero, Real.sqrt_one, mul_one]

variable [GridOK]

theorem turns₂ : 1 ≤ Act.loom.turns :=
  (Real.one_le_exp (p.S_pos _).le).trans GridOK.timed₂.mesh_min

theorem gear₂ : Gearing t2 R₂ :=
  gearing t2 turns₂ (Real.one_le_exp (mul_nonneg (by norm_num) (p.B_pos _).le))

theorem deep₂ (i) : Real.exp rNeck ≤ R₂ i :=
  le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_sqrt.mpr (one_le_pow₀ turns₂))

end

end Cadence
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
