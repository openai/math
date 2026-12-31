module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Hut
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Motion

/-!
# From actual plays to the stage service

Uniformity in choice of take. Three inputs:
* at high, a hot play at every take (irrespective of renewal),
* rise compatibility of engaged inlays,
* renewal at high at the canonical take.

Thus high (and any available low) activation spreads in either
direction of take upgrade. This uses fee transport along inclusions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

open LatticeModifications Rush Lander Supply Emission Anchor Stereo Cuisine Tide
open Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}]
  {I J : Type} {V : UFrame J} {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}

variable [Serre.Available.{0}] [VelocityKit.{0}]

namespace Episode
variable (e : Episode l a V) (u : Hut s o l) (g : Tune l a) (j : ℚ)

abbrev band (m) :=
  u.career (stage V) e.width m g.pair

abbrev Booms (m) :=
  (e.band u g m).Engages e.terrain (g.dial j).b (u.film (stage V) e.width m g.pair)
    (g.high j).Wide ((g.dial j).price e.t)

/-- What we ask of an actual-high producer (no renewal asked here). -/
structure Star (m) (r : u.Rolls (stage V) e.width m) : Prop where
  ready : Ready (stage V) (u.buttons e.width) (fun _ => S.clock.totalDim) g.pair m
  hot : Hot (g.high j) m r
  good : Recipe.Good (m.station (stage V) g.pair.face) r (g.high j).Wide
    (fun q => Almanac.budget ((g.dial j).price e.t q))
  engages : e.Booms u g j m (ink (e.band u g m) r)

structure Rehearsal : Prop where
  star {d m} : e.Open u.rush g d m → ∃ r, e.Star u g j m r
  rise {d m d' n a b} : e.Step u.rush g d m d' n →
    e.Booms u g j m a → e.Booms u g j n b →
    RiseSails (g.high j).Wide a b

variable {e u g j} {D : Daylight S} {σ : Strait g.pair} {w : Gears}
  {d d' : Deck (stage V)}
  {m n : ((B.script S o.sys).theme (StageIdx J)).Records}

theorem Star.reserve {r} (s : e.Star u g j m r) (z : σ.Zone (g.high j)) :
    Reserve (e.band u g m) (u.buttons e.width) (fun _ => S.clock.totalDim)
      σ (g.high j) :=
  ⟨rfl, s.ready, z.lo, z.hi, z.covers⟩

theorem Star.high {r} (s : e.Star u g j m r) (hs : (g.high j).Sound)
    (k : Kept (g.high j) m r) :
    e.High u g j m r where
  toReserve := s.reserve { lo := hs, hi := hs, covers := .refl _ }
  active := ⟨s.hot.live, k, Async.switching s.hot.wavy⟩
  high := s.hot.wavy
  good := s.good
  engages := s.engages

namespace Rehearsal

variable [Solver] (z : e.Rehearsal u g j)
include z

private theorem change_take (zones : σ.Zone (g.high j)) (s : e.Step u.rush g d m d' n)
    (a : Theme.Records.Augment (stage V) g.pair.face m g.pair.face n 1) :
    (∃ r, u.Playing (stage V) e.width m g j e.terrain e.t σ r) ↔
      ∃ r, u.Playing (stage V) e.width n g j e.terrain e.t σ r := by
  have fee : ∀ x, σ.Wide x →
      (g.dial j).price e.t x = 1 * (g.dial j).price e.t x :=
    fun _ _ => (one_mul _).symm
  constructor
  · rintro ⟨r, left⟩
    obtain ⟨r', right⟩ := z.star s.tgt
    have deal := Deal.rise left.ready right.ready a (Plaque S)
    have sails := z.rise s left.engages right.engages
    obtain ⟨r'', draw, b⟩ :=
      left.toDraw.forward (right.reserve zones) deal fee right.hot sails
    exact ⟨r'', draw.plays right.engages b⟩
  · rintro ⟨r', right⟩
    obtain ⟨r, left⟩ := z.star s.src
    have deal := Deal.rise left.ready right.ready a (Plaque S)
    have sails := z.rise s left.engages right.engages
    obtain ⟨r'', draw, b⟩ :=
      right.toDraw.back (left.reserve zones) deal fee sails
    exact ⟨r'', draw.plays left.engages b⟩

variable [Theme.GrowLaw]

private theorem spread (h : e.OnAir D g) (warm : u.plate.Warm ⟨S.clock.totalDim, w⟩)
    (zones : σ.Zone (g.high j)) (src : e.Open u.rush g d m) (dst : e.Open u.rush g d' n)
    (base : ∃ r, u.Playing (stage V) e.width m g j e.terrain e.t σ r) :
    ∃ r, u.Playing (stage V) e.width n g j e.terrain e.t σ r := by
  let A : Deck (stage V) → _ → Prop :=
    fun _ m => ∃ r, u.Playing (stage V) e.width m g j e.terrain e.t σ r
  have uniform : ∀ {d m}, e.Open u.rush g d m →
      (A d m ↔ A {(e.canon u.rush).card} (e.canon u.rush).data) :=
    h.uniform warm A fun step =>
      z.change_take zones step (step.augment (h.capped_sunrise warm) _)
  exact (uniform dst).mpr ((uniform src).mp base)

theorem troupe (h : e.OnAir D g) (pos : 0 < j)
    (warm : u.plate.Warm ⟨S.clock.totalDim, w⟩)
    (canon : ∃ r, e.High u g j (e.canon u.rush).data r) :
    e.Troupe u g j where
  canon := h.canon warm
  plays dst :=
    z.spread h warm
      { lo := h.sky.sound_high pos, hi := h.sky.sound_high pos, covers := .refl _ }
      (h.canon warm) dst canon
  spreads src base := by
    intro _ _ dst
    exact z.spread h warm
      { lo := h.sky.sound pos, hi := h.sky.sound_high pos, covers := h.sky.covers pos }
      src dst ⟨_, base⟩
  inclines s := s.incl (h.capped_sunrise warm) ⟨_, g.left_mem⟩ le_rfl
  uniform := h.uniform warm
  stepHigh s a b :=
    a.toDraw.cross b.toDraw
      (Deal.rise a.ready b.ready (s.augment (h.capped_sunrise warm) _) _).toDeep
      (z.rise s a.engages b.engages)
  step s a b :=
    a.toDraw.cross b.toDraw
      (Deal.rise a.ready b.ready (s.augment (h.capped_sunrise warm) _) _).toDeep
      (z.rise s a.engages b.engages)

end Rehearsal
end Episode
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
