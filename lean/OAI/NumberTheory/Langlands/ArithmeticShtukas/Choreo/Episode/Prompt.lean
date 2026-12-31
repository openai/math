module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode.Rehearsal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Encore
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Reader

/-!
# Prompting the actual stage

The canonical take serves as template. Each star at canonical sings
high with the actual sheet, via an inlay comparison. If the ground
can prompt (loan renewal at high and loan crossing at low), this
gives our full episode reunion. Here we state this reduction, not
the entitlement to ground prompts.

Remaining obligations to get the reunion:
* rehearsal (high era),
* royalty and matched high inlays,
* prompting itself (high renewal; low crossing).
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
  [Serre.Available.{0}] [VelocityKit.{0}]

variable {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {v : Vox R o.p C} {H : Fleet R o.p}

namespace Episode

variable (e : Episode l a V) (u : Hut s o l) (g : Tune l a) (j : ℚ)

abbrev CanonStar := e.Star u g j (e.headliner u)
abbrev CanonLow := e.Low u g j (e.headliner u)
abbrev Dialogue (r : e.AlbumRoll u) (r' : ∀ i, e.Sheet u i) :=
  SampleSails (diagonal V) (Both V (g.high j).Wide)
    (ink (e.band u g (e.headliner u)) r)
    (fun i => ink (e.artist u i g) (r' i))

/-- The two remaining transfers to request, for a chosen family of
sheets. The second asserts nothing about acquisitions at low, just
crossing. Engagement is not needed in these transfers after crossing
at high is obtained, but harmless to leave available. -/
structure Prompt (r' : ∀ i, e.Sheet u i) : Prop where
  renew {r} : e.CanonStar u g j r → e.Duet u g (g.high j) r r' →
    Kept (g.high j) (e.headliner u) r

  cross {r} : e.CanonLow u g j r → e.Duet u g (g.high j) r r' →
    e.Duet u g (g.strait j) r r'

variable {e u g j} {D : Daylight S}

lemma low_star {m r} (h : e.Low u g j m r) :
    e.Star u g j m r where
  ready := h.ready
  engages := h.engages
  hot := h.hot
  good := {
    earns w := h.good.earns (h.covers _ w)
    sends w s w' := h.good.sends (h.covers _ w) s (h.covers _ w') }

section
variable [Coast] (w : e.OnAir D g) (pos : 0 < j)
  {r' : ∀ i, e.Sheet u i} (roy : ∀ᶠ i in V.f, e.Royalty u i g j (r' i))
  (talk : ∀ {r}, e.CanonStar u g j r → e.Dialogue u g j r r')
include w pos roy talk

lemma high_cross {r} (z : e.CanonStar u g j r) :
    e.Duet u g (g.high j) r r' :=
  sampleHigh (K := e.band u g (e.headliner u))
    (π := diagonal V) (τ := g.high j) (p := u.buttons e.width) (d := fun _ => S.clock.totalDim)
    (r := r) (r' := r') z.ready
    (roy.mono fun _ y => y.ready) z.hot.live
    (roy.mono fun _ y => y.live.mono (w.sky.covers pos)) (talk z)

variable (h : e.Prompt u g j r')
include h

lemma Prompt.high {r} (z : e.CanonStar u g j r) :
    e.High u g j (e.headliner u) r :=
  Star.high z (w.sky.sound_high pos) (h.renew z (high_cross w pos roy talk z))

lemma Prompt.low {r} (z : e.CanonLow u g j r) :
    e.Duet u g (g.strait j) r r' :=
  h.cross z (high_cross w pos roy talk (low_star z))

end

variable {x : Tape u.plate v} {sx : x.Slot H} {k : Gears}

theorem reunion [Solver] [Coast] [Theme.GrowLaw]
    (w : e.OnAir D g) (pos : 0 < j) (warm : u.plate.Warm ⟨S.clock.totalDim, k⟩)
    (z : e.Rehearsal u g j) (paid : ∀ i (b : e.Ground D g i), b.Paid sx j)
    (talk : ∀ {r}, e.CanonStar u g j r → e.Dialogue u g j r (e.book D sx g j))
    (p : e.Prompt u g j (e.book D sx g j)) :
    e.Reunion D sx g j := by
  have roy : ∀ᶠ i in V.f, e.Royalty u i g j (e.book D sx g j i) := by
    filter_upwards [w.ground] with i b
    rw [b.book]
    exact (paid i b).pay
  obtain ⟨r, s⟩ := z.star (w.canon warm)
  refine ⟨z.troupe w pos warm ⟨_, p.high w pos roy talk s⟩, paid, ?_, p.low w pos roy talk⟩
  intro r t
  exact high_cross w pos roy talk ⟨t.ready, t.hot, t.good, t.engages⟩

end Episode
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
