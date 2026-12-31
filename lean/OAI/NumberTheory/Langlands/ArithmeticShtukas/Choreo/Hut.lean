module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Claim
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Rise

/-!
# Performances at the stations of an episode

Uniform actual-width poses. Our currency throughout is the
twin-chamber price. Ease of changing the station take, while
keeping exactly the same appointment at the high threshold,
will allow loans of actual-width poses at the low threshold.

This file describes a production spec. A protagonist has only
to dial a pose on *one* station; it isn't necessary to book
any contract over all stations in order to get to the grounds.
No earnings assumed for all tunes abstractly: this is local to
a particular setup (hut) and episode with climate.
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

structure Hut (s : G.Shop) (o : Outpost B) (l : S.Scope o.p) where
  x : Tailor o.sys
  win : Window x.a
  ask {y} : Terrain l y → (B.script S o.sys).Request
  still (w : ℝ) (r : (B.script S o.sys).Record) (A : Tokens) (X : B.N.op) :
    (show Sight s o.sys from ⟨x, win.view w, r, A, X⟩).Film w

namespace Hut

variable (u : Hut s o l)

abbrev plate : Plate l G.costumer (B.script S o.sys) :=
  ⟨u.x.actor s, u.win, u.ask⟩

abbrev rush := u.plate.film

abbrev studio (w : I → ℝ) : Stereo.Studio s (fun _ : I => o.sys) :=
  fun i => ⟨u.x, u.win.view (w i)⟩

abbrev years (w : I → ℝ) := u.rush.years w
abbrev buttons (w : I → ℝ) := u.plate.buttons w

variable (U : UFrame I) (w : I → ℝ) (m : ((B.script S o.sys).theme I).Records)

abbrev career (t : Twin) : Career s U (fun _ => o.sys) :=
  ⟨u.studio w, m, t.face⟩

abbrev film (t : Twin) : (u.career U w m t).Film w :=
  fun i => u.still _ (m i)

variable [Serre.Available.{0}]

abbrev Rolls := Recipe U ((u.years w).lamp m) (Plaque S)

variable [VelocityKit.{0}]

abbrev Playing (g : Tune l a) (j : ℚ) (T : I → Terrain l fun _ => a)
    (t : Terrain l fun _ => a) (σ : Strait g.pair) (r : u.Rolls U w m) :=
  Plays (u.career U w m g.pair) (u.buttons w) (fun _ => S.clock.totalDim)
    σ (g.high j) ((g.dial j).price t) T (g.dial j).b (u.film U w m g.pair) r

section
variable (g : Tune l a) (j : ℚ) (T : I → Terrain l fun _ => a) (t : Terrain l fun _ => a)
  (σ : Strait g.pair)

open Classical in
/-- Select a performance if possible. This is independent of deck.
No synchronization of such choices upon enlarging the deck is intended. -/
def roll : u.Rolls U w m :=
  if h : ∃ r, u.Playing U w m g j T t σ r then h.choose else ⟨fun _ _ _ => ⊥⟩

variable {u U w m g j T t σ}

theorem playing_roll (h : ∃ r, u.Playing U w m g j T t σ r) :
    u.Playing U w m g j T t σ (u.roll U w m g j T t σ) := by
  rw [roll, dite_eq_left h]
  exact h.choose_spec

end

end Hut

variable [Serre.Available.{0}] [VelocityKit.{0}]

namespace Episode
variable (e : Episode l a V) (u : Hut s o l) (g : Tune l a) (j : ℚ)

abbrev Low (m) :=
  u.Playing (stage V) e.width m g j e.terrain e.t (g.strait j)

abbrev High (m) :=
  u.Playing (stage V) e.width m g j e.terrain e.t (g.high j)

abbrev low (m) :=
  u.roll (stage V) e.width m g j e.terrain e.t (g.strait j)

abbrev high (m) :=
  u.roll (stage V) e.width m g j e.terrain e.t (g.high j)

/-- Free choice of take. -/
def Whole := ∀ {d m}, e.Open u.rush g d m → ∃ r, e.Low u g j m r

/-- Desired stage credentials. -/
structure Troupe : Prop where
  canon : e.Open u.rush g {(e.canon u.rush).card} (e.canon u.rush).data
  plays {d m} : e.Open u.rush g d m → ∃ r, e.High u g j m r
  spreads {d m r} : e.Open u.rush g d m → e.Low u g j m r → e.Whole u g j
  inclines {d m d' n} : e.Step u.rush g d m d' n →
    (u.years e.width).Incl (stage V) (u.buttons e.width) (fun _ => S.clock.totalDim)
      g.pair.face m n 1
  stepHigh {d m d' n r r'} : e.Step u.rush g d m d' n →
    e.High u g j m r → e.High u g j n r' →
    RiseCross (u.years e.width) g.pair.face m n (g.high j).Wide r r'
  uniform (A : Deck (stage V) → ((B.script S o.sys).theme (StageIdx J)).Records → Prop) :
    (∀ {d m d' n}, e.Step u.rush g d m d' n → (A d m ↔ A d' n)) →
    ∀ {d m}, e.Open u.rush g d m →
      (A d m ↔ A {(e.canon u.rush).card} (e.canon u.rush).data)
  step {d m d' n r r'} : e.Step u.rush g d m d' n →
    e.Low u g j m r → e.Low u g j n r' →
    RiseCross (u.years e.width) g.pair.face m n (g.strait j).Wide r r'

variable {e u g j}

lemma Whole.low (h : e.Whole u g j) {d m} (z : e.Open u.rush g d m) :
    e.Low u g j m (e.low u g j m) :=
  Hut.playing_roll (h z)

lemma Troupe.high (h : e.Troupe u g j) {d m} (z : e.Open u.rush g d m) :
    e.High u g j m (e.high u g j m) :=
  Hut.playing_roll (h.plays z)

lemma Troupe.primary (h : e.Troupe u g j) (eq : g.strait j = g.high j) :
    e.Whole u g j := by
  intro d m z
  unfold Low
  rw [eq]
  exact h.plays z

end Episode

/-- Stage service for all episodes aired at a hut, with fixed daylight. -/
def Scala (D : Daylight S) (u : Hut s o l) : Prop :=
  ∀ {a J} {V : UFrame J} {e : Episode l a V} {g j},
    e.OnAir D g → 0 < j → e.Troupe u g j

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
