module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Backbeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Refrain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVacWorld

/-!
# Solver on one ring

We now put together the slot system per ring. This will be used the same
for global and private solutions, apart from the reversal condition
and variation of the knobs. We construct the data needed to run the
stationary metric solver; with its output we then play out the session
and update the slots.

Companion to ADS `ttorus`, “From transverse states to a vacuum metric”,
also `tprivate` for the private-disk solve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc hiding box
open scoped Matrix ComplexConjugate Jazz
open Filter R Ricci Horn
open Ell Ell.Mer

variable [Request] [Design] [Block] [Radii.Spec]

abbrev Rig := Lyrics × Strings × Mat

def Rig.Private (x : Rig) := Drum x.2.2

def Rig.Rev (x : Rig) := Lyrics.Rev x.1 ∧ Strings.Rev x.2.1 ∧ Paired true x.2.2

def Rig.Public (x : Rig) := Rig.Private x ∧ Rig.Rev x

variable [Arts] [FourierTheory]

lemma Rig.private_choir : Choir Rig.Private where
  zero := Drum.choir.zero
  line x y t := Drum.choir.line x y t
  closed {s _} h g := Drum.choir.closed (s:=fun n => (s n).2.2)
    (fun p => (h p).mono fun _ t => t.2.2) g

lemma Rig.public_choir : Choir Rig.Public :=
  private_choir.and (Lyrics.choir.prod (Strings.choir.prod (Paired.choir true)))

structure Gig (j : Center) where
  P : Power
  x : Rig

namespace Gig

variable [Ridge] {j : Center}

def trim (c : Gig j) := Lyrics.trim c.x.1

structure Good (c : Gig j) : Prop where
  power : Nearby j c.P
  drum : Rig.Private c.x
  size : Price 0 c.x

def Rev (c : Gig j) := Rig.Rev c.x

structure Moves (c : K → Gig j) : Prop where
  good : ∀ t ∈ delta, (c t).Good
  power : Arc (fun t => (c t).P)
  slot : Arc (fun t => (c t).x)

section
omit [FourierTheory] [Arts]

lemma Good.price_trim {c : Gig j} (h : c.Good) : Price loadVal c.trim :=
  Lyrics.price_trim h.size.1

omit [Ridge] in
lemma Rev.trim {c : Gig j} (h : c.Rev) : c.trim 1 = 0 := h.1.trim

lemma Moves.trim {c : K → Gig j} (h : Moves c) :
    Arc (fun t => (c t).trim) :=
  Lyrics.arc_trim h.slot.1

end

variable [Vortex.Book] (c : Gig j)

def tune := Lyrics.tune j c.P c.x.1

def pack := c.tune.parcel j c.x.2.2

def session (g : ProfileM) (F : Ward.Tensor) : Session j :=
  ⟨c.tune, listen (steady j g), c.tune.detune j g,
   period^2 • listen F, c.x.2.1⟩

variable {c}

lemma Rev.tune (h : c.Rev) : c.tune.Rev := h.1.tune _ _

lemma Rev.reversed (h : c.Rev) : Soft.Reversed c.pack :=
  h.tune.reversed h.2.2 _

variable [Ridge.Valid] [IntegrationTheory] [Soft.LogTheory]

namespace Good

variable (h : c.Good)
include h

lemma full : c.tune.Full c.P := Lyrics.full h.power h.size.1

lemma tune : c.tune.Good := h.full.toGood

lemma packet : Soft.Packet c.pack :=
  h.tune.packed h.size.2.2 h.drum j

lemma sharp : Soft.Sharp c.pack c.tune.shapes (c.tune.currents j) :=
  h.tune.sharp h.size.2.2 j

lemma mass : Soft.mass c.tune.shapes = c.P := h.full.mass

end Good

variable [ArcTheory]

lemma Moves.tune {c : K → Gig j} (m : Moves c) :
    Tune.Moving (fun t => (c t).tune) :=
  Lyrics.moving m.power m.slot.1
    (fun t h => (m.good t h).power) (fun t h => (m.good t h).size.1)

lemma Moves.pack {c : K → Gig j} (m : Moves c) (Z) :
    Arc (fun t => (c t).pack Z) :=
  m.tune.parcel m.slot.2.2 j Z

structure Live (c : Gig j) (w : ℝ) (zone : Set (KV 2)) (p : Pitch)
    (g : ProfileM) (F : Ward.Tensor) : Prop where
  good : c.Good
  beat : Backbeat j w zone c.tune p g
  balance : load c.P p = c.trim
  feed : Feed w zone F

variable [ElemTheory]

def go (c : Gig j) (S : Session j) : Rig :=
  (Lyrics.step j c.P c.x.1 S.song, S.strum, S.thump)

def step (c : Gig j) (g : ProfileM) (F : Ward.Tensor) :=
  go c (c.session g F)

omit [Soft.LogTheory] [Ridge.Valid] in
lemma step_congr {g g' F F'} (e : c.session g F = c.session g' F') :
    c.step g F = c.step g' F' :=
  congrArg (go c) e

namespace Live
open scoped Band Tempo

variable {w zone p g F} (h : c.Live w zone p g F)
local notation "S" => Gig.session c g F
include h

section
omit [Soft.LogTheory] [Ridge.Valid] [IntegrationTheory] [ElemTheory] [ArcTheory]

lemma force : Broadcast 2 (S).forcing F :=
  (cable_listen h.beat.floor h.feed.toCable h.feed.cost).scale 2

private lemma zero_force (z : F = 0) : (S).forcing = 0 :=
  h.force.uniq (z.symm ▸ Broadcast.zero 2)

end

omit [ElemTheory] [ArcTheory] in
lemma outer : Outer j (S).δ w zone g c.pack F where
  floor := h.beat.floor
  state := h.beat.state
  packet := h.good.packet
  page := h.feed.page _ _

variable [Atlas.Geometry]

omit [ElemTheory] [ArcTheory] in
lemma session : (S).Good where
  tune := h.good.tune
  on := h.beat.on
  slow := h.beat.slow
  real := h.beat.cast.real
  near := h.beat.near
  silent :=
    (h.force.fee h.beat.floor h.feed.cost).mono (by price [h.beat.floor.width])
  actual := h.force.real
  symm := h.force.symm h.beat.floor h.feed.toCable
  slot := h.good.size.2.1

omit [ElemTheory] [ArcTheory] [IntegrationTheory] [Soft.LogTheory] [Ridge.Valid] in
lemma session_rev (r : c.Rev) (z : F = 0)
    (m : ∀ Z ∈ collar, Soft.here j g (swap Z) = switch (Soft.here j g Z)) :
    (S).Rev where
  tune := r.tune
  field := h.beat.cast.reverse (fun Z e _ => m Z e)
  forcing := by rw [h.zero_force z]; exact (Paired.choir _).zero
  slot := r.2.1

omit [ElemTheory] [ArcTheory] [Ridge.Valid] [Soft.LogTheory] [IntegrationTheory] in
lemma same {w' z' p' g' F'}
    (h' : c.Live w' z' p' g' F')
    (e : Set.EqOn (Soft.here j g) (Soft.here j g') Soft.buffer)
    (f : Set.EqOn F F' collar) :
    c.session g F = c.session g' F' := by
  have v : g (loc j) = g' (loc j) := by
    simpa only [Backbeat.at_center] using e (show 0 ∈ Soft.buffer from fun _ => by norm_num)
  have b := (h.beat.cast.congr (h:=steady j g')
    (fun _ y => funext fun _ => e (collar_buffer y))).uniq h'.beat.cast
  have s := (h.force.congr f).uniq h'.force
  simp only [Gig.session] at s
  rw [Gig.session,Gig.session,b,s,Tune.detune,Tune.detune,
      show Soft.reading j g = Soft.reading j g' by funext; unfold Soft.reading; rw [v]]

lemma ready : (S).Ready p := h.beat.ready _ _

lemma gain : Price 1 (c.step g F) := by
  have s := h.session
  have a := Lyrics.gain h.good.power h.good.size.1 h.beat.pitch h.balance (s.fidelity h.ready)
  exact ⟨a,s.strum_cost h.ready,s.thump_cost⟩

lemma out : Rig.Private (c.step g F) := h.session.thump

lemma rev (r : c.Rev) (s : (S).Rev) : Rig.Rev (c.step g F) :=
  ⟨r.1.answer h.session.sung (h.session.song_rev s) j c.P,
   h.session.strum_rev s, h.session.thump_rev s⟩

lemma feature : Featured (S).showpiece := h.session.featured

lemma cable : Cable w zone ((S).act g) :=
  (cable_steady h.beat.state).add (h.feature.local_cable h.beat.floor)

lemma cost : Fee zone 0 ((S).act g) :=
  fun Z z ψ => (h.beat.cost z ψ).add ((h.feature.peak Z ψ).mono (by tune_time))

lemma shoal {Z} (z : Price 0 Z) (ψ) :
    Shoal j (S).δ Z ((S).act g Z ψ) := by
  let u := (S).showpiece Z ψ
  let y := Soft.here j g Z
  have pk : Price loudVal u := h.feature.peak _ _
  have t : Price DVal (y - Soft.eta) := h.beat.rough (h.beat.floor.small _ z)
  change Shoal j (c.tune.detune j g) Z (y+u)
  constructor
  · rw [show y+u-Soft.eta = y-Soft.eta + u by abel]
    exact (t.mono (by tune_time)).add (pk.mono (by tune_time))
  · exact fun i a => (h.beat.side z i a).add ((pk _ _).mono (by tune_time))
  intro i
  have base : Price (2*εVal)
      (Soft.potential i y - c.tune.detune j g i - c.tune.optic p i Z) :=
    Tune.optic_shift h.beat.sig z i
  have extra : Price (s 260) (Soft.potential i u) := by
    have a : Price (4*hVal) (u (Soft.fiber i) (Soft.fiber i)) := h.feature.square _ _ i
    unfold Soft.potential; tune_price [a]; tune_time

  rw [show Soft.potential i (y+u) = Soft.potential i y + Soft.potential i u by
        rw [Soft.potential,Matrix.add_apply,neg_add,add_div]; rfl,
      add_sub_right_comm (Soft.potential i y),
      add_sub_right_comm (Soft.potential i y - _),
      ← sub_add_sub_cancel _ (c.tune.optic p i Z)]
  exact ((base.mono (by tune_time)).add (Letters.Size.optic h.good.size.1.2
    h.good.power h.beat.pitch i z)).add extra

lemma room (fp : c.step g F = c.x) :
    Room S g c.pack ((S).act g) F where
  good := h.session
  fp := congrArg (fun x : Rig => x.2.1) fp
  audible := Lyrics.audible h.good.power h.good.size.1 h.session.sung (congrArg Prod.fst fp)
  soft := h.beat.cast
  metric := Session.cast_act h.beat.cast
  force := h.force
  off := h.feature.off j g
  packet := by
    have e : (S).thump = c.x.2.2 := congrArg (fun x : Rig => x.2.2) fp
    rw [← Session.thump_exact, e]
    exact (h.good.tune.packet h.good.drum j).cast

end Live

structure Jam (c : K → Gig j) (w : ℝ) (zone : Set (KV 2)) (p : K → Pitch)
    (g : K → ProfileM) (F : K → Ward.Tensor) : Prop where
  live : ∀ t ∈ delta, (c t).Live w zone (p t) (g t) (F t)
  moves : Moves c
  soft : ∀ Z ∈ zone, Arc (fun t => Soft.here j (g t) Z)
  feed : ∀ Z ∈ zone, ∀ ψ, Arc (fun t => F t Z ψ)

namespace Jam

variable [Atlas.Geometry]
variable {c : K → Gig j} {w zone p g F} (h : Jam c w zone p g F)

include h

omit [ElemTheory] in
lemma session : Session.Moves (fun t => (c t).session (g t) (F t)) := by
  have f := (h.live 0 zero_mem_delta).beat.floor
  have a := h.soft 0 (f.small 0 Price.zero)
  simp only [Backbeat.at_center] at a
  exact {
    good := fun t e => (h.live t e).session
    tune := h.moves.tune
    field := Broadcast.move (fun t e => (h.live t e).beat.cast)
      (fun Z z _ => h.soft Z (f.collar z))
    detune := h.moves.tune.detune a
    forcing := Broadcast.move (fun t e => (h.live t e).force)
      (fun Z z => h.feed Z (f.collar z))
    slot := h.moves.slot.2.1
  }

lemma step : Arc (fun t => (c t).step (g t) (F t)) :=
  ⟨Lyrics.step_moves h.session.tune h.moves.slot.1 h.session.song
      (fun t e => (h.session.good t e).sung),
    h.session.strum,h.session.thump⟩

lemma act (Z) (z : Z ∈ zone) (ψ) :
    Arc (fun t => ((c t).session (g t) (F t)).act (g t) Z ψ) :=
  (h.soft Z z).add (h.session.show_arc Z ψ)

end Jam
end Gig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac
