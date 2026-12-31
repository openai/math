module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Lens
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Claim
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Movie
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Poll.Current

/-!
# Halyard

Ledger for a VHS pact. Keep one year-independent appointment per
orientation/aperture; as recipe choose *any* winner (Choreo Claim)
at this appointment. The recipe thus selected doesn't depend on
deck or on the Earth trajectory used to prove existence of a winner.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open ArithmeticIntersections
open LatticeModifications Supply Costume Filter
open scoped Ac
open VHS Rush Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {W : Hanger g} {S : Finset Nat.Primes} {s : Stage g.d.N}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Stereo Cuisine
open VHS.Pact (career)

/-- Year-independent appointment selector. -/
structure Halyard (W : Hanger g) (S : Finset Nat.Primes) (s : Stage g.d.N) where
  e : Gear g
  b : Spark g
  meet : Bool → ℚ → Meeting g.setup (fun _ : Unit => W.gsys S s)

namespace Halyard

variable (M : Halyard W S s) (ι : Bool) (a : ℚ) (U : UFrame I)
  (x : Craft W S s) (u : I → x.View) (m : ((W.G S s).script.theme I).Records)

abbrev flag (I : Type) : Meeting g.setup (fun _ : I => W.gsys S s) :=
  (M.meet ι a).next fun _ => (M.meet ι a).run ()

abbrev line := strait M.b ι M.e.t a

abbrev Receipt :=
  Choreo.Claim (career M.b ι U x u m) (x.buttons W.shop u) (sequence g)
    (M.line ι a) (M.line ι a) (charge M.b ι a) (charge M.b ι a) (M.flag ι a I)

def pact : VHS.Pact W S s where
  toGear := M.e
  issue U x u := ⟨fun m ι a =>
    letI : Nonempty (Choreo.Score (career M.b ι U x u m)) := ⟨⟨fun _ _ _ => ⊥⟩⟩
    Classical.epsilon (M.Receipt ι a U x u m)⟩

abbrev score := (M.pact.issue U x u).recipe m ι a

variable {M ι a U x u m}

lemma score_wins (h : ∃ r, M.Receipt ι a U x u m r) :
    M.Receipt ι a U x u m (M.score ι a U x u m) :=
  Classical.epsilon_spec h

variable {h : Stage g.d.N} {hs : h.size < g.d.N} {c : Cumulus W S h hs}
variable {M : Halyard W S (h.next hs)}
  {x y : Craft W S (h.next hs)} {u : I → x.View} {v : J → y.View}
  {d : Deck U} {m : ((W.G S (h.next hs)).script.theme I).Records}

structure Raised (M : Halyard W S (h.next hs)) (c : Cumulus W S h hs) : Prop where
  light : c.Light
  ready : M.e.Ready M.b
  exists_receipt {I : Type} {U : UFrame I} {x} :
    c.d.Crew x → ∀ u {d : Deck U} {m}, Here M.b (W.G S (h.next hs)) d m →
    ∀ ι {a}, 0 < a → ∃ r, M.Receipt ι a U x u m r

namespace Raised
variable (k : M.Raised c)
include k

lemma receipt (hx : c.d.Crew x) (u : I → x.View)
    (t : Here M.b (W.G S (h.next hs)) d m) (ι : Bool) (ha : 0 < a) :
    M.Receipt ι a U x u m (M.score ι a U x u m) :=
  score_wins (k.exists_receipt hx u t ι ha)

lemma rings : M.pact.Rings M.b c.d :=
  fun t ι _ ha => ⟨_, fun hx u => (k.receipt hx u t ι ha).resonates⟩

lemma moorage : Moorage M.b c.d :=
  k.light.moorage k.ready.zone.short

lemma current (hx : c.d.Crew x) :
    (M.pact.issue U x u).Current M.b M.pact.t (x.buttons W.shop u) where
  ready t ι := (k.receipt hx u t ι one_pos).ready
  active t ι a ha := (k.receipt hx u t ι ha).active
  price t ι a ha := by
    have e : fee M.b ι a = fun q => Almanac.budget (charge M.b ι a q) := by
      funext q z
      unfold fee Worth.mass
      rw [inf_idem]
      exact mul_comm ..
    rw [e]
    exact (k.receipt hx u t ι ha).good

variable (mov : Movie W.shop)
include mov

lemma lift_sails (hx : c.d.Crew x) (hy : c.d.Crew y)
    {r : U.Branch V} (f : Ferry x u y v r) (ok : f.OK)
    (t : Here M.b (W.G S (h.next hs)) d m) (ι : Bool) (ha : 0 < a)
    [TicketKit] :
    let n := m.pull r.base
    ∀ p, Tide.Sails (P := (f.shift W.shop).calendar.harbor (xy M.b ι).face m n)
      p (M.line ι a).Wide (M.pact.ink M.b ι U x u m a) (M.pact.ink M.b ι V y v n a) := by
  intro n p
  have l := (k.receipt hx u t ι ha)
  have h := (k.receipt hy v (t.play r.playback) ι ha)
  have fare := k.light.sail hx hy ok
  exact l.resonates.sail (L := career M.b ι V y v n)
    (mov.beacon.remote
      (fare.step (k.moorage.air hx hy f ok t (visible_xy ..))) l.broker h.resonates
      (fare.pact ((M.meet ι a).run ()) _)).1

lemma rise_sails (hx : c.d.Crew x) {e n}
    (t : Rise M.b (W.G S (h.next hs)) d m e n) (ι : Bool) (ha : 0 < a) :
    Tide.Rise U (xy M.b ι).face m (xy M.b ι).face n ∧
    Tide.RiseSails (M.line ι a).Wide (M.pact.ink M.b ι U x u m a)
      (M.pact.ink M.b ι U x u n a) := by
  have ag := (t.incl (k.moorage.lit U hx u) (visible_xy M.b ι)).aug
  have rise := Tide.Rise.mk ag.face ag.slots ag.enlarges
  exact ⟨rise, mov.elevator.remote rise
    (k.receipt hx u t.src ι ha).resonates (k.receipt hx u t.tgt ι ha).resonates .refl⟩

end Raised
end Halyard
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
