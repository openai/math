module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Sleigh
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Routes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Pilot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Buoy
public import OAI.NumberTheory.Langlands.LatticeModifications.Daybreak

/-!
# Hanger arrangement and legacy year light

The old actor has a gallery key and supplies illuminated eras on
each short horizontal colored spark. This local hypothesis applies
also on a widened legacy station.

-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open LatticeModifications Supply Emission

variable {I : Type} {U : UFrame I} {S : Theme I}
variable {L : Ac.{0}} [Tensor L]
variable {x : Years L S} {b : x.Buttons} {s : ℕ → ℕ}
variable {A : S.Patch} {f : Face} {i : S.Pad U}

lemma pal_eq (h : A.Apt f f i) : i.pal = f :=
  le_antisymm h.pal.2 h.pal.1

/-- Light at the singleton old Year tray comes from Dawn. -/
lemma born (d : x.Dawn U b s A f) (h : A.Apt f f i) :
    x.Age U b s {i.card} f i.data := by
  have hu : ({i.card} : Supply.Deck U).Under f :=
    ⟨h.valid, Finset.singleton_nonempty _, by
      simpa only [Finset.mem_singleton, forall_eq] using! d.nonempty.mono h.pal.1, by
      simpa only [Finset.mem_singleton, forall_eq] using! h.pal.2⟩
  refine d.age hu h.works d.nonempty ?_
  simpa only [Supply.Deck.Covers, Finset.mem_singleton, forall_eq] using! h.pal.1

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable (W : Hanger g) (S : Finset Nat.Primes) (s : Stage g.d.N)

/-- Horizontal scene at the Hanger GGov. Stationary actor. -/
abbrev hull : Hull g W.foundry.costumer where
  script := (W.G S s).script
  bureau := (W.G S s).bureau
  actor := W.hall.actor (W.glook S s)
  view := (W.glook S s).v

abbrev post := Emission.bareDepot W.bg.N.op .direct

/-- A donor with a tariff, over the background world. -/
structure Chandler where
  d : Donor W.T.K
  away : d.p ∉ g.S₀
  polished : (W.act d away).Polished
  fare : (W.Q d away).film.Tariff (post W)

namespace Chandler

variable {W} (c : Chandler W)

abbrev actual := W.act c.d c.away
abbrev Q := W.Q c.d c.away

abbrev haven : Haven g W.foundry.costumer c.d.p .direct where
  script := c.Q.script
  scope := c.Q.scope
  plate := c.actual.plate c.polished W.shop c.Q.scope
  dials := c.Q.dials
  a := c.fare

abbrev chart := W.gHitch S s c.d c.away

abbrev stern (k : s.Packet → ℤ) :=
  W.pspec S s (W.τ s) c.d c.away (c.d.frobs k)

abbrev bow (w : ℝ) := W.visa c.d w

abbrev blade (k : s.Packet → ℤ) (w : ℝ) :=
  (c.bow w).leg (W.gdress S s) (c.stern S s k)

variable {s}

abbrev board (r : Line s U V) (j : Rush.StageIdx J) :=
  c.bow (r.W j.1)

abbrev launch (r : Line s U V) (j : Rush.StageIdx J) :=
  c.stern S s (r.k j.1)

variable (s)

/-- Trajectory available on a line with arbitrary lags.
Realizes the hitch by tours. See `Fire` for readiness. -/
def ride : Sleigh c.d c.haven (hull W S s) s where
  h := c.chart S s
  cruise r := ⟨fun i => W.hall.tour (W.gdress S s)
    ((Service.tail r.leg).over i) (c.board r) (c.launch S r)⟩

abbrev schuss (r : Line s U V) := (c.ride S s).helix r

open WireSys

/-- Raw cut lift. -/
lemma slides (r : Line s U V) (i) {X} (x : ((hull W S s).deck U).sys i |>.pred X) :
    ((c.schuss S s r).twist i).rel x
      (fun j => (c.blade S s (r.k j.1) (r.W j.1)).sp x) :=
  (W.hall.tour_tracks (W.gdress S s) (c.board r) (c.launch S r)).mpr
    (facet_own _ _ _)

/-- On realizable lines (including additional steps after a width draw),
the intended tours from horizontal to endpoint are available. -/
def Banked : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J} (r : Line s U V)
    (t : I → Multiplier),
    r.Realizes t →
    ∀ᶠ i in U.f, W.hall.Baked (W.gdress S s) ((Service.tail r.leg).over i)
      (c.board r) (c.launch S r)

end Chandler

/-- Legacy station hardware for this horizontal patch system.
A single actor at a single view is used across all its Years. -/
abbrev Skipper := Master (W.gsys S s)

/-- Regular legacy. We will use a different one in the short comparison. -/
abbrev coach : Skipper W S s := ⟨(W.glook S s).y, ()⟩

variable {W S s} (z : Skipper W S s)

abbrev Skipper.actor := z.y.actor W.shop

abbrev Skipper.deck (U : UFrame I) : (hull W S s).Front U :=
  ⟨fun _ => z.actor, fun _ => z.v, fun _ => default⟩

namespace Skipper

/-- Light requirement: a gallery key, and Dawn on horizontal patches. -/
structure Lamp : Prop where
  key : z.y.Key W.shop
  dawn {I : Type} (U : UFrame I) {p : Spark g} :
    p.Short →
    (z.deck U).years.Dawn U (z.deck U).buttons g.dimensions
      ((hull W S s).patch p) p.face

variable {z}

theorem Lamp.age (b : z.Lamp) {p : Spark g} {i : (W.G S s).Pad U}
    (hp : p.Short) (hi : (hull W S s).Active p i) :
    (z.deck U).years.Age U (z.deck U).buttons g.dimensions {i.card} p.face i.data :=
  born (b.dawn U hp) hi

end Skipper
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
