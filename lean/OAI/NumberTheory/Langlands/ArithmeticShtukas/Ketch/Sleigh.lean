module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Stove
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Cruise
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Sounding

/-!
# Horizontal scene and trajectory data

These are just carriers for a stationary costume, a plate with
tariff, and a hitch realized by tours. Using them, we can do the
horizontal side of the payout calculation without depending on
specific geometry or kit assumptions about it.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory LatticeModifications Supply Emission Rush Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {s : Stage g.d.N} {P : Nat.Primes}
  {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}

variable {E : Costumer L} {σ : Seal.Mode}

structure Hull (g : Config F) (E : Costumer L) where
  script : Script
  bureau : Bureau g Unit script
  actor : Costume E script
  view : actor.View

namespace Hull

variable (G : Hull g E)

abbrev gov : GGov g L where
  script := G.script
  bureau := G.bureau
  year := G.actor.year G.view
  buttons := G.actor.buttons G.view

abbrev deck (U : UFrame I) : Deck E (G.script.theme I) U :=
  ⟨fun _ => G.actor, fun _ => G.view, fun _ => default⟩

end Hull

structure Haven (g : Config F) (E : Costumer L) (P : Nat.Primes) (σ : Seal.Mode) where
  script : Script
  scope : g.setup.Scope P
  plate : Lander.Plate scope E script
  dials : plate.film.Dials
  a : plate.film.Tariff (bareDepot L σ)

abbrev Haven.service (q : Haven g E P σ) : Service g.setup L P where
  scope := q.scope
  script := q.script
  film := q.plate.film
  dials := q.dials

structure Sleigh (d : Donor K) (q : Haven g E P σ) (G : Hull g E) (s : Stage g.d.N) where
  h : q.service.GHitch K G.gov s
  cruise {I J : Type} {U : UFrame I} {V : UFrame J} (r : Line s U V) :
    Cruise (G.deck U) (Service.tail r.leg) (shore q.plate V r.W)

namespace Sleigh

variable {d : Donor K} {q : Haven g E P σ} {G : Hull g E} (x : Sleigh d q G s)

structure Ready : Prop where
  stove : Stove (Q := q.service) d x.h q.a
  rides {I J : Type} {U : UFrame I} {V : UFrame J} {r : Line s U V}
      {c : I → Multiplier} :
    r.Realizes c → (x.cruise r).Open ∧ (x.cruise r).shift = r.move (Q := q.service) d x.h

abbrev helix (r : Line s U V) := (x.cruise r).helix
abbrev Trial := q.service.Trial d x.h q.a
abbrev tips := q.service.tips d x.h q.a

abbrev wage (r : Line s U V) (p : Spark g) (i : G.gov.Pad U) :=
  r.charge (Q := q.service) d x.h q.a p i

end Sleigh

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
