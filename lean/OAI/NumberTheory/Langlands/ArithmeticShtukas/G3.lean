module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Micron
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bureau
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.FlightFactor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WeaveFactor

/-!
# G3: microscopic audits along trajectories

This is a criterion for *motion* of stations. We study agenda
checks in fixed regimes (`Micron.fast`), along yearwise
specialization trajectories (cables). The hypotheses ask for

* the specialization algebra for prepending literal compact
  motion;
* audit through matching actual/local missions.

No uniform mission-choice comparisons over varying donors or
vague continuity of trajectories is required: the audit only
concerns a *common* specialization via the two missions.
Geometry will imply passage through all epochs.

Cuts, rather than gates/pose
errors, are transferred through cables; this lets us use the
precise receipt of the chosen mission.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

open Micron Supply

variable {P Q : Script}

namespace Bureau

variable {W : Type}

abbrev Checks (G : Bureau g W P) (U : UFrame I) (d : District g W I) (x : Ramp g.clock I)
    (a : I → Sigils) (m : (P.theme I).Records) :=
  Agenda.Checks (G.patch d x).agenda U a m.plan

abbrev Takes (G : Bureau g Unit P) (s : Stage g.d.N) (U : UFrame I) :=
  G.Checks U (g.district s I)

end Bureau

/-- Cable supply for motion. -/
structure Winder (g : Config F) (K : Type) (s : Stage g.d.N) (P Q : Script) where
  weave {I J : Type} {U : UFrame I} {V : UFrame J}
    (b : U.Branch V) : (J → s.Packet → TimeGroup K) → TimesCable b P P
  flight {I J : Type} {U : UFrame I} {V : UFrame J}
    (b : U.Branch V) : (J → s.Packet → TimeGroup K) → TimesCable b P Q

namespace Winder

variable (W : Winder g K s P Q)

structure Low : Prop where
  /-- E.g. reel issued yearwise from `b.over` and motion data only. -/
  weave_restage {I J : Type} {U : UFrame I} {V : UFrame J} (b : U.Branch V) h D :
    W.weave (b.restage D) h = W.weave b h
  flight_restage {I J : Type} {U : UFrame I} {V : UFrame J} (b : U.Branch V) h D :
    W.flight (b.restage D) h = W.flight b h
  works {I : Type} {U : UFrame I} {p} :
    g.Weave s U p → (W.weave (.id U) p).Works (.id U)
  flip {I : Type} {U : UFrame I} {p a m n} :
    g.Weave s U p →
    Link (.id U) (W.weave (.id U) p) a m n →
    Link (.id U) (W.weave (.id U) p⁻¹) a n m
  pre {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {p h h' a m m' n} :
    g.Weave s U p → g.Weave s V h → g.Weave s V h' →
    g.WindNear s b ((p ∘ b.base) * h) h' →
    Link (.id U) (W.weave (.id U) p) a m m' →
    Link b (W.weave b h) a m' n →
    Link b (W.weave b h') a m n

variable (S : Finset Nat.Primes) (G : Bureau g Unit P)

variable (R : Bureau g (Acre g K) Q)

/-- To verify `lands` it suffices to verify each of the visit-missions
of the regular ramp. Each is also the specialization of a successful
excursion. The visit after the joined links (weave then flight)
is meant to realize *that exact exposure*. -/
def Recourse (S : Finset Nat.Primes) (W : Winder g K s P Q) (G : Bureau g Unit P)
    (b : U.Branch V)
    (h : J → s.Packet → TimeGroup K)
    (x : Ramp g.clock I) (y : Ramp g.clock J)
    (v : LongVisit g K J)
    (a : I → Sigils) (m : (P.theme I).Records) : Prop :=
  ∃ p k m',
    (∀ j, k j ∘ s.pack = v.k j) ∧ g.Weave s U p ∧
    Link (.id U) (W.weave (.id U) p) a m m' ∧
    let z := g.relagRamp s p x
    let e := Excursion.straight g s I v.d
    e.Exposure S b k z (v.foldRamp y) ∧
    g.WindNear s b h ((p ∘ b.base) * e.drives b k) ∧
    G.Takes s U z a m'

/-- Audit through coincident missions (G3 hypothesis). -/
structure Audit (r : Micron) : Prop extends W.Low where

  paired {I J L : Type} {U : UFrame I} {V : UFrame J} {T : UFrame L}
      {b : U.Branch V} {c : V.Branch T} {h x y a m n}
      {e : Excursion g K s I} {e' : Excursion g K s J} {k z} :
    g.Weave s V h → r.fast U x.shape a →
    Link b (W.weave b h) a m n →
    e.Exposure S (b.trans c) k x z → e'.Exposure S c k y z →
    e.d = e'.d →
    e.drives (b.trans c) k = (h ∘ c.base) * e'.drives c k →
    (G.Takes s U x a m ↔ G.Takes s V y (a ∘ b.base) n)
  lands {I J : Type} {U : UFrame I} {V : UFrame J}
      {b : U.Branch V} {h x y a m n c} :
    g.Flight S s b h c → g.Twine s b h x y →
    g.Variegated s U x → (County.long c).Eligible V y →
    r.fast U x.shape a →
    Link b (W.flight b h) a m n →
    (∀ v ∈ c.visits, Recourse S W G b h x y v a m) →
    R.Checks V (County.long c).district y (a ∘ b.base) n

end Winder
end OAI.NumberTheory.Langlands.ArithmeticShtukas
