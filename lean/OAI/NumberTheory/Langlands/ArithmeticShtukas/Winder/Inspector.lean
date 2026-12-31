module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Flyable
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Micron.ReelSplice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.G3

/-!
# Horizontal missions for the G3 audit

An inspection system, indexed by donors. To verify transfer along
motion cables we may provide the following data.

* Exposure cables and visit cables taking plans to the donor
  campaign. At a donor the test takes the high turns and folded
  palette.
* Composition of reels at coincident motions.
* At a microscopic speed, passage can be tested on missions:
  an exposure characterizes generic passage; all visits
  together suffice for long regular passage.

This does not mention coefficient years, optics, menus or age.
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

namespace Winder

/-- Inspector at a donor. -/
structure Inspector (g : Config F) (K : Type) (s : Stage g.d.N) (P Q : Script) where
  script : Script
  probe {I J : Type} {U : UFrame I} {V : UFrame J}
    (b : U.Branch V) : (J → s.Packet → TimeGroup K) → TimesCable b P script
  visit {I : Type} (U : UFrame I) : TimesCable (.id U) Q script
  test {I : Type} (U : UFrame I)
    (k : I → g.d.High → ℤ) (y : Ramp g.clock I)
    (a : I → Sigils) (m : (script.theme I).Records) : Prop

variable (W : Winder g K s P Q)

/-- In addition to the composition laws in `Low`. -/
def Preflight (S : Finset Nat.Primes) : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {p h h'},
    g.Weave s U p → g.Flyable S s b h → g.Flyable S s b h' →
    g.WindNear s b ((p ∘ b.base) * h) h' →
    ReelSplice (.id U) (W.weave (.id U) p) (W.flight b h) (W.flight b h')


structure Inspected (S : Finset Nat.Primes) (G : Bureau g Unit P)
    (R : Bureau g (Acre g K) Q) (r : Micron) (D : Donor K → Inspector g K s P Q) : Prop where

  probe {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V}
      {e : Excursion g K s I} {k x y} :
    e.Exposure S b k x y →
    let i := D e.d
    let C := i.probe b (e.drives b k)
    C.Works b ∧ ∀ {a m n}, r.fast U x.shape a → Link b C a m n →
      (G.Takes s U x a m ↔ i.test V (fun j => k j ∘ s.pack) y (a ∘ b.base) n)

  visit {I : Type} {U : UFrame I} {c : LongPlan g K I} {x a m} :
    (County.long c).Eligible U x → r.fast U x.shape a →
    (∀ v ∈ c.visits,
      let i := D v.d
      ∀ n, Link (.id U) (i.visit U) a m n → i.test U v.k (v.foldRamp x) a n) →
    R.Checks U (County.long c).district x a m

  turn {I J L : Type} {U : UFrame I} {V : UFrame J} {T : UFrame L}
      {b : U.Branch V} {c : V.Branch T}
      {h} {e : Excursion g K s I} {e' : Excursion g K s J} {k x y z} :
    g.Weave s V h →
    e.Exposure S (b.trans c) k x z → e'.Exposure S c k y z → e.d = e'.d →
    e.drives (b.trans c) k = (h ∘ c.base) * e'.drives c k →
    let i := D e.d
    ReelSplice b (W.weave b h) (i.probe c (e'.drives c k))
      (i.probe (b.trans c) (e.drives (b.trans c) k))

  spot {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {q} :
    g.Soars S s b q →
    let i := D q.d
    ReelSplice b (W.flight b q.motion) (i.visit V) (i.probe b q.motion)

end Winder
end OAI.NumberTheory.Langlands.ArithmeticShtukas
