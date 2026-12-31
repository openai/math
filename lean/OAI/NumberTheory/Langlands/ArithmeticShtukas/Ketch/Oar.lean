module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Reach

/-!
# Schedules with two reads

A common shape for both vertical comparisons:

* old frame U to V (entered the vertical chamber)
* V to V' (an angle parameter)
* V' to the full timeline W.

On the vertical side, finish the given dock leg with a single
ride from V. On the horizontal side, use a line from V', either
extending it back to the start (long) or using a prefix to V' (thin).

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
variable {G H : Hull g E}
variable {B : Buoy G} {v : Voyage U V} {q : Haven g E P σ}
variable {J' M : Type} {V' : UFrame J'} {W : UFrame M}
variable {b : V.Branch V'} {r : Line s V' W}

structure Oar (q : Haven g E P σ) (B : Buoy G) (v : Voyage U V)
    (b : V.Branch V') (r : Line s V' W) where
  T : Spark g → M → Terrain q.scope (fun _ => g.slot q.scope)
  ride : Cruise (B.deck v) (Service.tail (b.trans r.leg)) (shore q.plate W r.W)

namespace Oar

variable (o : Oar q B v b r)

abbrev handle {x : G.Front U} (c : Dock x B v) :=
  c.helix.trans o.ride.helix

abbrev collects (p : Spark g) (j : G.gov.Pad V) :=
  q.a.collect p.face p.face (o.T p) r.W o.ride.shift j

structure Fits (f : B.Fee σ) : Prop where
  steers : o.ride.Open
  receipt {p : Spark g} {j : G.gov.Pad V} :
    p.Short → G.Active p j →
    q.a.Receipt (B.deck v).buttons q.dials g.dimensions p.face p.face (o.T p) r.W o.ride.shift j 1
  reads {p : Spark g} {j : G.gov.Pad V} :
    f.read v.d v.ν p p.face j = o.collects p j

variable {α : Donor K}

def LongPay (h : Sleigh α q G s) (c : Dock (G.deck U) B v)
    (p : Spark g) (i : G.gov.Pad U) : Prop :=
  TwinPay q.plate (h.helix (r.before (v.b.trans b))) (o.handle c)
    q.a p.face (r.T q.scope p) (o.T p) i

def ThinPay {x : G.Front U} (h : Sleigh α q H s) (c : Dock x B v)
    (k : WestPath H x (v.b.trans b)) (p : Spark g) (i : G.gov.Pad U) : Prop :=
  TwinPay q.plate (k.trans (h.helix r)) (o.handle c)
    q.a p.face (r.T q.scope p) (o.T p) i

end Oar

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
