module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ticker
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Parade.MarchDrum
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Express
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Motor

/-!
# Generic parade across ticker
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

namespace Traffic

variable {u : Traffic R G s} {q : Fuel}
variable {b : U.Branch V} {h : J → s.Packet → TimeGroup K}
    {δ : g.d.Leg → ℝ} {c : LongPlan g K J}

variable {p : Spark g} {i : G.Pad U} {j : G.Pad V}
open _root_.CategoryTheory

namespace Express

variable [Theme.GrowLaw] (w : u.Express D q S)
    (hp : p.Short)
include w hp

lemma ticker_drum (ci : U.CI) (hj : G.GApt (p.ramp J) j) :
    G.Drum (g.district s _) (fun _ => g.district s J) p.slot (ticker U j.tempo)
      (p.palette (U.bindConst V)) (G.tick U j) := by
  have l := location hp hj s
  exact (w.parade (f := (ticker U j.tempo).f) ci Function.bijective_id).drum
    (ticker_steady U l.valid) (hp.packet_pal _ s) rfl (.of_forall fun _ => l)

end Express
end Traffic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
