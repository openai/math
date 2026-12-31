module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Express.TickerDrum
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Motor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Parade.ProxyMove

/-!
# Express proxy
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

abbrev tickMotor (u : Traffic R G s) (D : Depot L) (p : Spark g) (i : G.Pad U)
    (j : G.Pad V) :=
  u.motor D (podium U V) p 1 i (G.tick U j)

abbrev Faster (u : Traffic R G s) (D : Depot L) (p : Spark g) (i : G.Pad U)
    (j : G.Pad V) (x : (G.hub D p.face i).C.Obj) (y : I → (G.hub D p.face j).C.Obj) :=
  G.Proxy D (ticker U j.tempo) p.face (G.tick U j) ((u.tickMotor D p i j).h.obj x) y

lemma Express.faster [Theme.GrowLaw] [Price.InitialAPI] [Lab.BookLaw]
    (w : u.Express D q S) (hp : p.Short) (ci : U.CI)
    (hj : G.GApt (p.ramp J) j) (x) :
    ∃ y, u.Faster D p i j x y :=
  (w.parade (f := (ticker U j.tempo).f) ci Function.bijective_id).proxy_exists
    (w.ticker_drum hp ci hj) _

end Traffic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
