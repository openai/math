module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Twirls
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tandem.Tail

/-!
# Moving Spark salary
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

def pad (p : Spark g) (h : J → s.Packet → TimeGroup K) (j : G.Pad V) : G.Pad V :=
  letI : Nonempty (G.Pad V) := ⟨j⟩
  Classical.epsilon (G.Here (g.district s J) p.slot j.tempo (p.twirl V h))

def motor (u : Traffic R G s) (D : Depot L) (b : U.Branch V)
    (p : Spark g) (h : J → s.Packet → TimeGroup K) (i : G.Pad U) (j : G.Pad V) :
    (G.hub D p.face i).C ⟶ (G.hub D p.face j).C :=
  (p.roll U V h).tail D (u.weave b h) (g.district s J) p.slot i
    (pad p h j) (p.palette V) j

omit [Serre.Available] in
lemma location (hp : p.Short) (hi : G.GApt (p.ramp I) i) (s) :
    G.Here (g.district s I) p.slot i.tempo (p.palette U) i :=
  ⟨⟨hp.packet_pal U s, hi⟩, rfl⟩

end Traffic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
