module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.GOvation.StraightStand
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Short.SparkMission
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore

/-!
# Through another reading branch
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

namespace Service

variable {d : Donor K} {Q : Service g.setup L d.p} {a : Q.film.Tariff D}
variable {x : Ramp g.clock I} {A : Face}

namespace GOvation

variable {h : Q.GHitch K G s} (p : Q.GOvation d S h) (l : Q.LagLodge a)
variable {b : U.Branch V} {e : Excursion g K s I} {z : s.Packet → TimeGroup K}
    {k : J → s.Packet → ℤ} {y : Ramp g.clock J}
include p l

variable {M : Type} {Z : UFrame M}

lemma extraSlip (hd : d.p ∉ S)
    {t : Spark g} (hp : t.Short) {i} (hi : G.GApt (t.ramp I) i)
    (hk : Lags.Fresh b k) (c : I → Multiplier) (n : (Draw.frame V).Branch Z) :
    Q.pureSlip d p.guide a t i b k ((Draw.after V).trans n)
      (Draw.width (c ∘ b.base) ∘ n.base) 1 := by
  have far : (Draw.after V).Far (Draw.width (c ∘ b.base)) :=
    Eventually.of_forall (Draw.tendsto _ _)
  exact (p.straight_stand l (hp.straight U s hd) hk
    (.full (t.stars U) t.slots) (far.post n)).slip hi

end GOvation
end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
