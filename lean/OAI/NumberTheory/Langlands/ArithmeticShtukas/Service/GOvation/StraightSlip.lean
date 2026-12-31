module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.GOvation.StraightStand
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Short.SparkMission
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore

/-!
# Straight claims under a fresh lag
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

variable (hd : d.p ∉ S) {t : Spark g} {i j : G.Pad U}
include hd

lemma straight_draw (hp : t.Short) (hk : Lags.Fresh b k) (c : J → Multiplier) :
    a.Stand p.guide G.buttons Q.dials g.dimensions (G.gPatch (t.ramp I))
      (t.ramp I).shape (t.ramp I).shape
      (b.trans (Draw.after V))
      (fun j => d.frobs (k ((Draw.after V).base j)))
      (g.lagSites Q.scope k ((t.ramp I).reindex b.base) ∘ (Draw.after V).base)
      (Draw.width c) (fun _ => 1) := by
  have far : (Draw.after V).Far (Draw.width c) := Eventually.of_forall (Draw.tendsto _ _)
  exact p.straight_stand l (c := Draw.after V) (w := Draw.width c) (hp.straight U s hd)
    hk (.full (t.stars U) t.slots)
    far

lemma straight_slip (hp : t.Short) (hi : G.GApt (t.ramp I) i)
    (hk : Lags.Fresh b k) (c : J → Multiplier) :
    Q.GSlip p.guide a b (fun j => d.frobs (k j)) c t.face t.face
      (fun j => g.plainLag Q.scope (k j ∘ s.pack) t.colors) i 1 :=
  (p.straight_draw l hd hp hk c).slip hi

open Lab
variable [Theme.GrowLaw] [BookLaw] [CableKit] [Price.InitialAPI] (w : D.Law)

include w

lemma straight_through (hp : t.Short) (hi : G.GApt (t.ramp I) i)
    (hk : Lags.Fresh b k) (c : I → Multiplier) :
    (G.hub D t.face i).Through (orth t.face).base (Q.straight d h a c t i b k) :=
  (p.straight_slip l hd hp hi hk (c ∘ b.base)).receipt.through w

omit [Price.InitialAPI] in
lemma straight_walk (hp : t.Short) (hi : G.GApt (t.ramp I) i)
    (hj : G.GApt (t.ramp I) j) (time : i.tempo ≤ j.tempo)
    (hk : Lags.Fresh b k) (c : I → Multiplier) :
    (D.walk (G.years I) (G.gPatch (t.ramp I)) t.face t.face i j).pull
        (Q.straight d h a c t j b k) = Q.straight d h a c t i b k :=
  (p.straight_draw l hd hp hk (c ∘ b.base)).counter.walk w hi hj time

end GOvation
end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
