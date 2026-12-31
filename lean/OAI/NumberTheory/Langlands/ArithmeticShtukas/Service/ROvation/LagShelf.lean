module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.RShelf
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.ROvation.RStand

/-!
# Regular wage appointment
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

variable {r : Q.RHitch R}
variable {b : U.Branch V} {v : LongVisit g K I} {c : County g K I} {δ : g.d.Leg → ℝ}

lemma ROvation.lagShelf (p : Q.ROvation d r) (θ : Q.scope.theta = g.frob d.F)
    (l : Q.LagLodge a)
    (hv : c.LitBerth U x v δ) (vd : v.d = d)
    (spot : SpotLit U A x) (μ : I → Multiplier) :
    Q.RShelf p.guide a c U μ x A (Q.landing v x) (slotScale (g.clock.vol δ)) :=
  p.stand θ l hv vd spot (Eventually.of_forall (Draw.tendsto U μ))

end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
