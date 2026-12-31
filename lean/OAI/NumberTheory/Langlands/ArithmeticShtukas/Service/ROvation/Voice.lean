module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vocal

/-!
# Solo admission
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

variable {r : Q.RHitch R} {k : g.d.High → ℤ} {b : Spark g} {p : AbsPlan g K}
    {Ξ : Galaxy g K} {o : Payroll D R Ξ}

namespace ROvation

variable (ρ : Q.ROvation d r) (θ : Q.scope.theta = g.frob d.F) (l : Q.LagLodge a)

omit [Serre.Available] in
private lemma exactLanding :
    Q.landing (.constant d k) ((b.rotated d k).ramp I) =
      fun _ => g.plainLag Q.scope k b.colors := by
  funext i
  exact congrArg (g.plainLag Q.scope k) (funext Spark.rotated_fold)

include ρ θ l

lemma soloSlip (hb : b.Short) (s : p.Shows d k)
    {n i} (hi : R.Salaried p n ((b.rotated d k).palette mainU) i) (μ) :
    Q.RSlip ρ.guide a μ b.face b.face (fun _ => g.plainLag Q.scope k b.colors)
      i (g.clock.vol (p.vista.r - g.d.highLag d.p k)) := by
  have h := s.lit hi.eligible Spark.rotated_view (fun a _ => hb.all_range d a)
  have shelf := ρ.lagShelf θ l h rfl ((b.rotated d k).spot mainU) μ
  have f := shelf.ticket hi.apt
  rw [slotScale_single _ (b.rotated d k).slots, exactLanding] at f
  exact f

end ROvation
end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
