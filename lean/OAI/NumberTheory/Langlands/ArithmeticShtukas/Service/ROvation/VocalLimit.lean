module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.ROvation.Voice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.SlipCoupon
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy

/-!
# Velocity bound at solo pad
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

open scoped MotionKit
variable [MotionKit]
include ρ θ l

lemma soloLimit (law : D.Law) (matches_ : Q.MatchesRange d r a o)
    (hb : b.Short) :
    ∃ M : ℝ, ∀ (v : Vista g K) c k hd, v.Call d k →
      ∀ i, R.Salaried (v.soloPlan d k) b.slot ((b.rotated d k).palette mainU) i →
      ∀ n : ℝ, 0 < n →
      (R.hub D b.face i).Funds (n • (orth b.face).base)
        (M / v.factor d k / n^(g.clock.totalDim / 2))
        (o.pay v c ((b.rotated d k).palette mainU) i d hd (Ξ.refund d hd k)) := by
  obtain ⟨M, stock⟩ := l.stock (spark_lights d.p hb (subset_refl _))
  refine ⟨M, fun v c k hd call i hi n hn => ?_⟩
  have eq := matches_ call.showsSolo hi c hd Spark.rotated_view
    (fun a _ => hb.all_range d a)
  change o.pay v _ _ _ _ _ _ = _ at eq
  rw [eq]
  exact energy ((ρ.soloSlip θ l hb call.showsSolo hi (fun _ => c)).coupon law
    (Eventually.of_forall fun _ w => stock k w call.nonneg) n hn)

end ROvation
end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
