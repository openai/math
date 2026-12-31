module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SalaryThrough
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.ROvation.VocalLimit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour.RushFunds
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SparkPlan
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabWide

/-!
# Velocity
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
variable [MotionKit] {q : Fuel}
include ρ θ l

lemma velocity (law : D.Law) (h : R.Drive D q) (matches_ : Q.MatchesRange d r a o)
    (fair : o.Fair) (hd : d.p ∉ g.S₀) :
    o.Limit d hd := by
  intro b hb
  obtain ⟨M, bound⟩ := ρ.soloLimit θ l law matches_ hb
  refine ⟨M, fun v c k call fit i hi n hn => ?_⟩
  have ok : (v.soloPlan d k).OK := call.fresh.cut call.safe.alcove
  obtain ⟨j, hj⟩ := h.salary_exists ok fit.abs_pal
  have w := h.plain hj
  rw [← fair.through_plain h hi w]
  have base : n • (orth b.face).base ∈ (orth b.face).ctube := by
    rw [Lab.mem_ctube, map_smul]
    exact (Lab.mem_ctube.mp ((orth b.face).tube_subset_ctube ((orth b.face).base_mem))).smul hn.le
  exact (h.central hi.ok).funds_self hi.toAt w.toAt (hi.sync w).le base
    (bound v c k hd call j hj n hn)

end ROvation
end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
