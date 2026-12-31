module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lodge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Ovation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.PaysOff
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.GOvation.StraightStand
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Short.SparkMission
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Timing
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Voucher

/-!
Salary itinerary through ovation.
-/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]


variable [Serre.Available.{0}]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable [Evaluators K]

variable {G : GGov g L} {D : Depot L}
variable (d : Donor K) (Q : Service g.setup L d.p)
variable (h : Q.GHitch K G (loose g)) (a : Q.film.Tariff D)


variable {d Q h a} {S : Finset Nat.Primes}
variable [Lab.BookLaw] [Theme.GrowLaw] [CableKit]

lemma paysOff (dl : D.Law) (hd : d.p ∉ S)
    (ov : Q.GOvation d S h) (fees : Q.LagLodge a) :
    PaysOff d Q h a := by
  intro p c i hp apt _
  have st := ov.straight_stand fees (hp.straight mainU _ hd) (fresh_turns _)
    (.full (p.stars mainU) p.slots) (width_far c)
  exact reads_wage d Q h a p c dl i st.finale apt rfl st.uniform.pocket

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
