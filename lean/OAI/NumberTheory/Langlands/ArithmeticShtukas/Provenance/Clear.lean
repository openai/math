module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Afternoon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Clarity
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Anchor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.GOvation.StraightStand
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Short.SparkMission
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Timing

/-!
Exposure is unambiguous.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open _root_.Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]


variable [Serre.Available.{0}]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable [Evaluators K]

variable {G : GGov g L} {D : Depot L}
variable (d : Donor K) (Q : Service g.setup L d.p)
variable (h : Q.GHitch K G (loose g)) (a : Q.film.Tariff D)

variable {d Q h a} {S : Finset Nat.Primes}
variable [Theme.GrowLaw] [CableKit]

lemma clear (dl : D.Law) (hd : d.p ∉ S)
    (ov : Q.GOvation d S h) (fees : Q.LagLodge a) (c) :
    ClearShot G D Q c (exposes d Q h c) := by
  intro p hp i hi
  have st := ov.straight_stand fees (hp.straight mainU _ hd) (fresh_turns _)
    (.full (p.stars mainU) p.slots) (width_far c)
  exact sharp dl st.finale hi.apt

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
