module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Nominate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Collect

/-!
Salary itinerary from final eligibility.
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
variable (p : Spark g) (c : Multiplier)

/-- Salary itinerary at a donor, at any reading station
of the prescribed speed. -/
def PaysOff :=
  ∀ (p : Spark g) (c : Multiplier) (i : G.Pad mainU),
    p.Short → G.GApt (p.ramp _) i → i.tempo = mainTempo →
    Reads Q.film D (G.coupon _) Q.dials g.dimensions p.face (terrain Q p) (width c)
      (exposes d Q h c) i (pays d Q a p c) (wage d Q h a p c i)

variable [Lab.BookLaw] [Theme.GrowLaw] [CableKit]

lemma reads_wage (dl : D.Law) (i : G.Pad mainU)
    {A} {β γ r}
    (finale : Q.film.Finale β γ (G.coupon _) Q.dials g.dimensions A p.face
      (terrain Q p) (width c) (exposes d Q h c) r)
    (hi : A.Fits β p.face p.face i)
    (r1 : r p.face = 1)
    (fees : a.Pocket takes p.face p.face (terrain Q p) (width c)) :
    Reads Q.film D (G.coupon _) Q.dials g.dimensions p.face (terrain Q p) (width c)
      (exposes d Q h c) i (pays d Q a p c) (wage d Q h a p c i) :=
  reads_collect dl finale hi r1 fees

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
