module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Itinerary
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Straight

/-!
Nomination of exposure, fees and salary at a donor.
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

abbrev exposes : Exposure Q G c :=
  Q.gMeter h waitLag (fun r => d.frobs (turns g r)) (fun _ => c)

abbrev pays : Fees Q D p c :=
  fun r => a.fee p.face p.face (terrain Q p r) (width c r)

abbrev wage (i : G.Pad mainU) : (salon G D (fullSpark p) i).C.Obj → ℂ :=
  Q.straight d h a (fun _ => c) p i waitLag (turns g)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
