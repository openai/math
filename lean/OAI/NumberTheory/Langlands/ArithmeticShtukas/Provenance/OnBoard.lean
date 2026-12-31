module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Foil
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Motor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Short.SparkMission
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore

/-!
Entry at the singleton.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]

variable {G : GGov g L} {p : Spark g} {i j : G.Pad mainU}

lemma spark_full (hp : p.Short) (hi : G.GApt (p.ramp _) i) :
    Full G p.slot (fullSpark p) i :=
  ⟨hp.packet_pal _ _,hi⟩

lemma allowed_hub (hp : p.Short) : Allowed (hubOnly p) :=
  ⟨⟨Finset.singleton_nonempty _, fun a _ => hp.packet _ _ a⟩,
    ⟨p.slot,Finset.image_singleton Prod.fst p.hub⟩⟩

lemma hub_le (p : Spark g) : hubOnly p ≤ fullSpark p :=
  ⟨Finset.singleton_subset_iff.mpr p.hub_mem, Eventually.of_forall fun _ _ _ => rfl⟩

variable [Serre.Available.{0}] [Theme.GrowLaw]
variable {D : Depot L} {q : Fuel}

lemma enters_hub (l : D.BasicLaw) (high : GUp G q (loose g)) (s : FullLicense G D)
    (hp : p.Short) (hj : G.GApt (hubOnly p).toRamp j) (hi : G.GApt (p.ramp _) i)
    (tj : j.tempo = mainTempo) (ti : i.tempo = mainTempo) :
    OnBoard G D p j i (G.inc D (g.district (loose g) _) (hubOnly p) (fullSpark p) j i) :=
  let b := spark_full hp hi
  enters_inc high l (open_apt high (allowed_hub hp) hj tj)
    (open_apt high (allowed_full b) hi ti) (hub_le p) (expands_hub s b)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
