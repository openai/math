module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Maker
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Short.SparkMission
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore

/-!
# Singleton station
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply

namespace Spark

lemma dot_le (p : Spark g) (U : UFrame I) : p.dot U ≤ p.palette U :=
  ⟨Finset.singleton_subset_iff.mpr p.hub_mem, Eventually.of_forall fun _ _ _ => rfl⟩

lemma dot_nonempty (p : Spark g) (U : UFrame I) : (p.dot U).shape.Nonempty :=
  Finset.singleton_nonempty _

lemma dot_slots (p : Spark g) (U : UFrame I) : (p.dot U).shape.slots = p.face.slots := by
  rw [p.slots]
  change Finset.image Prod.fst {p.hub} = _
  simp

lemma Short.dot_ok {p : Spark g} (hp : p.Short) (s : Stage g.d.N) (U : UFrame I) :
    (g.district s I).Eligible U (p.dot U).toRamp :=
  ⟨p.dot_nonempty U, fun a _ => hp.packet U s a⟩

end Spark
end OAI.NumberTheory.Langlands.ArithmeticShtukas
