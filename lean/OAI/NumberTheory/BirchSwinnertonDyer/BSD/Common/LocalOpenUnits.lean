module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
public import Mathlib.Topology.Algebra.IsOpenUnits

/-!
# Open units of local integers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Topology

namespace BSD.Common

variable {A B : Type*} [Monoid A] [Monoid B] [TopologicalSpace A] [TopologicalSpace B]

lemma isOpenEmbedding_unitsMap (f : A →* B) (hf : IsOpenEmbedding f) :
    IsOpenEmbedding (Units.map f) := by
  constructor
  · have h := hf.isEmbedding
    have h' := MulOpposite.opHomeomorph.isEmbedding.comp
      (h.comp MulOpposite.opHomeomorph.symm.isEmbedding)
    exact Units.isEmbedding_embedProduct.of_comp_iff.mp
      ((h.prodMap h').comp Units.isEmbedding_embedProduct)
  · have e : Set.range (Units.map f) = Units.val ⁻¹' Set.range f ∩
        (fun y => Units.val y⁻¹) ⁻¹' Set.range f := by
      ext y
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨⟨_,rfl⟩,_,rfl⟩
      · rintro ⟨⟨a,ha⟩,b,hb⟩
        change f b = ↑y⁻¹ at hb
        exact ⟨⟨a,b,hf.injective (by simp [ha,hb]),hf.injective (by simp [ha,hb])⟩,
          Units.ext ha⟩
    rw [e]
    exact (hf.isOpen_range.preimage Units.continuous_val).inter
      (hf.isOpen_range.preimage (MulOpposite.continuous_unop.comp
        Units.isEmbedding_embedProduct.continuous.snd))

lemma isOpenUnits_of_embedding [IsOpenUnits B] (f : A →* B) (hf : IsOpenEmbedding f) :
    IsOpenUnits A :=
  ⟨hf.of_comp _ (IsOpenUnits.isOpenEmbedding_unitsVal.comp (isOpenEmbedding_unitsMap f hf))⟩

variable (F : Type*) [NormedField F] [IsUltrametricDist F]

lemma isOpenEmbedding_localInt : IsOpenEmbedding (algebraMap (LocalInt F) F) := by
  have h : IsOpen (localSubring F : Set F) := by
    convert IsUltrametricDist.isOpen_closedBall (0 : F) one_ne_zero using 1
    ext x
    rw [Metric.mem_closedBall, dist_zero_right]
    rfl
  exact h.isOpenEmbedding_subtypeVal

instance : IsOpenUnits (LocalInt F) :=
  isOpenUnits_of_embedding (algebraMap (LocalInt F) F).toMonoidHom
    (isOpenEmbedding_localInt F)

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
