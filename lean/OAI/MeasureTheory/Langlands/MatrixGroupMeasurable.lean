module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Borel instances for matrices and units

In particular the general linear group of a locally compact, second countable Hausdorff
topological ring with Borel sigma-algebra will be a Borel space.
-/

public section

open MeasureTheory Topology

variable {m n R : Type*}

namespace OAI.MeasureTheory.Langlands

instance instMeasurableSpaceMatrix [MeasurableSpace R] :
    MeasurableSpace (Matrix m n R) :=
  inferInstanceAs (MeasurableSpace (m → n → R))

variable [TopologicalSpace R]

instance instLocallyCompactSpaceMatrix [Finite m] [Finite n] [LocallyCompactSpace R] :
    LocallyCompactSpace (Matrix m n R) :=
  inferInstanceAs (LocallyCompactSpace (m → n → R))

variable [SecondCountableTopology R]

instance instSecondCountableTopologyMatrix [Countable m] [Countable n] :
    SecondCountableTopology (Matrix m n R) :=
  inferInstanceAs (SecondCountableTopology (m → n → R))

instance instBorelSpaceMatrix [Countable m] [Countable n] [MeasurableSpace R] [BorelSpace R] :
    BorelSpace (Matrix m n R) :=
  inferInstanceAs (BorelSpace (m → n → R))

instance instSecondCountableTopologyUnits [Monoid R] :
    SecondCountableTopology Rˣ := by
  have : SecondCountableTopology Rᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

variable [Monoid R] [ContinuousMul R] [T2Space R]
  [LocallyCompactSpace R] [MeasurableSpace R] [BorelSpace R]

instance instBorelSpaceUnits : BorelSpace Rˣ where
  measurable_eq := by
    apply le_antisymm
    · let : MeasurableSpace Rˣ := borel Rˣ
      let : BorelSpace Rˣ := ⟨rfl⟩
      have h : Measurable (Units.val (α := R)) := Units.continuous_val.measurable
      exact h.comap_le
    · rw [borel_eq_generateFrom_isClosed]
      refine MeasurableSpace.generateFrom_le fun s hs ↦
        ⟨_, ?_, Set.preimage_image_eq _ Units.val_injective⟩
      change IsClosed s at hs
      have := hs.locallyCompactSpace
      have h : IsSigmaCompact s := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
      obtain ⟨K, hK, heq⟩ := h.image Units.continuous_val
      exact heq ▸ MeasurableSet.iUnion (fun i ↦ (hK i).isClosed.measurableSet)

end OAI.MeasureTheory.Langlands
