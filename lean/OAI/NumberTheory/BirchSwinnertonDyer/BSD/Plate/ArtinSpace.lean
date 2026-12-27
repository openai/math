module

import Mathlib.Topology.Metrizable.Urysohn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Plane
public import OAI.NumberTheory.BirchSwinnertonDyer.Bundles

/-!
# Iterated Artin spaces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

/-- Spaces obtained from points by punctured-plane bundles and finite covers. -/
inductive ArtinSpace : (X : Type) → [TopologicalSpace X] → Prop
  | point {X : Type} [TopologicalSpace X] [Subsingleton X] : ArtinSpace X
  | finite {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (f : X → Y) (hf : IsFiniteCover f) (hy : ArtinSpace Y) : ArtinSpace X
  | plane {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (f : X → Y) (hf : IsBundle f) (h : ∀ y, PlaneLike (f ⁻¹' {y}))
      (hy : ArtinSpace Y) : ArtinSpace X

namespace ArtinSpace
open TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma of_homeomorph (h : ArtinSpace Y) (e : X ≃ₜ Y) : ArtinSpace X :=
  .finite e e.isHomeomorph.isFiniteCover h

lemma openLC (h : ArtinSpace X) : OpenLC X := by
  induction h with
  | point => infer_instance
  | finite f hf _ ih => exact hf.openLC
  | plane f hf p _ ih => exact hf.openLC fun y => (p y).openLC

lemma secondCountableTopology (h : ArtinSpace X) : SecondCountableTopology X := by
  induction h with
  | point => infer_instance
  | finite f hf _ ih => exact hf.secondCountableTopology
  | plane f hf p _ ih => exact hf.secondCountableTopology fun y => (p y).secondCountableTopology

lemma t3Space (h : ArtinSpace X) : T3Space X := by
  induction h with
  | point => infer_instance
  | finite f hf _ ih => exact hf.isCoveringMap.t3Space
  | plane f hf p _ ih =>
    exact hf.t3Space fun y => by have := (p y).metrizableSpace; infer_instance

lemma metrizableSpace (h : ArtinSpace X) : MetrizableSpace X := by
  have := h.secondCountableTopology
  have := h.t3Space
  infer_instance

end ArtinSpace
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
