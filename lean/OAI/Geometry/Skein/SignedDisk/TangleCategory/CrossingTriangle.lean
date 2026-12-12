import OAI.Geometry.Skein.SignedDisk.TangleCategory.FramedBraids
import OAI.Geometry.Skein.WeightedTangle.ProductComparison

/-!
Comparison with the web sector transfers the crossing triangle to the elementary tangle triple.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SignedDisk.TangleCategory
open WeightedTangle WeightedTangle.Crossing WeightedTangle.DiskComparison PhasedTangle
open Set Function Manifold.Gluing
open Projection.Braid (Diagram Crossing Realizes)
open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory SignedDisk WebSector ResolutionCube MovieMap Skein
open OAI.Algebra.BigradedComplex
open OAI.Geometry.Skein.Lee.Diagram (OrientedBoundary Step Word)

variable {p q : OrderedConfig} {K : BallOperations} {T : TangleCategory.TangleOperations}
variable {V : TangleAction K T webSector}
variable {A : OrdinaryTheory} {ι : Type}

open WeightedTangle.Crossing.ThreeStrands

namespace CrossingComparison

abbrev here := keys inStandardPosition

abbrev threeStrandSector := webSector.field here here

abbrev ok : HasTangle here here := ⟨identityTangle.all⟩

abbrev w : Fin 3 → OrderedConfig := fun _ => here

abbrev l (i) : Nonempty (DecoratedTangle (unphased ((DiskEquivalence.stops w).source i))) := ok

abbrev triple (k : Bool) : Option Bool → DiskTangle here here :=
  tangleTriple (neg k).all (ThreeStrands.pos k).all identityTangle.all

lemma crossingTriple (k) : TangleCategory.CrossingTriple (CrossingComparison.triple k) k.toNat :=
  TangleCategory.crossingTriple (ThreeStrands.crossingTriple k)

variable (H : DiskEquivalence V A)

abbrev realization := H.comparison ok

abbrev pair : threeStrandSector → A.crossingCategory → Prop :=
  fun x y => A.crossingCategory.Isomorphic ((realization H).obj x) y

lemma double_eq (x y : A.crossingCategory) :
    A.double x y = (A.mix (DiskEquivalence.stops w) l ok Stacking.stackIntervals).obj₂ x y := by
  change (A.binaryOp (.weightZero A.labels l ok ThreeStrands.endpoints.stacking.pack
        nondegenerateInputsMix)).obj₂ x y = _
  rw [EndpointConfig.stacking_pack]
  rfl

lemma pair_double {x y : threeStrandSector} {z t} (i : pair H x z) (j : pair H y t) :
    pair H (ResolutionCube.stack x y) (A.double z t) := by
  rw [double_eq]
  exact (H.mix_binaryCompatibility w l ok Stacking.stackIntervals x y).trans
    ((A.mix (DiskEquivalence.stops w) l ok Stacking.stackIntervals).isomorphic i j)

lemma carry {x y : threeStrandSector} {z t} (i : pair H x z) (j : pair H y t)
    (g : threeStrandSector.Isomorphic x y) : A.crossingCategory.Isomorphic z t :=
  i.symm.trans ((g.map (realization H)).trans j)

lemma through_pair (k) :
    pair H (V.obj (CrossingComparison.triple k none)) (A.crossingObj identityTangle) :=
  realization_like (p := here) (q := here) H identityTangle.all

abbrev CrossingTriangle (V : TangleAction K T webSector) (k : Bool) (J : threeStrandSector) :=
  threeStrandSector.Crossing (V.obj (CrossingComparison.triple k (some false)))
    (V.obj (CrossingComparison.triple k (some true)))
    (V.obj (CrossingComparison.triple k none)) J

variable [FramingLaws] [BraidsAreBricks] (G : FramingComparison V)
include G

lemma partner {k J} (j : A.crossingCone k J) :
    ∃ D, Nonempty (CrossingTriangle V k D) ∧ pair H D J := by
  obtain ⟨z⟩ := (CrossingComparison.crossingTriple k).smoothings
  obtain ⟨c⟩ := (CrossingComparison.crossingTriple k).crossingTriangle G z
  refine ⟨_, ⟨c⟩, ?_⟩
  let d := (c.map (realization H) (H.ff ok)).iso
    (realization_like (p := here) (q := here) H (neg k).all).some
    (realization_like (p := here) (q := here) H (ThreeStrands.pos k).all).some
    (through_pair H k).some (.refl ..)
  exact d.isomorphic_J j

end CrossingComparison

open CrossingComparison

variable [FramingLaws] [BraidsAreBricks] (H : DiskEquivalence V A) (G : FramingComparison V)
include H G

theorem crossingRelations : A.CrossingRelations where
  through j := by
    obtain ⟨_, _, i⟩ := partner H G j
    exact carry H (pair_double H i (through_pair H false)) i
      ((CrossingComparison.crossingTriple false).through_like G)
  triple j d := by
    obtain ⟨_, ⟨x⟩, i⟩ := partner H G j
    obtain ⟨_, ⟨y⟩, k⟩ := partner H G d
    exact carry H (pair_double H (pair_double H i k) i) i
      ((CrossingComparison.crossingTriple false).triple_like G (CrossingComparison.crossingTriple true) (.inl rfl) x y)

end SignedDisk.TangleCategory

end

end OAI.Geometry.Skein
