module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Disjoint
import Mathlib.LinearAlgebra.FreeModule.PID

public section

/-!
# Cohomology of compact curves: freeness

`Scene.curve_free`. We prove freeness given finite generation (the
latter can be imported independently). Works without connectedness.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Function Sing _root_.Topology Topology

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

namespace Stage.Orientation

variable {A : Stage X} (o : A.Orientation)
  {M N : Type} [AddCommGroup M] [AddCommGroup N]
include o

private theorem top_ext_connected [ConnectedSpace X]
    {n : ℕ} (h : ∀ x, A.dim x = n)
    (u : M →+ N) (hu : Injective u) {a b}
    (ha : (Betti X M).Deg n a) (hb : (Betti X M).Deg n b)
    (e : bCoeff X u a = bCoeff X u b) : a = b := by
  have : o.classic M a = o.classic M b :=
    hu (by rw [← classic_bCoeff, ← classic_bCoeff, e])
  rw [← ha.eq, ← o.point_classic h (Classical.arbitrary X), this, o.point_classic h, hb.eq]

/-- Top-degree coefficient change along injections is injective. -/
theorem top_coeff_ext {n : ℕ} (h : ∀ x, A.dim x = n)
    (u : M →+ N) (hu : Injective u) {a b}
    (ha : (Betti X M).Deg n a) (hb : (Betti X M).Deg n b)
    (e : bCoeff X u a = bCoeff X u b) : a = b := by
  have := A.locallyPathConnectedSpace
  apply b_ext_pathComponent
  intro x
  let s : TopologicalSpace.Opens X := ⟨pathComponent x,.pathComponent x⟩
  have : CompactSpace s :=
    isCompact_iff_compactSpace.mp (IsClosed.pathComponent x).isCompact
  have : ConnectedSpace s :=
    isConnected_iff_connectedSpace.mp isPathConnected_pathComponent.isConnected
  let r := bPull (X := s) continuous_subtype_val M
  apply (o.cut s).top_ext_connected (fun y => h y) u hu (r.deg₀ ha) (r.deg₀ hb)
  dsimp only [r]
  rw [← bPull_bCoeff, ← bPull_bCoeff, e]

/-- On an oriented compact surface, coefficient change along injections is injective. -/
theorem surface_coeff_injective (h : ∀ x, A.dim x = 2)
    (u : M →+ N) (hu : Injective u) : Injective (bCoeff X u) := by
  suffices ext : ∀ i a b, (Betti X M).Deg i a → (Betti X M).Deg i b →
      bCoeff X u a = bCoeff X u b → a = b by
    intro a b e
    refine DG.part_ext fun i => ext i _ _ (DG.deg_part ..) (DG.deg_part ..) ?_
    rw [← DG.Hom.part_apply₀, ← DG.Hom.part_apply₀, e]
  intro i a b ha hb e
  by_cases l : i < 0
  · rw [Betti_GE X M l ha, Betti_GE X M l hb]
  by_cases t : (2:ℕ) < i
  · rw [o.betti_le_of_compact h M t ha, o.betti_le_of_compact h M t hb]
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · apply bAtPt_ext ha hb
    intro x
    apply hu; rw [← bAtPt_bCoeff, ← bAtPt_bCoeff, e]
  · have he : (⟨a,ha⟩ : (Betti X M).slice 1) = ⟨b,hb⟩ :=
      bCoeff_one_injective X u hu (Subtype.ext e)
    exact congrArg Subtype.val he
  · exact o.top_coeff_ext h u hu ha hb e

theorem surface_torsionFree (h : ∀ x, A.dim x = 2)
    (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M] :
    Module.IsTorsionFree R (Betti X M) where
  isSMulRegular := by
    intro r hr a b e
    apply o.surface_coeff_injective h (AddMonoidHom.smul r : M →+ M)
      (Module.IsTorsionFree.isSMulRegular hr)
    rw [bCoeff_scale,bCoeff_scale]; exact e

theorem surface_free (h : ∀ x, A.dim x = 2) (hf : Module.Finite ℤ (Betti X ℤ)) :
    Module.Free ℤ (Betti X ℤ) := by
  have := o.surface_torsionFree h ℤ ℤ
  exact Module.free_of_finite_type_torsion_free'

end Stage.Orientation

/-- Freeness of integral cohomology for a compact curve, given finite generation. -/
theorem Scene.curve_free (C : Scene X) (h : ∀ x, C.cdim x = 1)
    (hf : Module.Finite ℤ (Betti X ℤ)) :
    Module.Free ℤ (Betti X ℤ) :=
  C.orientation.surface_free (fun x => by rw [← Scene.two_cdim, h, mul_one]) hf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
