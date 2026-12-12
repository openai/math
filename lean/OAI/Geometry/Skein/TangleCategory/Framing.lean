import OAI.Geometry.Manifold.CollaredManifolds
import OAI.Geometry.Skein.FramedSubmanifold

/-!
Normal framings describe compact links and framed point configurations.
-/

namespace OAI.Geometry.Skein.TangleCategory

noncomputable section

open Manifold.Gluing Manifold.Cutting Set Filter Function
open scoped _root_.Manifold _root_.Topology
open Skein

variable {n m : ℕ}

abbrev Euclidean (d : ℕ) : OpenManifold d :=
  ⟨Skein.Euclidean d, SmoothStructure.self _ (by simp [Skein.Euclidean])⟩

def standardOrientation (d : ℕ) :
    Manifold.TangentOrientation.ModelOrientation (Skein.Euclidean d) d :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.orientation

abbrev Frame (M : OpenManifold n) := M.X → M.atlas.E →L[ℝ] Skein.Euclidean 2

abbrev support {M : OpenManifold n} (w : Frame M) : Set M.X := {x | w x ≠ 0}

def pullFrame (A : OpenManifold m) {B : OpenManifold n} (f : A.X → B.X) (w : Frame B) : Frame A :=
  fun x => (w (f x)).comp (mfderiv A.atlas.I B.atlas.I f x)

def Neat (M : OpenManifold (n+2)) (w : Frame M) : Prop :=
  ∀ x ∈ support w, ∃ c : M.atlas.PartialDiffeo ((TangleCategory.Euclidean n).prod
      (TangleCategory.Euclidean 2)).atlas, x ∈ c.source ∧
    ∀ y ∈ c.source, ((c y).2 = 0 ↔ y ∈ support w) ∧ (y ∈ support w →
      w y = pullFrame M c (B := (TangleCategory.Euclidean n).prod (TangleCategory.Euclidean 2)) (fun _ => normalProjection n) y)

structure CompactFrame (M : OpenManifold (n+2)) where
  w : Frame M
  neat : Neat M w
  cp : IsCompact (support w)

structure FramedPoints (M : OpenManifold 2) where
  sites : Finset M.X
  atSite : ∀ x ∈ sites, M.atlas.E ≃L[ℝ] Skein.Euclidean 2

open scoped Classical in
def FramedPoints.w {M : OpenManifold 2} (p : FramedPoints M) : Frame M :=
  fun x => if h : x ∈ p.sites then (p.atSite x h).toContinuousLinearMap else 0

def FramedPoints.empty (M : OpenManifold 2) : FramedPoints M :=
  ⟨∅, fun x h => (Finset.notMem_empty x h).elim⟩

abbrev BoundaryPoints (M : Manifold.Collars.CollaredPiece 2) := FramedPoints M.bd

abbrev Link (M : Manifold.Collars.OrientedManifold 3) := CompactFrame (n := 1) M.toOpenManifold

def Collared (M : Manifold.Collars.CollaredPiece n) (w : Frame M.inside.toOpenManifold)
    (p : Frame M.bd) :
    Prop :=
  ∃ d : OpenUnit, ∀ x : M.bd.X × OpenUnit, x.2 < d →
    pullFrame (M.bd.prod openUnitInterval) M.body.innerCollar w x =
      pullFrame (M.bd.prod openUnitInterval) Prod.fst p x

def RelCompact (M : Manifold.Collars.CollaredPiece n) (s : Set M.inside.X) : Prop :=
  IsClosed s ∧ IsCompact (closure (M.interiorInclusion '' s))

structure Tangle (M : Manifold.Collars.CollaredPiece 2) (p : BoundaryPoints M) where
  w : Frame M.inside.toOpenManifold
  neat : Neat (n := 1) _ w
  collar : Collared M w p.w
  relCompact : RelCompact M (support w)

def Tangle.nil {M : Manifold.Collars.CollaredPiece 2} (p : BoundaryPoints M) (h : p.sites = ∅) :
    Tangle M p where
  w _ := 0
  neat _ h := (h rfl).elim
  collar := by
    have hz : p.w = (fun _ => 0) := by
      ext x
      simp [FramedPoints.w, show x ∉ p.sites by simp [h]]
    rw [hz]
    exact ⟨⟨1/2, by norm_num⟩, by intros; rfl⟩
  relCompact := by simp [RelCompact,support]

def Tangle.empty (M : Manifold.Collars.CollaredPiece 2) :
    Tangle M (FramedPoints.empty _) := nil _ rfl

end

end OAI.Geometry.Skein.TangleCategory
