import OAI.Geometry.ExoticSphere.SlotAction.TensorGenerators

/-!
A test on the individual leaves of a sewing diagram gives generation of the corresponding row.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Charge.Collar.SewingData
open SlotAction Sweep

open OAI.CategoryTheory.DG Collar _root_.CategoryTheory
open Decomposition Skein.EnhancedSewing AnnularWords Manifold.TorusGluing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open OAI.Geometry.ExoticSphere.Incidence (Seam Slot)
open SlotAction.ContextPresentation

variable {r : HeightSplitting} {P : SeamDecomposition r} {M : Models}
variable {R : PhasedCategories} {H : Morita.PerfectHulls} {b : CylinderOps}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P}
variable {Y : SplitDiagram (TermContext Color) DGCat} {m : Bool}

variable {A : Manifold.Collars.CollaredPiece 2} {w : Slot → TorusCollar M
    (Skein.EnhancedSewing.nil .lifted A)}
variable {L : Set Incidence.Seam}

/-- Tuple naturality, in the weak form needed here. -/
structure Regular (N : SewingData F (Y := A) w L) : Prop where
  vacant : N.category.Isomorphic (N.tuple (fun i => (F.v i).unit)) N.unit
  like {x y : ∀ i : L, (F.v i).category} :
    (∀ i : L, (F.v i).category.Isomorphic (x i) (y i)) →
    N.category.Isomorphic (N.tuple x) (N.tuple y)
  generated {x : ∀ i : L, (F.v i).category} {q : ∀ i : L, (F.v i).category → Prop} :
    (∀ i : L, (F.v i).category.DiagonalGenerated (x i) (q i)) →
    N.category.DiagonalGenerated (N.tuple x) (fun a => ∃ y, (∀ i, q i (y i)) ∧ a = N.tuple y)

theorem regular_of_tuple (N : SewingData F (Y := A) w (SlotAction.live m))
    (c : ActionComparison F Y) (v : AmbientComparison Y m N.category N.unit)
    (e : N.tuple = c.tuple v) :
    N.Regular where
  vacant := by rw [e]; exact c.tuple_unit v
  like h := by rw [e]; exact c.tuple_like v _ _ h
  generated h := by rw [e]; exact c.tuple_compatible v h

theorem Regular.row_generated
    {N : SewingData F (Y := A) w L} (h : N.Regular)
    {T : TorusLines F.annular} (costs : N.OrthogonalBlocks T)
    (x : ∀ i : L, (F.v i).category)
    (hDiagonal : ∀ i : L, (F.v i).category.DiagonalGenerated (x i)
      (fun t => (∃ g, t = (F.v i).block T g) ∨ (F.v i).OrthogonalComplement T t)) :
    N.category.DiagonalGenerated (N.tuple x)
      (fun t => t = N.unit ∨ N.category.Orthogonal t N.unit) := by
  apply (h.generated hDiagonal).trans
  rintro _ ⟨y, hy, rfl⟩
  by_cases p : ∀ i : L, ∃ g, y i = (F.v i).block T g
  · choose g e using p
    rw [funext e]
    rcases costs.blockDegree g with h | h
    · exact .of (.inr h)
    · exact h.use (.inl rfl)
  · obtain ⟨i, k⟩ := not_forall.mp p
    exact .of (.inr (costs.tupleDegree y i ((hy i).resolve_left k)))

end Charge.Collar.SewingData

end

end OAI.Geometry.ExoticSphere
