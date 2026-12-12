import OAI.CategoryTheory.BigradedDG.Morita.EndAlgebraReduction
import OAI.Geometry.ExoticSphere.SweepOperators

/-!
Vanishing and nilpotence of positive modes transfer a width bound from the boundary to the ambient
module.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Sweep
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.EnhancedSewing AnnularWords

variable {I : Type} [Fintype I] {R : PhasedCategories} {b : CylinderOps} {M : Models}
variable {s : PhasedSite .lifted} {T : SweepSystem R b M} {e : I → TorusCollar M s}

theorem widthBound (tail : Morita.BoundedTestCriterion) {P : Morita.RightModule (R.C s)}
    (high : WidthBound T)
    (ch : WidthReduction R b e) (dry : NilpotentPositiveModes T e P)
    (zero : ∀ z, Morita.BoundedAbove (Morita.cohomSupport (P.c () (underlyingWire b e z)))) (x) :
    Morita.BoundedAbove (Morita.cohomSupport (P.c () x)) := by
  have across (n : ℕ) :
      ∀ a : SlicedWire b e, a.width = n → Morita.BoundedAbove (Morita.cohomSupport
          (P.c () a.x)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a an
      by_cases empty : ∀ i, width (a.slice i).p = 0
      · exact zero ⟨a, empty⟩
      push Not at empty
      obtain ⟨i, pos⟩ := empty
      let k := a.slice i
      let m : ℤ := width k.p
      have pos : 0 < width k.p := Nat.pos_of_ne_zero pos
      have pm : 0 < m := Int.natCast_pos.mpr pos
      refine tail.boundedAbove {y | k.FactorsThroughSmallerWidth y} a.x (k.operator T m) (Morita.denominatorDegree m)
        ((k.mapEnd R).map_degree (T.gr ..)) (by dsimp [Morita.denominatorDegree]; omega)
        (fun Q g => (high k Q pos g).injective) P ?_ (dry a i m pm)
      intro y hy
      obtain ⟨z, lt, ⟨u⟩⟩ := ch.decrease a i y hy
      exact u.boundedAbove P (ih z.width (lt.trans_eq an) z rfl)
  obtain ⟨a, ⟨u⟩⟩ := ch.exists_sliced x
  exact u.boundedAbove P (across a.width a rfl)

variable {N : Manifold.Collars.CollaredPiece 2} {D : AnnularModel R b} {K : Skein.BallOperations}
  {Q : FilmEvaluation K R}
variable {H : TorusModel Q D} {W : SweepSystem R b D.models}
variable {w : I → TorusCollar D.models (nil .lifted N)}

omit [Fintype I] in
theorem corner_nilpotentPositiveModes (tail : Morita.BoundedTestCriterion) (sea : SweepLaws H W)
    (slide : SlidingLaw W)
    {A : Morita.DGAlgebra} (L : Morita.RightModule A) (P : Morita.PointedBimodule A
        (R.vacuumEnd .lifted N) () ()) :
    NilpotentPositiveModes W w (L ⊚ (P.comp (Morita.pointedEndInclusion
            (R.C (nil .lifted N)) emptyTangle)).bimodule) := by
  intro a i n pos
  let z := emptyThinWire R b w
  have ze : (z.val.slice i).operator W n = 0 := by
    rw [Slice.operator, sea.bound _ n (by rw [z.property i]; exact pos), map_zero]
  exact tail.locallyNilpotent L P _ (ze ▸ slide (a.slice i) (z.val.slice i) n)

end Sweep

end

end OAI.Geometry.ExoticSphere
