module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GaloisDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArchDual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Journey.Impl.Impl

/-! # Realizing paths through an auxiliary curve

A single map from an open subset of the affine line approximates all the
paths in affine space, one path on each branch, while matching their endpoints
and the prescribed tangent. Lifting through an étale neighborhood and taking
the connected component of the first endpoint gives the curve in `throughPaths`.

To realize finitely many loop classes based at x, include a path s from x to y
and the paths that traverse each loop before following s. On the curve,
follow a path representing a loop followed by s, then return along the reverse
of the path representing s. This gives a loop mapping to the prescribed class.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Journey

open CategoryTheory

open AlgebraicGeometry TruncPath
open scoped Analytic

variable {k α : Type} [Field k] [Finite α] [Nonempty α]

/-- Through two rational points (possibly equal), with prescribed tangent at the
first, realize finitely many path classes by a single curve over the same field. -/
theorem throughPaths (X : Sch k) [Smooth X.scheme.hom] [IsAffine X.scheme.left]
    (e : k →+* ℂ) (x y : X.pts k) (v : X.pts (DualNumber k))
    (hv : X.map (DualNum.proj k) rfl v = x)
    (p : α → Arc (X.geometric e x) (X.geometric e y)) :
    ∃ (C : Sch k), C.IsAffineCurve ∧
      ∃ (a b : C.pts k) (w : C.pts (DualNumber k)) (f : C ⟶ X)
        (_ : f.onPts _ w = v) (_ : f.onPts _ a = x) (_ : f.onPts _ b = y)
        (ha : f.app e (C.geometric e a) = X.geometric e x)
        (hb : f.app e (C.geometric e b) = X.geometric e y)
        (q : α → Arc (C.geometric e a) (C.geometric e b)),
        C.map (DualNum.proj k) rfl w = a ∧ a ≠ b ∧
          ∀ i, send ⟨_, f.continuous_app e⟩ ha hb (q i) = p i := by
    let := Fintype.ofFinite α
    exact Impl.throughPaths X e x y v hv p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Journey
