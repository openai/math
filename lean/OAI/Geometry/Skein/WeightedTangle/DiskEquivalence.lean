import OAI.CategoryTheory.BigradedDG.Morita.FunctorEquivalence
import OAI.Geometry.Skein.SignedDisk.Closure
import OAI.Geometry.Skein.WeightedTangle.TwistSystem

/-!
A disk comparison relates the unary and binary operations of an interpretation to those on
unweighted disks.
-/

/-! ## Ordinary black comparison on disks -/

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing SignedDisk TangleCategory PhasedTangle Skein
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory (Equivalent Bifunctor)
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology
local infixr:78 " ≫ₛ " => fun F G => Morita.BundledCategory.QuasiFunctor.after G F

variable {K : BallOperations} {T : TangleOperations} {S : Sector}
    {V : TangleAction K T S} {A : OrdinaryTheory}
    {p q r s i j : OrderedConfig}

namespace DiskComparison

abbrev BoundaryData (p q : OrderedConfig) := unphased (BoundarySite p q)

abbrev HasTangle (p q : OrderedConfig) := Nonempty (DecoratedTangle (BoundaryData p q))

abbrev Ok (a : DiskTangle p q) : HasTangle p q := ⟨unphasedDecoratedTangle _ a⟩

abbrev BareSite {p q} (g : HasTangle p q) := Site.weightZero _ g

abbrev tangleTerm (A : OrdinaryTheory) (a : DiskTangle p q) :=
  ClosedTerm.weightZero (g := True) A.labels (unphasedDecoratedTangle (BoundaryData p q) a)

abbrev targetCategory (A : OrdinaryTheory) (g : HasTangle p q) :=
  A.interpretation.category (BareSite g)

abbrev BinaryPlacement (p q r s i j : OrderedConfig) :=
  TangleCategory.BinaryPlacement (BoundarySite p q) (BoundarySite r s) (BoundarySite i j)

abbrev pairOk (l : HasTangle p q) (r' : HasTangle r s) :
    ∀ b, Nonempty (DecoratedTangle (unphasedPair (BoundarySite p q) (BoundarySite r s) b)) :=
  both l r'

lemma boundaryDataNondegenerateInputs :
    NondegenerateInputs (PairedChambers Manifold.Collars.planeDisk.cylinder
        Manifold.Collars.planeDisk.cylinder) Manifold.Collars.planeDisk.cylinder := by
  have h : Nonempty Manifold.Collars.planeDisk.cylinder.inside.X :=
    ⟨⟨⟨0, mem_ball_zero_iff.mpr (by simp)⟩, 0⟩⟩
  exact fun
    | false => Or.inl h
    | true => Or.inl h

abbrev binaryTerm (X : Labels) (l : HasTangle p q) (r' : HasTangle r s) (t : HasTangle i j)
    (d : DiskComparison.BinaryPlacement p q r s i j) :=
  Term.weightZero X (pairOk l r') t (ordinaryBinary d) boundaryDataNondegenerateInputs (g := True)

abbrev couple (A : OrdinaryTheory) (l : HasTangle p q) (r' : HasTangle r s) (t : HasTangle i j)
    (d : DiskComparison.BinaryPlacement p q r s i j) : Bifunctor (targetCategory A l)
      (targetCategory A r') (targetCategory A t) :=
  (A.binary (binaryTerm A.labels l r' t d)).op

end DiskComparison
open DiskComparison

structure DiskEquivalence (V : TangleAction K T S) (A : OrdinaryTheory) where
  comparison {p q : OrderedConfig} (h : HasTangle p q) : S.field p q ⥤ₕ targetCategory A h
  closedPath {p q : OrderedConfig} (h : HasTangle p q) : OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.MoritaEquivalence (comparison h)
  actual {p q : OrderedConfig} (a : DiskTangle p q) :
    (targetCategory A (Ok a)).Isomorphic ((comparison (Ok a)).obj (V.obj a)) (A.interpretation.eval (tangleTerm A a))
  layout {p q r s i j : OrderedConfig} (m : Composition V.juxtaposition p q r s i j)
      (l : HasTangle p q) (r' : HasTangle r s) (t : HasTangle i j) :
    Equivalent (OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.StrictFunctor.toQuasiFunctor (m.functor S) ≫ₛ comparison t)
      ((comparison l).tensor (comparison r') ≫ₛ couple A l r' t m.actual)

namespace DiskEquivalence

variable (H : DiskEquivalence V A) (m : Composition V.juxtaposition p q r s i j)
    (l : HasTangle p q) (r' : HasTangle r s) (t : HasTangle i j)

theorem ff : (H.comparison l).underlying.FullyFaithful := (H.closedPath l).fullyFaithful

theorem binaryCompatibility (x : S.field p q) (y : S.field r s) :
    (targetCategory A t).Isomorphic ((H.comparison t).obj ((m.functor S).obj (x, y)))
      ((couple A l r' t m.actual).obj₂ ((H.comparison l).obj x) ((H.comparison r').obj y)) :=
  (H.layout m l r' t).isomorphic (x, y)

end DiskEquivalence

end

end OAI.Geometry.Skein.WeightedTangle
