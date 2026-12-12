import OAI.Geometry.Skein.SpatialAlgebra.Hulls
import OAI.Geometry.Skein.WeightedTangle.DiskComparison

/-!
A Morita comparison for ordinary tangles gives a fully faithful embedding compatible with the unary
and binary operations.
-/

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open _root_.CategoryTheory Category MonoidalCategory
open SpatialAlgebra OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG

structure MoritaComparison (F : TangleOperad) (A : OrdinaryTheory) where
  /-- `DKEquivalence` comparison. -/
  j {M : Manifold.Collars.CollaredPiece 2} (i : TangleOperad.Color .bare M) (h : Nonempty (DecoratedTangle i.background)) :
    F.category i ⥤ₕ A.interpretation.category (.weightZero i.background h)
  ff {M : Manifold.Collars.CollaredPiece 2} (i : TangleOperad.Color .bare M) (h) : (j i h).underlying.FullyFaithful
  hit {M : Manifold.Collars.CollaredPiece 2} (i : TangleOperad.Color .bare M) (h) (y) :
    ∃ x, (A.interpretation.category (.weightZero i.background h)).Isomorphic y ((j i h).obj x)
  actual {M : Manifold.Collars.CollaredPiece 2} (i : TangleOperad.Color .bare M) (a : DecoratedTangle i.background) :
    (A.interpretation.category (.weightZero i.background ⟨a⟩)).Isomorphic
      ((j i ⟨a⟩).obj (F.objectOfTangle i a))
      (A.interpretation.eval (ClosedTerm.weightZero A.labels a))
  unary {M N : Manifold.Collars.CollaredPiece 2} (i : TangleOperad.Color .bare N) (k : TangleOperad.Color .bare M)
      (h : Nonempty (DecoratedTangle i.background)) (g : Nonempty (DecoratedTangle k.background))
      (p : PhasedTangle.Unary i.background k.background) (big : NondegenerateInputs (fun _ : Unit => N) M) (x : F.category i) :
    (A.interpretation.category (.weightZero k.background g)).Isomorphic
      ((j k g).obj (F.one i k p x))
      ((A.unary (Term.weightZero A.labels (fun _ => h) g p big)).op.obj ((j i h).obj x))
  binary {M : Manifold.Collars.CollaredPiece 2} {L : Bool → Manifold.Collars.CollaredPiece 2} (i : ∀ t, TangleOperad.Color .bare (L t)) (k : TangleOperad.Color .bare M)
      (h : ∀ t, Nonempty (DecoratedTangle (i t).background)) (g : Nonempty (DecoratedTangle k.background))
      (p : Insertion (fun t => (i t).background) k.background) (big : NondegenerateInputs L M)
      (x : F.category (i false)) (y : F.category (i true)) :
    (A.interpretation.category (.weightZero k.background g)).Isomorphic
      ((j k g).obj (F.insertion i k p (both x y)))
      ((A.binary (Term.weightZero A.labels h g p big)).op.obj
        ((j (i false) (h false)).obj x, (j (i true) (h true)).obj y))

namespace MoritaComparison

variable {U : PhasePair} {A : OrdinaryTheory} (D : U.Hulls)
  (T : DenseEmbedding (bareTheory (U.isLocal .bare)) A)
variable {M N : Manifold.Collars.CollaredPiece 2} (i : TangleOperad.Color .bare M)
  (h : Nonempty (DecoratedTangle i.background))

private abbrev embedding :=
  (T.enter i.background h).markedMap

private def comparisonFunctor :
    (D.hullCategory i).marked ⟶ (A.interpretation.category (.weightZero i.background h)).marked :=
  ((D.morita i).extend (A.complete _) (embedding T i h)).choose

private lemma liftingAxioms :
    EquivalentArrows (D.includeInHull i ≫ comparisonFunctor D T i h) (embedding T i h) :=
  ((D.morita i).extend (A.complete _) (embedding T i h)).choose_spec

private lemma dk : DKEquivalence (comparisonFunctor D T i h) := by
  apply Morita.dk _ (D.complete _)
  apply (D.morita i).of_comp_right
  exact (liftingAxioms D T i h).symm.morita ⟨T.ff _ h, T.gen _ h⟩

private lemma square
    {I J K I' J' K' : MarkedDG}
    {b : I ⟶ J} {c : I ⟶ K} {d : J ⟶ K}
    {b' : I' ⟶ J'} {c' : I' ⟶ K'} {d' : J' ⟶ K'}
    {p : I ⟶ I'} {q : J ⟶ J'} {r : K ⟶ K'}
    (hb : Morita b)
    (e : EquivalentArrows (b ≫ d) c) (e' : EquivalentArrows (b' ≫ d') c')
    (f : EquivalentArrows (b ≫ q) (p ≫ b')) (g : EquivalentArrows (p ≫ c') (c ≫ r)) :
    EquivalentArrows (q ≫ d') (d ≫ r) := by
  apply hb.cancel
  rw [← assoc, ← assoc b d]
  apply (f.post d').trans
  rw [assoc p]
  exact (e'.pre p).trans (g.trans (e.symm.post r))

private lemma theoryMap
    (k : TangleOperad.Color .bare N) (g : Nonempty (DecoratedTangle k.background))
    (p : PhasedTangle.Unary i.background k.background) (big : NondegenerateInputs
        (fun _ : Unit => M) N) :
    EquivalentArrows ((D.pack.one i k p).marked ≫ comparisonFunctor D T k g)
      (comparisonFunctor D T i h ≫ (A.unary (Term.weightZero A.labels
              (fun _ => h) g p big)).op.marked) := by
  apply square (D.morita i) (liftingAxioms D T i h) (liftingAxioms D T k g) (D.extend_one i k p)
  rw [← bareTheory_one (U.isLocal .bare), embedding, embedding,
      CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.marked, ← marked_comp,
      ← marked_comp]
  exact equivalentArrows_marked.mpr (T.unary p big h g)

private lemma binaryFunctor
    {L : Bool → Manifold.Collars.CollaredPiece 2} (i : ∀ t, TangleOperad.Color .bare (L t))
    (h : ∀ t, Nonempty (DecoratedTangle (i t).background))
    (k : TangleOperad.Color .bare M) (g : Nonempty (DecoratedTangle k.background))
    (p : Insertion (fun t => (i t).background) k.background) (big : NondegenerateInputs L M) :
    EquivalentArrows ((D.pack.two i k p).underlying.markedMap ≫ comparisonFunctor D T k g)
      ((comparisonFunctor D T (i false) (h false) ⊗ₘ comparisonFunctor D T (i true) (h true)) ≫
        (A.binary (Term.weightZero A.labels h g p big)).op.marked) := by
  have u := (liftingAxioms D T (i false) (h false)).tensor (liftingAxioms D T (i true) (h true))
  rw [← tensorHom_comp_tensorHom] at u
  apply square ((D.morita _).tensor (D.morita _)) u (liftingAxioms D T k g) (D.extend_two i k p)
  unfold embedding CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.marked
  rw [← bareTheory_two, ← marked_box, ← marked_comp, ← marked_comp]
  exact equivalentArrows_marked.mpr (T.binary p big h g)

def fromMorita : MoritaComparison D.tangleOperad A where
  j i h := (comparisonFunctor D T i h).modelOp
  ff i h := (dk D T i h).qff.modelOp
  hit i h y := by
    obtain ⟨x, _, e⟩ := (dk D T i h).cover y
    exact ⟨x, ⟨e.iso⟩⟩
  actual i a := by
    change (A.interpretation.category _).Isomorphic ((comparisonFunctor D T i ⟨a⟩).obj (D.obj i a))
      _
    rw [← D.includeInHull_obj]
    exact (liftingAxioms D T i ⟨a⟩).obj_iso a
  unary i k h g p big x :=
    (theoryMap D T i h k g p big).obj_iso x
  binary i k h g p big x y :=
    (binaryFunctor D T i h k g p big).obj_iso (x, y)

end MoritaComparison

end

end OAI.Geometry.Skein.WeightedTangle
