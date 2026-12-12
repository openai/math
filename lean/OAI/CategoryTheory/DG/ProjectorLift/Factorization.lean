import OAI.CategoryTheory.BigradedDG.Morita.BasepointSplitting
import OAI.CategoryTheory.DG.SeamSubstitution

/-!
Closure and composition of seam diagrams give factorizations through a Beck–Chevalley square with a
common section and two Morita presentations.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

namespace ProjectorLift

open MonoidalCategory BigradedDG.Morita.Pointed
open scoped BigradedDG.Morita

structure BeckChevalleyFactorization {M Z : DG.DGCat} (u : M ⟶ Z) where
  middle : DG.DGCat
  first : M ⟶ middle
  second : middle ⟶ Z
  fac : first ≫ second = u
  leftFactor : DG.DGCat
  leftPoint : leftFactor.Obj
  tensorLeft : middle ⟶ leftFactor ⊗ M
  tensorLeft_morita : DGCat.MoritaEquivalence tensorLeft
  first_tensorLeft : first ≫ tensorLeft = DGCat.leftPt leftPoint M
  relationCat : DG.DGCat
  source : relationCat ⟶ middle
  target : relationCat ⟶ middle
  beckChevalley : BeckChevalley source target second second
  sectionMap : middle ⟶ relationCat
  section_source : sectionMap ≫ source = 𝟙 middle
  section_target : sectionMap ≫ target = 𝟙 middle
  rightFactor : DG.DGCat
  rightPoint : rightFactor.Obj
  generates : rightFactor.bundled.Generates (fun _ : Unit => rightPoint)
  tensorRight : relationCat ⟶ rightFactor ⊗ middle
  tensorRight_morita : DGCat.MoritaEquivalence tensorRight
  section_tensorRight : sectionMap ≫ tensorRight = DGCat.leftPt rightPoint middle

def LiftsProjectors {T Z : PointedCategory} (v : KernelClass T Z) : Prop :=
  ∀ (k : KernelClass T T), k.Projector →
    ∀ (X : KernelClass Z atObjectUnit),
      ∃ Y : KernelClass Z atObjectUnit, X ≪ᶜ Y ∧ v ≫ᶜ Y = k ≫ᶜ v ≫ᶜ X

/-- Transport of projectors along a Beck–Chevalley factorization. -/
class ProjectorLiftCriterion : Prop where
  liftsProjectors {T M Z : PointedCategory} (q : KernelClass T M) (q' : KernelClass M T)
    (right : q ≫ᶜ q' = KernelClass.unit T) (left : q' ≫ᶜ q = KernelClass.unit M)
    (u : M.dgc ⟶ Z.dgc) (h : u.obj M.basepoint = Z.basepoint) (g : BeckChevalleyFactorization u) :
    LiftsProjectors (q ≫ᶜ (PointedFunctor.strict M Z u h).kernel)

end ProjectorLift

end

end OAI.CategoryTheory.DG

/-! A self-intersection presentation from the west `SplitSeam`-slot insertion. -/

namespace OAI.CategoryTheory.DG.ProjectorLift

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.Algebra.BigradedComplex BigradedDG BarGluing

open MonoidalCategory

section
open Seam.Color
variable {s : Seam.{0}} (p : s.Node)

private lemma section_left :
    insertOp (Seam.unit p) ctx⟦bimodule p p⟧ ≫ Seam.left p p p = 𝟙 _ := by
  apply ActiveCat.Hom.ext
  apply WordGrammar.hom_ext
  refine Fin.cases ?_ (fun i => Fin.elim0 i)
  funext e
  cases e <;> rfl

private lemma section_right :
    insertOp (Seam.unit p) ctx⟦bimodule p p⟧ ≫ Seam.right p p p = 𝟙 _ := by
  apply ActiveCat.Hom.ext
  apply WordGrammar.hom_ext
  refine Fin.cases ?_ (fun i => Fin.elim0 i)
  funext e
  cases e <;> rfl

def closureFactorization [HasBarGluing] (e : s.Closed)
    {F : SplitDiagram (TermContext s.Color) DG.DGCat}
    (h : F.Segal) (r : F.Rigid) (c : IsHocolim (ho (F.joinCone e)))
    (g : (F.obj ctx⟦arrow p p⟧).bundled.Generates (fun _ : Unit => F.nullaryValue (Seam.unit p)))
    {N L : DG.DGCat} (u : N ⟶ F.obj ctx⟦join e⟧) (l : L.Obj)
    (b : N ⟶ F.obj ctx⟦bimodule p p⟧)
    (v : F.obj ctx⟦bimodule p p⟧ ⟶ L ⊗ N)
    (fac : b ≫ F.act (Seam.close p e) = u)
    (fill : DGCat.MoritaEquivalence v)
    (bv : b ≫ v = DGCat.leftPt l N) : BeckChevalleyFactorization u where
  middle := F.obj ctx⟦bimodule p p⟧
  first := b
  second := F.act (Seam.close p e)
  fac := fac
  leftFactor := L
  leftPoint := l
  tensorLeft := v
  tensorLeft_morita := fill
  first_tensorLeft := bv
  relationCat := F.obj ctx⟦.arrow p p, bimodule p p⟧
  source := F.act (Seam.left p p p)
  target := F.act (Seam.right p p p)
  beckChevalley := (HasBarGluing.join_span e h r c p p).fst
  sectionMap := F.act (insertOp (Seam.unit p) ctx⟦bimodule p p⟧)
  section_source := by rw [← SplitDiagram.act_comp, section_left, SplitDiagram.act_id]
  section_target := by rw [← SplitDiagram.act_comp, section_right, SplitDiagram.act_id]
  rightFactor := F.obj ctx⟦arrow p p⟧
  rightPoint := F.nullaryValue (Seam.unit p)
  generates := g
  tensorRight := F.splitPartition (ContextPartition.first (arrow p p) ctx⟦bimodule p p⟧)
  tensorRight_morita := h _
  section_tensorRight := insertOp_split F _ _

end

open SplitSeam SplitSeam.Slot
variable {d : SplitSeam.{0}}

private lemma feed_west (k : d.Pair) {p : d.Node} (x : d.WestMark k.west p) :
    insertOp (insertKey (.west x)) ctx⟦east k.east p⟧ = westHere x k.east := by
  apply ActiveCat.Hom.ext
  apply SplitSeam.ext_arrow
  exact Fin.cases (by rfl) (Fin.cases (by rfl) (fun i => Fin.elim0 i))

private lemma map_unit_eq_entry (k : d.Pair) (p : d.Node) :
    k.preservesCuts.activeCat.map (Seam.unit p) = entry p := by
  apply ActiveCat.Hom.ext
  apply SplitSeam.ext_arrow
  exact Fin.cases (by rfl) (fun i => Fin.elim0 i)

def compositionFactorization [HasBarGluing] (k : d.Pair) (e : d.Closed)
    {F : SplitDiagram (TermContext d.Slot) DG.DGCat}
    (h : F.Segal) (r : (k.preservesCuts.pullObj F).Rigid)
    (c : IsHocolim (ho ((k.preservesCuts.pullObj F).joinCone e)))
    {p : d.Node} (x : d.WestMark k.west p)
    (g : (F.obj ctx⟦arrow p p⟧).bundled.Generates (fun _ : Unit => F.nullaryValue (entry p))) :
    BeckChevalleyFactorization (F.act (westJoin x (k.opens e))) := by
  refine closureFactorization p e (h.pull k.preservesCuts) r c ?_ _
    (F.nullaryValue (insertKey (.west x)))
    (F.act (westHere x k.east))
    (F.splitPartition (ContextPartition.first (west k.west p) ctx⟦east k.east p⟧)) ?_ (h _) ?_
  · rw [← map_unit_eq_entry k] at g
    exact g
  · have a : (k.preservesCuts.pullObj F).act (Seam.close p e) =
        F.act (join p (k.opens e)) := congrArg F.act (k.close p e)
    rw [a, westJoin, SplitDiagram.act_comp]
  · rw [← feed_west]
    exact insertOp_split F _ _

end

end OAI.CategoryTheory.DG.ProjectorLift
