import OAI.CategoryTheory.BigradedDG.Morita.EnvelopingModules
import OAI.CategoryTheory.BigradedDG.Morita.OppositeAlgebras
import OAI.CategoryTheory.BigradedDG.Morita.PairingComparison
import OAI.CategoryTheory.DG.DerivedBimodule.MarkedClass

/-!
The marked diagonal module carries commuting factor actions. We relate its class to the regular
module.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.Diagonal
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
open Function

variable {A B : Morita.DGAlgebra}

def restrictProduct (x : Morita.PointedLeftModule (A ⊠ B) ((), ())) :
    Morita.PointedLeftModule (A ▪ B) () :=
  x.restrict ((A ⊠ B).inclusionFunctor _) (.id _) () ()

/-- First-action term on the mark. -/
def firstAction (x : Morita.PointedLeftModule (A ▪ B) ()) (a : A.cohomHom () ()) :
    x.bimodule.cohomology () () :=
  (Morita.includeLeft A B).mapCohomology a ▷ x.point

/-- Second-action term on the mark. -/
def lastAction (x : Morita.PointedLeftModule (A ▪ B) ()) (b : B.cohomHom () ()) :
    x.bimodule.cohomology () () :=
  (Morita.includeRight A B).mapCohomology b ▷ x.point

lemma firstAction_restrictProduct (x : Morita.PointedLeftModule (A ⊠ B) ((), ()))
    (a : A.cohomHom () ()) :
    firstAction (restrictProduct x) a = a ▷ x.split.point := by
  rw [show a ▷ x.split.point = _ from x.bimodule.split_leftAction () a x.split.point]
  unfold firstAction
  have h :
      (Morita.includeLeft A B).mapCohomology (i := ()) (i' := ()) a = Morita.crossProduct a
        (B.one ()) :=
    Morita.includeLeft_apply A B a
  rw [h]
  rfl

attribute [local irreducible] Morita.includeLeft Morita.includeRight

lemma lastAction_restrictProduct (x : Morita.PointedLeftModule (A ⊠ B) ((), ()))
    (b : B.cohomHom () ()) :
    lastAction (restrictProduct x) b = x.split.point ◁ Morita.opposite B b := by
  unfold lastAction
  induction b using (B.homComplex () ()).coh.cx.toGrading.induction with
  | A => simp [*]
  | H r b g =>
    have h :
        (Morita.includeRight A B).mapCohomology (i := ()) (i' := ()) b = Morita.crossProduct
          (A.one ()) b :=
      Morita.includeRight_apply A B b
    rw [h, show x.split.point ◁ Morita.opposite B b = _ from x.bimodule.split_rightAction
        () g x.split.point_degree,
      koszulSign_zero, one_smul]
    rfl

variable (A)

def doubleOpposite : Morita.PointedBimodule A A.op.op () () :=
  A.identity.pointedBimodule.restrict (.id _) (DGCat.oppSquare.inv.app A.toCategory) () ()

def unreducedDiagonal : Morita.PointedLeftModule (A ⊠ A.op) ((), ()) := (doubleOpposite A).unsplit

def marked : Morita.PointedLeftModule (Morita.envelopingAlgebra A) () :=
  restrictProduct (unreducedDiagonal A)

lemma firstAction_marked (a : A.cohomHom () ()) : firstAction (marked A) a = a := by
  refine (firstAction_restrictProduct (unreducedDiagonal A) a).trans ?_
  let x := doubleOpposite A
  change a ▷ x.unsplit.split.point = _
  erw [← x.equivSplitUnsplit.map_point, ← Morita.Zigzag.leftAction,
      Morita.PointedBimodule.equivSplitUnsplit_cohomology]
  exact Morita.cohomComp_id _

lemma lastAction_marked (b : A.op.cohomHom () ()) : lastAction (marked A) b = b := by
  refine (lastAction_restrictProduct (unreducedDiagonal A) b).trans ?_
  let x := doubleOpposite A
  change x.unsplit.split.point ◁ _ = _
  erw [← x.equivSplitUnsplit.map_point, ← Morita.Zigzag.rightAction,
      Morita.PointedBimodule.equivSplitUnsplit_cohomology]
  exact Morita.id_cohomComp (A := A) b

def diagonal : Morita.Diagonal A where
  module := marked A
  action_bijective := by
    change Bijective (firstAction (marked A))
    rw [funext (firstAction_marked A)]
    exact bijective_id
  balance a := (firstAction_marked A a).trans (lastAction_marked A a).symm

end Charge.Diagonal

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.Diagonal

open OAI.CategoryTheory.DG OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory MonoidalCategory
open OAI.CategoryTheory.DG.Grassmann

variable {A B : Morita.DGAlgebra}

lemma lact_unreducedDiagonal (a b x : GrassmannHom A.toCategory () ()) :
    Grassmann.leftAct (unreducedDiagonal A).bimodule (i := ((), ())) (i' := ((), ())) (j := ())
      (tensorHom a (Grassmann.op b)) x = a ⋄ₛ x ⋄ₛ b := by
  exact Morita.Bimodule.leftAction_unsplit (doubleOpposite A).bimodule a (Grassmann.op b) x

variable (f : A ⟶ B)

abbrev enveloping : Morita.envelopingAlgebra A ⟶ Morita.envelopingAlgebra B :=
  f ⊗ₘ Morita.DGAlgebra.opp.map f

abbrev wide : Morita.DGFunctor (A ⊠ A.op) (B ⊠ B.op) :=
  Morita.DGAlgebra.asCategory.map f ⊗ₘ DGCat.opp.map (Morita.DGAlgebra.asCategory.map f)

lemma via_wide (a b : GrassmannHom A.toCategory () ()) :
    via (A := (A ⊠ A.op).toCategory) (B := (B ⊠ B.op).toCategory)
      (a := ((), ())) (b := ((), ()))
      (wide f) (tensorHom a (Grassmann.op b)) =
      tensorHom (via (Morita.DGAlgebra.asCategory.map f) a)
        (Grassmann.op (via (Morita.DGAlgebra.asCategory.map f) b)) :=
  (via_tensorHom (Morita.DGAlgebra.asCategory.map f) (DGCat.opp.map
        (Morita.DGAlgebra.asCategory.map f)) a (Grassmann.op b)).trans
    (congrArg (tensorHom (via (Morita.DGAlgebra.asCategory.map f) a))
        (via_opp_op (Morita.DGAlgebra.asCategory.map f) b))

attribute [local irreducible] Grassmann.map Grassmann.mul Grassmann.leftAct Grassmann.tensorHom

abbrev mm : Morita.BimoduleMap (marked A).bimodule ((marked B).bimodule.resL (enveloping f)) :=
  let t : (unreducedDiagonal A).bimodule ⟶ (unreducedDiagonal B).bimodule.resL (wide f) :=
    moduleMapOnProduct (unreducedDiagonal A).bimodule ((unreducedDiagonal B).bimodule.resL (wide f))
      (fun _ _ => Morita.DGAlgebra.chainMap f) (by
      intro i i' j j' a b x
      let b' := unop (A := A.toCategory) b
      have hb : b = Grassmann.op b' := rfl
      rw [hb]
      erw [lact_unreducedDiagonal a b', leftAct_restrict (unreducedDiagonal B).bimodule (wide f),
          via_wide f a b', lact_unreducedDiagonal]
      let g := Morita.DGAlgebra.asCategory.map f
      change via g (a ⋄ₛ (show GrassmannHom A.toCategory () () from x) ⋄ₛ b') = _
      erw [via_mul, via_mul]; rfl)
  ⟨{ f := fun _ _ => Morita.DGAlgebra.chainMap f
     left_natural := fun _ _ _ => t.underlying.left_natural () ((), ()) ((), ())
     right_natural := fun _ _ _ => t.underlying.right_natural () () ((), ()) }⟩

open OAI.CategoryTheory.DG.DerivedBimodule
open scoped OAI.CategoryTheory

def diagonalClass (A : Morita.DGAlgebra) : MarkedClass (Morita.envelopingAlgebra A) OAI.CategoryTheory.BigradedDG.Morita.scalarAlgebra :=
  (marked A).toPointedAlgebraHom

lemma diagonalClass_ho :
    diagonalClass A ≤ graphClass (ho (enveloping f)) ⋈ₘ diagonalClass B ∧
    (WeakEq f → diagonalClass A = graphClass (ho (enveloping f)) ⋈ₘ diagonalClass B) := by
  let p : Morita.PointedLeftModule (Morita.envelopingAlgebra A) () :=
    (marked B).restrict (enveloping f) (.id _) () ()
  have h : p.toPointedAlgebraHom = graphClass (ho (enveloping f)) ⋈ₘ diagonalClass B := by
    rw [graphClass_ho, diagonalClass, ← DerivedBimodule.MarkedClass.comp_eq]
    exact DerivedBimodule.MarkedClass.eq_of ⟨(marked B).bimodule.asRestriction (enveloping f),
      (marked B).bimodule.asRestriction_h (enveloping f) _⟩
  have k : (mm f).mapCohomology (marked A).point = p.point :=
    (Morita.toQuasiFunctor_cohomology f () () (A.one ())).symm.trans ((Morita.toQuasiFunctor f).mapCohomology_one ())
  rw [← h, diagonalClass]
  constructor
  · exact MarkedClass.le_iff.mpr ⟨(mm f).toZigzag, k⟩
  · exact fun w => MarkedClass.eq_of ⟨(mm f).toDerivedIso (fun _ _ => w), k⟩

abbrev env (f : DerivedHom A B) :
    DerivedHom (Morita.envelopingAlgebra A) (Morita.envelopingAlgebra B) :=
  f.tensor f.opp

lemma env_ho (f : A ⟶ B) : env (ho f) = ho (enveloping f) := by
  unfold env
  erw [DerivedHom.opp_ho, DerivedHom.tensor_ho]

lemma env_id : env (𝟙 (Ho.of A)) = 𝟙 _ := by
  unfold env; erw [DerivedHom.opp_id, DerivedHom.tensor_id]; rfl

lemma env_comp {C : Morita.DGAlgebra} (f : DerivedHom A B) (g : DerivedHom B C) :
    env (f ≫ g) = env f ≫ env g := by
  unfold env; erw [DerivedHom.opp_comp, DerivedHom.tensor_comp]

lemma diagonalClass_natural (f : DerivedHom A B) :
    diagonalClass A ≤ graphClass (env f) ⋈ₘ diagonalClass B := by
  induction f using DerivedHom.induct with
  | arr f => rw [env_ho]; exact (diagonalClass_ho f).1
  | @rev A B f w =>
    rw [(diagonalClass_ho f).2 w, ← env_ho, ← w.isoHo_hom, ← MarkedClass.assoc,
      ← graphClass_comp, ← env_comp, w.isoHo.inv_hom_id, env_id,
      graphClass_id, MarkedClass.unit_compose]
  | comp f g h k =>
    rw [env_comp, graphClass_comp, MarkedClass.assoc]
    exact le_trans h (MarkedClass.mono le_rfl k)

def Cyclic (x : MarkedClass A Morita.scalarAlgebra) : Prop :=
  ∃ P : Morita.PointedLeftModule A (), P.toPointedAlgebraHom = x ∧ Function.Surjective
    (fun a : A.cohomHom () () => a ▷ P.point)

lemma Cyclic.diagonalClass (A : Morita.DGAlgebra) : Cyclic (diagonalClass A) := by
  refine ⟨_, rfl, fun a => ?_⟩
  exact ⟨(Morita.includeLeft A A.op).mapCohomology a, firstAction_marked A a⟩

lemma Cyclic.antisymm {x y : MarkedClass A Morita.scalarAlgebra} (hx : Cyclic x) (hy : Cyclic y)
    (a : x ≤ y) (b : y ≤ x) : x = y := by
  obtain ⟨P, rfl, p⟩ := hx
  obtain ⟨Q, rfl, q⟩ := hy
  obtain ⟨f⟩ := MarkedClass.le_iff.mp a
  obtain ⟨g⟩ := MarkedClass.le_iff.mp b
  have h (i j : Unit) : Function.Bijective (f.map.cohomMap (i := i) (j := j)) := by
    cases i; cases j
    refine Function.bijective_iff_has_inverse.mpr ⟨g.map.cohomMap, fun x => ?_, fun y => ?_⟩
    · obtain ⟨a, rfl⟩ := p x
      rw [Morita.Zigzag.leftAction, f.map_point, Morita.Zigzag.leftAction, g.map_point]
    · obtain ⟨b, rfl⟩ := q y
      rw [Morita.Zigzag.leftAction, g.map_point, Morita.Zigzag.leftAction, f.map_point]
  exact MarkedClass.eq_of ⟨f.map.upgrade h, by rw [Morita.Zigzag.upgrade_cohomMap, f.map_point]⟩

lemma Cyclic.comp (f : DerivedHom A B) [IsIso f] {y : MarkedClass B Morita.scalarAlgebra}
    (hy : Cyclic y) :
    Cyclic (graphClass f ⋈ₘ y) := by
  obtain ⟨Q, rfl, q⟩ := hy
  let F := representative f
  refine ⟨F.pointedBimodule.comp Q, rfl, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := (F.barPairing_bij Q.bimodule () ()).surjective y
  obtain ⟨b, rfl⟩ := q x
  obtain ⟨a, rfl⟩ := ((Represents.representative f).qff () ()).surjective b
  exact ⟨a, (F.pull_leftAction Q.bimodule a Q.point).symm⟩

lemma diagonalClass_iso (f : DerivedHom A B) [IsIso f] :
    diagonalClass A = graphClass (env f) ⋈ₘ diagonalClass B := by
  have e : env f ≫ env (inv f) = 𝟙 _ := by
    rw [← env_comp, IsIso.hom_inv_id, env_id]
  have d : env (inv f) ≫ env f = 𝟙 _ := by
    rw [← env_comp, IsIso.inv_hom_id, env_id]
  have : IsIso (env f) := ⟨env (inv f), e, d⟩
  apply (Cyclic.diagonalClass A).antisymm ((Cyclic.diagonalClass B).comp _)
    (diagonalClass_natural f)
  refine le_trans (MarkedClass.mono le_rfl (diagonalClass_natural (inv f))) ?_
  rw [← MarkedClass.assoc, ← graphClass_comp, e, graphClass_id, MarkedClass.unit_compose]

end Charge.Diagonal

end

end OAI.Geometry.ExoticSphere
