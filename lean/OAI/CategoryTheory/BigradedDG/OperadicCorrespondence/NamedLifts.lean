import OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.LowArity
import OAI.CategoryTheory.DG.HasObjectLabels
import OAI.CategoryTheory.DG.MarkedTensor

/-!
The cohomology lift for a relabeling agrees with the given comparison on named objects and their
binary operations.
-/

/-! ## Marked `LiftedAction` formulas -/

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory DG

open MonoidalCategory

private lemma post_cast {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
    {C : Morita.IndexedCategory K}
    {f : I → J} {g : I → K}
    (F : Morita.QuasiFunctor A B f) (s : Morita.DGFunctor B C) (G : Morita.QuasiFunctor A C g)
    (e : ∀ i, g i = s.obj (f i))
    (z : Morita.DerivedMap F.bimodule (G.bimodule.resR s))
    (mark : ∀ i, z.cohomMap (F.mark i) = Eq.mp (congrArg (G.bimodule.cohomology i) (e i))
        (G.mark i)) :
    F.markedMap ≫ MarkedDG.strict s = G.markedMap := by
  have : g = fun i => s.obj (f i) := funext e
  subst g
  exact MarkedDG.post F s G z mark

lemma named_sub {I J K L : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
    {f : I → J}
    (F : Morita.QuasiFunctor A B f) (s : K → I) (t : L → J) (g : K → L) (e : ∀ k, f (s k) =
        t (g k)) :
    (F.sub s t g e).markedMap ≫ MarkedDG.strict (B.inclusionFunctor t) = MarkedDG.strict
      (A.inclusionFunctor s) ≫ F.markedMap := by
  rw [← MarkedDG.res_marked]
  exact post_cast _ _ _ e (.refl _) (fun i => Morita.Zigzag.refl_cohomMap _)

open Morita.BundledCategory

namespace Relabeling
variable {S T U : Morita.BundledCategory} (P : Relabeling S) (Q : Relabeling T) (R : Relabeling U)

lemma forget_tensor :
    P.forget ⊗ₘ Q.forget =
      (S.tensorProduct T).underlying.inclusionFunctor (Prod.map P.key Q.key) :=
  DGCat.inducedInclusion_tensor _ _

lemma binary_named (b : Binary S T U) (f : P.category → Q.category → R.category)
    (e : ∀ x y, R.key (f x y) = b (P.key x) (Q.key y)) :
    (binary P Q R b f e).arrow.markedMap ≫ MarkedDG.strict R.forget =
      (MarkedDG.strict P.forget ⊗ₘ MarkedDG.strict Q.forget) ≫ b.arrow.markedMap := by
  rw [← MarkedDG.strict_tensor, forget_tensor]
  exact named_sub b.arrow (Prod.map P.key Q.key) R.key (Function.uncurry f)
    (fun xy => (e xy.1 xy.2).symm)

end Relabeling

section Sewn
variable {A B C : DG.DGCat}

private lemma cast_eqHom (f : A ⟶ C) (i : A.Obj) (j : C.Obj) (e : j = f.obj i) :
    eqHom (S := C.bundled) e =
      Eq.mp (congrArg ((Morita.toQuasiFunctor (toFun f)).bimodule.cohomology i) e.symm)
        ((Morita.toQuasiFunctor (toFun f)).mark i) := by
  subst j; rfl

lemma liftHom_named (f : A ⟶ C) (g : B ⟶ C)
    (hg : FullyFaithful g) (u : A.bundled → B.bundled) (e : ∀ a, g.obj (u a) = f.obj a) :
    (liftHom f g hg u e).markedMap ≫ MarkedDG.strict g = MarkedDG.strict f :=
  post_cast (liftHom f g hg u e) (toFun g) (Morita.toQuasiFunctor (toFun f)) (fun a => (e a).symm)
    (.refl _)
    (fun a => (Morita.Zigzag.refl_cohomMap _).trans (cast_eqHom f a _ (e a)))

end Sewn

namespace LiftedAction

variable {C : Type*} [SubstitutionSystem C] {F : SplitDiagram (TermContext C) DG.DGCat}
  (Z : LiftedAction F)

lemma pair_named (x y : Contexts C) :
    (Z.pair (x := x) (y := y)).arrow.markedMap ≫ MarkedDG.strict (Z.inc (x++y)) ≫
      MarkedDG.strict (split F x y) = MarkedDG.strict (Z.inc x) ⊗ₘ MarkedDG.strict (Z.inc y) := by
  rw [← MarkedDG.strict_comp, ← MarkedDG.strict_tensor]
  exact liftHom_named (Z.inc x ⊗ₘ Z.inc y) (Z.inc _ ≫ split F x y) ((Z.fullyFaithful _).comp
      (Z.cutFullyFaithful _ _))
    (fun p => Z.tensorObj p.1 p.2) (fun p => Z.tensorObj_inc p.1 p.2)

lemma two_named {x y z : Contexts C} (f : (x++y).env ⟶ z.env) :
    (Z.contextAction.two f).arrow.markedMap ≫ MarkedDG.strict (Z.inc z) =
      Z.pair.arrow.markedMap ≫ MarkedDG.strict (Z.inc (x++y)) ≫ MarkedDG.strict
        (F.map f.active) := by
  rw [← MarkedDG.strict_comp, ← Z.actOnLabels_inc, MarkedDG.strict_comp, ← Category.assoc]
  rfl

end LiftedAction

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence
