import OAI.CategoryTheory.DG.DerivedBimodule.AdjointBaseChange
import OAI.CategoryTheory.HorizontalBar.ExtensionOfScalars
import OAI.CategoryTheory.HorizontalBar.MarkedFactorization

/-!
Compatible bimodule structures lift a factorization of a square to an extension
of scalars followed by a bimodule map. Replacing the endpoint markings transports
the resulting arrows and preserves base change.
-/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open scoped Whiskering DG.Ho

variable {A B C D A' B' C' D' : BarAlgebra}
variable {X Y Z W X' Y' Z' W' : BigradedDG.Morita.DGAlgebra}
open DG.DerivedBimodule BimoduleClass

variable {P Q P' Q' : ArrowDiagram BigradedDG.Morita.DGAlgebra}

def endpointMarking (e : Ho.of P ≅ Ho.of Q) (i : Fin 2) : Marking (P.obj i) (Q.obj i) :=
  (hoEval i).functor.mapIso e

lemma endpointMarking_refl (P : ArrowDiagram BigradedDG.Morita.DGAlgebra) (i : Fin 2) :
    endpointMarking (Iso.refl (Ho.of P)) i = Iso.refl _ :=
  Iso.ext ((hoEval i).id _)

lemma endpointMarking_trans (e : Ho.of P ≅ Ho.of Q) (d : Ho.of Q ≅ Ho.of Q') (i : Fin 2) :
    endpointMarking (e.trans d) i = (endpointMarking e i).trans (endpointMarking d i) :=
  Iso.ext ((hoEval i).comp ..)

variable [HasUniversalBars]

structure ModuleFactorization (s : DerivedHom P Q) (a : DerivedHom A A') (b : DerivedHom B B')
    (r : BimoduleClass A B (Q.obj 0)) (v : BimoduleClass A' B' (Q.obj 1)) where
  factorization : BaseChangeFactorization
  side : ArrowIso (ho factorization.square) s
  lower : BimoduleClass A B (factorization.target.obj 0)
  upper : BimoduleClass A' B' (factorization.target.obj 1)
  factorsThroughExtension : FactorsThroughExtension a b lower upper (ho factorization.first) (ho factorization.second)
  source_eq : lower.rename (endpointMarking side.right 0) = r
  target_eq : upper.rename (endpointMarking side.right 1) = v

namespace ModuleFactorization

variable {a : DerivedHom A A'} {b : DerivedHom B B'}
    {r : BimoduleClass A B (Q.obj 0)} {v : BimoduleClass A' B' (Q.obj 1)}

def move {s : DerivedHom P Q} {s' : DerivedHom P' Q'} (h : ModuleFactorization s a b r v)
    (e : ArrowIso s s')
    {r' : BimoduleClass A B (Q'.obj 0)} {v' : BimoduleClass A' B' (Q'.obj 1)}
    (le : r.rename (endpointMarking e.right 0) = r')
    (ue : v.rename (endpointMarking e.right 1) = v') :
    ModuleFactorization s' a b r' v' where
  factorization := h.factorization
  side := h.side.trans e
  lower := h.lower
  upper := h.upper
  factorsThroughExtension := h.factorsThroughExtension
  source_eq := by erw [endpointMarking_trans h.side.right e.right,←rename_rename,h.source_eq,le]
  target_eq := by erw [endpointMarking_trans h.side.right e.right,←rename_rename,h.target_eq,ue]

def build
    (s : P ⟶ Q) {n : Q.obj 0 ⟶ Z} {top : P.obj 0 ⟶ Y} {i : Y ⟶ Z}
    (k : IsBaseChange top (s.app 0) i n)
    (drop : Z ⟶ Q.obj 1)
    (fac : n ≫ drop = Q.run)
    {p : Y ⟶ P.obj 1} (w : WeakEq p) (up : top ≫ p = P.run)
    (path : i ≫ drop = p ≫ s.app 1)
    (c : FactorsThroughExtension a b r v (ho n) (ho drop)) :
    ModuleFactorization (ho s) a b r v := by
  let m : BaseChangeFactorization := {
    source := arrowDiagram top
    target := Q
    middle := Z
    first := n
    lift := ArrowDiagram.homMk (s.app 0) i k.comm
    bc := k.bc
    second := drop
    fac := fac }
  let f : m.source ⟶ P := ArrowDiagram.homMk (𝟙 _) p (up.trans (id_comp _).symm)
  have wf : WeakEq f := weakEq_arrowDiagram (.id (P.obj 0)) w
  have h : m.square = f ≫ s :=
    two_markedRestoration ((comp_id (s.app 0)).trans (id_comp _).symm) path
  let comm : ho m.square ≫ 𝟙 _ = wf.isoHo.hom ≫ ho s :=
    (comp_id _).trans (by rw [h, ho_comp, WeakEq.isoHo_hom])
  exact ⟨m, ⟨wf.isoHo, Iso.refl _, comm⟩, r, v, c,
    by erw [endpointMarking_refl,rename_refl],
    by erw [endpointMarking_refl,rename_refl]⟩

end ModuleFactorization

/-- Vertical factorization of a regular comparison. -/
structure GraphModel (a : A ⟶ A') where
  regular : Bimodule A.rev A'
  enter : (HorizontalBar.regular A).HomOver regular (𝟙 _) a
  exit : regular.HomOver (HorizontalBar.regular A') (BarAlgebra.reverse.map a) (𝟙 _)
  weakEq : WeakEq (exit.app 0 0)
  join (l r) : enter.app l r ≫ exit.app l r = (HorizontalBar.regular.along a).app l r

namespace GraphModel

private lemma rightRestrictionModel_left
    {M : Bimodule A B} {N : Bimodule C D} {a : A ⟶ C} {b : B ⟶ D}
    (u : M.HomOver N a b) :
    ∃ (L : Bimodule A D) (p : M.HomOver L (𝟙 _) b) (q : L.HomOver N a (𝟙 _)),
      WeakEq (q.app 0 0) ∧ ∀ i j, p.app i j ≫ q.app i j = u.app i j := by
  obtain ⟨d⟩ := HasUniversalBars.nonempty_rightRestriction N.swap a
  obtain ⟨p, e⟩ := d.lifts M.swap b (𝟙 _) (u.swap.change rfl (id_comp _).symm)
  exact ⟨d.bimodule.swap,
    ⟨fun i j => p.app j i, p.right, p.left⟩,
    ⟨fun i j => d.proj.app j i, d.proj.right, d.proj.left⟩, d.vertex_weakEq, fun l r => e r l⟩

lemma exists_graphModel (a : A ⟶ A') : Nonempty (GraphModel a) := by
  obtain ⟨_, p, q, w, h⟩ := rightRestrictionModel_left (HorizontalBar.regular.along a)
  exact ⟨⟨_, p, q, w, h⟩⟩

lemma graphClass {a : A ⟶ A'} (d : GraphModel a) :
    HorizontalBar.graphClass (ho a) = (ofBimodule d.regular).rename d.weakEq.isoHo := by
  rw [HorizontalBar.graphClass, reverseMap_ho, restrictLeft_ho]
  exact restrictStrict_weakEq d.exit d.weakEq

end GraphModel

attribute [local irreducible] Realization.functor

namespace twoSidedTensor

lemma isExtension (M : Bimodule A B) (L : Bimodule A.rev A') (R : Bimodule B.rev B')
    {a : DerivedHom A A'} {b : DerivedHom B B'}
    {x : Marking L.vertex (A'.obj 1)} {y : Marking R.vertex (B'.obj 1)}
    (p : graphClass a = (ofBimodule L).rename x)
    (q : graphClass b = (ofBimodule R).rename y) :
    IsExtension a b (ofBimodule M) (ofBimodule (twoSidedTensor M L R)) (ho (center M L R)) := by
  refine ⟨_, ofBimodule (barTensor M R), ho (barTensor.inLeft M R),
      ho (barTensor.inLeft (barTensor M R).swap L), ?_, ?_, (ho_comp ..).symm⟩
  · have k := (IsComposite.barTensor M R).pre_right y
    rw [←q] at k
    exact IsRightExtension.via k
  · have k := (IsComposite.barTensor (barTensor M R).swap L).pre_right x
    rw [←p] at k

    change IsRightExtension _ _ (ofBimodule (barTensor (barTensor M R).swap L)).swap.swap _
    rw [swap_swap]
    exact IsRightExtension.via k

end twoSidedTensor

lemma IsExtension.identity {r : BimoduleClass A B X} {s : BimoduleClass A B Y} {f : DerivedHom X Y}
    (h : IsExtension (𝟙 _) (𝟙 _) r s f) (x : Marking X Y) (p : f = x.hom) :
    r.rename x = s := by
  obtain ⟨e, q, d⟩ := h.pure.identity
  have : e = x := Iso.ext (d.symm.trans p)
  rwa [←this]

namespace regularExtension

lemma rename_middleMap (M : Bimodule A B) :
    (ofBimodule M).rename (weakEq_middleMap M).isoHo = ofBimodule (regularExtension M) := by
  have h := twoSidedTensor.isExtension M (regular A) (regular B)
    ((graphClass.id A).trans (rename_refl _).symm)
    ((graphClass.id B).trans (rename_refl _).symm)
  exact h.identity _ rfl

variable {a : A ⟶ A'} {b : B ⟶ B'} {M : Bimodule A B} {M' : Bimodule A' B'}
    (u : M.HomOver M' a b)
    (l : GraphModel a) (r : GraphModel b)

abbrev extendBoth (M : Bimodule A B) := twoSidedTensor M l.regular r.regular

abbrev extensionMap (M : Bimodule A B) : (regularExtension M).vertex ⟶ (extendBoth l r M).vertex :=
  twoSidedTensor.vertexMap (𝟙 M) l.enter r.enter

abbrev compareTarget : (extendBoth l r M).vertex ⟶ (regularExtension M').vertex :=
  twoSidedTensor.vertexMap u l.exit r.exit

lemma extensionMap_open :
    extensionMap l r M ≫ compareTarget u l r = vertexMap u :=
  twoSidedTensor.map_comp (𝟙 M) l.enter r.enter u l.exit r.exit
    u (regular.along a) (regular.along b) (fun _ _ => id_comp _) l.join r.join

lemma isExtension_extensionMap (M : Bimodule A B) :
    IsExtension (ho a) (ho b) (ofBimodule (regularExtension M)) (ofBimodule (extendBoth l r M))
      (ho (extensionMap l r M)) := by
  have p :=
    (twoSidedTensor.isExtension M l.regular r.regular l.graphClass r.graphClass).pre
      (weakEq_middleMap M).isoHo
  have e : middleMap M ≫ extensionMap l r M = twoSidedTensor.center M l.regular r.regular :=
    (twoSidedTensor.center_map (𝟙 M) l.enter r.enter).trans (id_comp _)
  rw [rename_middleMap, ←e, ho_comp, ←(weakEq_middleMap M).isoHo_hom, Iso.inv_hom_id_assoc] at p
  exact p

lemma factorsThroughExtension :
    FactorsThroughExtension (ho a) (ho b) (ofBimodule (regularExtension M))
      (ofBimodule (regularExtension M'))
      (ho (extensionMap l r M)) (ho (compareTarget u l r)) :=
  ⟨_, isExtension_extensionMap l r M, IsClassMap.map (twoSidedTensor.map u l.exit r.exit)⟩

def boundarySquare :
    arrowDiagram (a.app 1 ⊗ₘ b.app 1) ⟶ arrowDiagram (vertexMap u) :=
  ArrowDiagram.homMk (boundaryMap M) (boundaryMap M') (boundaryMap_vertexMap u).symm

def lift_boundaryMap [RealizationBaseChange] :
    ModuleFactorization (ho (boundarySquare u)) (ho a) (ho b) (ofBimodule (regularExtension M))
      (ofBimodule (regularExtension M')) := by
  let l := (GraphModel.exists_graphModel a).some
  let r := (GraphModel.exists_graphModel b).some
  have eq : (l.enter.app 0 0 ⊗ₘ r.enter.app 0 0) ≫ (l.exit.app 0 0 ⊗ₘ r.exit.app 0 0) =
      a.app 1 ⊗ₘ b.app 1 :=
    (tensorHom_comp_tensorHom ..).trans
      (congrArg₂ tensorHom (l.join 0 0) (r.join 0 0))
  exact ModuleFactorization.build (boundarySquare u)
    (n := extensionMap l r M)
    (twoSidedTensor.isBaseChange l.enter r.enter)
    (compareTarget u l r) (extensionMap_open u l r)
    (l.weakEq.tensor r.weakEq) eq
    (twoSidedTensor.boundaryMap_map u l.exit r.exit)
    (factorsThroughExtension u l r)

end regularExtension

def ModuleFactorization.pre_equalSquares
    {a : DerivedHom A A'} {b : DerivedHom B B'}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {i : Z ⟶ Z'} {j : W ⟶ W'}
    {r : BimoduleClass A B Y} {v : BimoduleClass A' B' Y'}
    (s : arrowDiagram f ⟶ arrowDiagram g)
    (t : arrowDiagram i ⟶ arrowDiagram j)
    {x : X ⟶ Z} {x' : X' ⟶ Z'} (wx : WeakEq x) (wx' : WeakEq x')
    (ex : x ≫ i = f ≫ x')
    {y : Y ⟶ W} {y' : Y' ⟶ W'} (wy : WeakEq y) (wy' : WeakEq y')
    (ey : y ≫ j = g ≫ y')
    (echo : EqualSquares f j (s.app 0 ≫ y) (s.app 1 ≫ y') (x ≫ t.app 0) (x' ≫ t.app 1))
    {r' : BimoduleClass A B W} {v' : BimoduleClass A' B' W'}
    (le : r.rename wy.isoHo = r') (ue : v.rename wy'.isoHo = v')
    (h : ModuleFactorization (ho t) a b r' v') :
    ModuleFactorization (ho s) a b r v := by
  let p : arrowDiagram f ⟶ arrowDiagram i := ArrowDiagram.homMk _ _ ex.symm
  let q : arrowDiagram g ⟶ arrowDiagram j := ArrowDiagram.homMk _ _ ey.symm
  have wp : WeakEq p := weakEq_arrowDiagram wx wx'
  have wq : WeakEq q := weakEq_arrowDiagram wy wy'
  let e : ArrowIso (ho s) (ho t) := ⟨wp.isoHo, wq.isoHo, by
    rw [WeakEq.isoHo_hom, WeakEq.isoHo_hom, ←ho_comp, ←ho_comp]
    exact EqualSquares.eq_in_homotopy _ _ echo⟩
  have z : endpointMarking e.right 0 = wy.isoHo := Iso.ext (hoEval_ho q 0)
  have z' : endpointMarking e.right 1 = wy'.isoHo := Iso.ext (hoEval_ho q 1)
  exact h.move e.symm
    (by rw [←le, ←z]; exact rename_cancel r (endpointMarking e.right 0))
    (by rw [←ue, ←z']; exact rename_cancel v (endpointMarking e.right 1))

namespace regularExtension

private lemma change_middleMap (M : Bimodule A B) {y : Y ⟶ M.vertex} (wy : WeakEq y) :
    ((ofBimodule M).rename wy.isoHo.symm).rename (wy.comp (weakEq_middleMap M)).isoHo =
      ofBimodule (regularExtension M) := by
  have p : (wy.comp (weakEq_middleMap M)).isoHo = wy.isoHo.trans (weakEq_middleMap M).isoHo :=
    Iso.ext (ho_comp ..)
  rw [p, ←rename_rename]
  have h := rename_cancel (ofBimodule M) wy.isoHo.symm
  rw [show wy.isoHo.symm.symm = wy.isoHo from rfl] at h
  rw [h, rename_middleMap]

def moduleFactorization [RealizationBaseChange]
    {a : A ⟶ A'} {b : B ⟶ B'} {M : Bimodule A B} {M' : Bimodule A' B'}
    (u : M.HomOver M' a b)
    {f : X ⟶ X'} {g : Y ⟶ Y'} (s : arrowDiagram f ⟶ arrowDiagram g)
    {x : X ⟶ A.obj 1 ⊗ B.obj 1} {x' : X' ⟶ A'.obj 1 ⊗ B'.obj 1}
    (wx : WeakEq x) (wx' : WeakEq x') (ex : x ≫ (a.app 1 ⊗ₘ b.app 1) = f ≫ x')
    {y : Y ⟶ M.vertex} {y' : Y' ⟶ M'.vertex}
    (wy : WeakEq y) (wy' : WeakEq y') (ey : y ≫ u.app 0 0 = g ≫ y')
    {p : X ⟶ M.obj 1 1} {p' : X' ⟶ M'.obj 1 1}
    (ep : p ≫ u.app 1 1 = f ≫ p')
    (hot : p ≫ contract M = s.app 0 ≫ y)
    (hot' : p' ≫ contract M' = s.app 1 ≫ y')
    (cold : p ≫ split M = x ≫ inRight _ _)
    (cold' : p' ≫ split M' = x' ≫ inRight _ _) :
    ModuleFactorization (ho s) (ho a) (ho b)
      ((ofBimodule M).rename wy.isoHo.symm)
      ((ofBimodule M').rename wy'.isoHo.symm) := by
  have e := equalSquares u ep cold cold'
  rw [hot, hot', assoc, assoc] at e
  exact ModuleFactorization.pre_equalSquares s (boundarySquare u) wx wx' ex
    (wy.comp (weakEq_middleMap M)) (wy'.comp (weakEq_middleMap M'))
    (paste_comm ey (middleMap_vertexMap u)) e (change_middleMap M wy) (change_middleMap M' wy')
    (lift_boundaryMap u)

end regularExtension

end

end OAI.CategoryTheory.HorizontalBar

namespace OAI

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open scoped OAI.CategoryTheory.HorizontalBar.Whiskering OAI.CategoryTheory.DG.Ho

variable {A B C D A' B' C' D' : CategoryTheory.HorizontalBar.BarAlgebra}
variable {X Y Z W X' Y' Z' W' : CategoryTheory.BigradedDG.Morita.DGAlgebra}
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.Geometry.ExoticSphere.JetBounds
  OAI.Geometry.ExoticSphere.AxisComparison OAI.CategoryTheory.DG.DerivedBimodule
attribute [local irreducible] Morita.QuasiFunctor.compose Morita.Bimodule.comp Morita.tensorFamily
  Morita.tensorMapFamily Morita.includeFactor
open OAI.CategoryTheory.HorizontalBar.BimoduleClass

/-- Relabel a vertical arrow. -/
def CategoryTheory.HorizontalBar.rebase (x : CategoryTheory.HorizontalBar.Marking X X')
    (y : CategoryTheory.HorizontalBar.Marking Y Y') (f : DerivedHom X Y) :
    DerivedHom X' Y' :=
  x.inv ≫ f ≫ y.hom

namespace CategoryTheory.HorizontalBar.rebase

variable (x : Marking X X') (y : Marking Y Y') (z : Marking Z Z')

lemma seq (f : DerivedHom X Y) (g : DerivedHom Y Z) :
    rebase x y f ≫ rebase y z g = rebase x z (f ≫ g) := by
  unfold rebase
  rw [assoc, assoc, Iso.hom_inv_id_assoc, assoc]

lemma enter (f : DerivedHom X Y) :
    x.hom ≫ rebase x y f = f ≫ y.hom :=
  Iso.hom_inv_id_assoc ..

lemma leave (f : DerivedHom X Y) :
    rebase x y f ≫ y.inv = x.inv ≫ f := by
  rw [←cancel_epi x.hom, ←assoc, enter, assoc, Iso.hom_inv_id, comp_id, Iso.hom_inv_id_assoc]

def side (f : DerivedHom X Y) : ArrowIso (rebase x y f) f :=
  ⟨x.symm, y.symm, leave ..⟩

lemma bc {f : DerivedHom X Y} {g : DerivedHom X Z} {i : DerivedHom Y W} {j : DerivedHom Z W}
    (w : Marking W W') (h : DerivedBaseChange f g i j) :
    DerivedBaseChange (rebase x y f) (rebase x z g) (rebase y w i) (rebase z w j) :=
  h.pre (side ..) (side ..) (leave ..) (leave ..)

lemma of_square {f : DerivedHom W Z} {g : DerivedHom X Y} (a : Marking W X) (b : Marking Z Y)
    (e : f ≫ b.hom = a.hom ≫ g) :
    rebase (a.trans x) (b.trans y) f = rebase x y g := by
  unfold rebase
  rw [Iso.trans_inv, Iso.trans_hom, assoc, ←assoc f, e, assoc, Iso.inv_hom_id_assoc]

lemma tensor (w : Marking W W') (f : DerivedHom X Y) (g : DerivedHom Z W) :
    rebase (x ⊗ᵢ z) (y ⊗ᵢ w) (f ⊗ₘ g) = rebase x y f ⊗ₘ rebase z w g := by
  change (x.inv ⊗ₘ z.inv) ≫ (f ⊗ₘ g) ≫ (y.hom ⊗ₘ w.hom) = _
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]; rfl

end CategoryTheory.HorizontalBar.rebase

end

end OAI
