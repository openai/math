import OAI.CategoryTheory.DG.DerivedBimodule.PointedRetract
import OAI.CategoryTheory.DG.DerivedBimodule.TensorBaseChange
import OAI.CategoryTheory.FilteredDG.MarkedObjects
import OAI.Geometry.ExoticSphere.BigradedTrace.HandleIncidence
import OAI.Geometry.ExoticSphere.BigradedTrace.LayerBounds
import OAI.Geometry.ExoticSphere.HorizontalDescent.HorizontalComparison

/-!
At the exceptional weight the leg maps span the source, and their composites are independent in the
vertex chart. This gives the required injectivity and layer bound.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace BigradedTrace.LayerBounds

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DerivedBimodule
  OAI.CategoryTheory.FilteredDG
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open MonoidalCategory

open OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra (chainMap)

structure ModuleAction (A : Morita.DGAlgebra) (X : Cochain) where
  action : Pairing A.complex X X
  assoc (a b x) : action.e ((mu A).e a b) x = action.e a (action.e b x)
  unit (x) : action.e (A.id ()) x = x

namespace ModuleAction

variable {A B : Morita.DGAlgebra} {X Y : Cochain}

def rep (s : ModuleAction A X) : DGModule A.toCategory where
  C _ := X
  act _ _ := s.action
  assoc' a b x := (s.assoc a b x).symm
  unit := fun _ => s.unit

def ofRepresentation (p : DGModule A.toCategory) : ModuleAction A (p.C ()) where
  action := p.act () ()
  assoc a b x := (p.assoc' a b x).symm
  unit := p.unit ()

abbrev toAlgebraModule (s : ModuleAction A X) := LayerBounds.toAlgebraModule s.rep

def Intertwines (s : ModuleAction A X) (t : ModuleAction B Y) (f : A ⟶ B) (g : X ⟶ Y) :=
  ∀ a x, g (s.action.e a x) = t.action.e (chainMap f a) (g x)

variable {s : ModuleAction A X} {t : ModuleAction B Y} {f : A ⟶ B} {g : X ⟶ Y}

def Intertwines.hom (k : s.Intertwines t f g) : s.toAlgebraModule ⟶ t.toAlgebraModule where
  base := f
  hom := ⟨fun _ => g, k⟩

variable {A' B' : Morita.DGAlgebra} {X' Y' : Cochain}
    {s' : ModuleAction A' X'} {t' : ModuleAction B' Y'} {f' : A' ⟶ B'} {g' : X' ⟶ Y'}

lemma Intertwines.square
    {i : A ⟶ A'} {j : B ⟶ B'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (k : s.Intertwines t f g) (l : s'.Intertwines t' f' g')
    (u : s.Intertwines s' i a) (v : t.Intertwines t' j b)
    (bot : f ≫ j = i ≫ f') (top : g ≫ b = a ≫ g') :
    k.hom ≫ v.hom = u.hom ≫ l.hom :=
  AlgebraModule.underlyingComplex_ext bot top

lemma passesTest_split {I : Type} [Fintype I] {W : I → Cochain}
    {v : ∀ i, ModuleAction A (W i)}
    (a : SumRetract W Y)
    (k : ∀ i, (v i).Intertwines t f (a.incl i))
    (ret : ∀ i x, a.project i (a.incl i x) = x)
    (zero : ∀ i j, i ≠ j → ∀ x, a.project i (a.incl j x) = 0)
    (wf : WeakEq f)
    {Z} {p : ModuleTest Z} {q : DerivedHom t.toAlgebraModule Z}
    (h : ∀ i, p.PassesTest (ho (k i).hom ≫ q)) : p.PassesTest q := by
  let r : ModuleSumRetract (fun i => toBimodule (v i).rep) (toBimodule (restrictRep f t.rep)) :=
    ModuleSumRetract.assemble a (fun i => k i) ret zero
  apply ModuleTest.passesTest_transport wf r
  intro i
  have e : (k i).hom = homologyMap (r.incl i) ≫ restrictionMap f t.rep :=
    AlgebraModule.underlyingComplex_ext (id_comp f).symm rfl
  rw [← e]
  exact h i

def tensor (s : ModuleAction A X) (s' : ModuleAction A' X') : ModuleAction (A ⊗ A') (X ⊗ X') where
  action := Tensor.pair s.action s'.action
  assoc a b x :=
    ((s.rep.externalTensor s'.rep).assoc' (a := ((), ())) (b := ((), ())) a b x).symm
  unit := (s.rep.externalTensor s'.rep).unit ((), ())

lemma Intertwines.pair (k : s.Intertwines t f g) (l : s'.Intertwines t' f' g') :
    (s.tensor s').Intertwines (t.tensor t') (f ⊗ₘ f') (g ⊗ₘ g') :=
  DGModule.interchange (chainMap f) g g (chainMap f') g' g' k l

abbrev scalarMap := (Morita.scalarAlgebra ⊠ Morita.scalarAlgebra).scalar ((), ())

abbrev tensorModule (s : ModuleAction A X) (s' : ModuleAction A' X') : Morita.LeftModule (A ⊗ A') :=
  ((toBimodule s.rep).tensor (toBimodule s'.rep)).res (prodInclusion A A') scalarMap

def whisker (s : ModuleAction A X) (s' : ModuleAction A' X') :
    BimoduleMapOver (prodInclusion A A') scalarMap (toBimodule (s.tensor s').rep)
      ((toBimodule s.rep).tensor (toBimodule s'.rep)) where
  app _ _ := 𝟙 (X ⊗ X')
  left _ _ := rfl
  right x b := (scalar_rpair (tensorModule s s') () x b).symm

abbrev coneClass (k : s.Intertwines t f g) :
    Morita.BalancedPairing (cograph f) (toBimodule s.rep) (toBimodule t.rep) :=
  extensionPairing k.hom

lemma Intertwines.pair_cocart (k : s.Intertwines t f g) (l : s'.Intertwines t' f' g')
    (u : IsCocartesian k.hom) (v : IsCocartesian l.hom) :
    IsCocartesian (k.pair l).hom := by
  refine pairing_quasi (ModuleAction.coneClass (k.pair l))
    ((ModuleAction.coneClass k).tensor (ModuleAction.coneClass l))
    (tensorCograph f f') (whisker s s') (whisker t t') ?_ ?_ ?_ ?_
  · intro _ _ _ x y
    exact pair_arg₂ t.action t'.action g g' x y
  · exact BimoduleMapOver.Quasi.horiz
      (fun _ _ => CochainMap.quasiIso_id (B ⊗ B').complex.cx)
      (fun _ _ => CochainMap.quasiIso_id (X ⊗ X').cx)
      ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩
      (fun _ _ => CochainMap.quasiIso_id (A ⊗ A').complex.cx)
  · exact fun _ _ => CochainMap.quasiIso_id (Y ⊗ Y').cx
  · exact Morita.BalancedPairing.tensor_quasi _ _ u v

abbrev ofModule (U : AlgebraModule) := ofRepresentation U.rep

lemma trace {U V : AlgebraModule} (f : U ⟶ V) :
    (ofModule U).Intertwines (ofModule V) f.base (f.app ()) :=
  fun a x => f.hom.linear a x

def rebuildModule : AlgebraModule ⥤ AlgebraModule where
  obj U := (ofModule U).toAlgebraModule
  map f := (trace f).hom
  map_id _ := rfl
  map_comp _ _ := rfl

lemma rebuildModule_id : rebuildModule = 𝟭 AlgebraModule := rfl

end ModuleAction

namespace Patch

open Functor.LaxMonoidal

abbrev weight := IndexedFiltered.weight (c := .bigraded) () ()

abbrev weightModuleFunctor (w : Weight) : PointedCat .bigraded ⥤ AlgebraModule :=
  PointedCat.weightModules w ⋙ ModuleAction.rebuildModule

lemma weightModuleFunctor_eq (w : Weight) : weightModuleFunctor w = PointedCat.weightModules w := by
  unfold weightModuleFunctor
  rw [ModuleAction.rebuildModule_id]
  rfl

abbrev moduleAction (X : PointedCat .bigraded) (w : Weight) :=
  ModuleAction.ofModule ((PointedCat.weightModules w).obj X)

variable {X X' Y Y' : PointedCat .bigraded} {w : Weight}

lemma weight_link (f : X ⟶ X') (w : Weight) :
    (Patch.moduleAction X w).Intertwines (Patch.moduleAction X' w)
      ((PointedCat.weightModules w).map f).base (((PointedCat.weightModules w).map f).app ()) :=
  ModuleAction.trace _

private abbrev weightIncl (X : PointedCat .bigraded) (w : Weight) :
    (weight w).obj X ⟶ (IndexedFiltered.fiber () ()).obj X :=
  ((X.filtration () ()).weight w).inclusion

private abbrev totalPairing (X : PointedCat .bigraded) := (PointedCat.total.obj X).compPair () () ()

private lemma inside (X : PointedCat .bigraded) (w : Weight) (a x) :
    weightIncl X w ((Patch.moduleAction X w).action.e a x) =
      (totalPairing X).e (weightIncl X 0 a) (weightIncl X w x) := rfl

abbrev tensorAction (X Y : PointedCat .bigraded) (i : WeightSplit w) :=
  (Patch.moduleAction X i.left).tensor (Patch.moduleAction Y i.right)

abbrev tensorModule (X Y : PointedCat .bigraded) (i : WeightSplit w) :=
  (tensorAction X Y i).toAlgebraModule

lemma fused (X Y : PointedCat .bigraded) (i : WeightSplit w) :
    (tensorAction X Y i).Intertwines (Patch.moduleAction (X⊗Y) w) (μ PointedCat.weightZero X Y)
      ((X.filtration () ()).includeSummand (Y.filtration () ()) i) :=
  fun a x => Subtype.ext <|
    DGModule.interchange _ _ _ _ _ _ (inside X i.left) (inside Y i.right) a x

def tensorInclusion (X Y : PointedCat .bigraded) (i : WeightSplit w) :
    tensorModule X Y i ⟶ (weightModuleFunctor w).obj (X⊗Y) :=
  (fused X Y i).hom

lemma passesTest {Z} {t : ModuleTest Z}
    {g : DerivedHom ((weightModuleFunctor w).obj (X⊗Y)) Z}
    (h : ∀ i : WeightSplit w, t.PassesTest (ho (tensorInclusion X Y i) ≫ g)) :
    t.PassesTest g :=
  ModuleAction.passesTest_split ((X.filtration () ()).tensorDecomposition (Y.filtration () ()) w)
    (fused X Y)
    ((X.filtration () ()).projectSummand_same _)
    (fun _ _ => (X.filtration () ()).projectSummand_complementWeight _)
    (WeakEq.iso _) h

variable (f : X ⟶ X') (g : Y ⟶ Y')

abbrev tensorMap (i : WeightSplit w) : tensorModule X Y i ⟶ tensorModule X' Y' i :=
  ((weight_link f i.left).pair (weight_link g i.right)).hom

lemma tensorMap_cocart (i : WeightSplit w)
    (u : IsCocartesian ((weightModuleFunctor i.left).map f))
    (v : IsCocartesian ((weightModuleFunctor i.right).map g)) :
    IsCocartesian (tensorMap f g i) :=
  (weight_link f i.left).pair_cocart (weight_link g i.right) u v

private lemma tensor_map :
    (IndexedFiltered.fiber () ()).map (f ⊗ₘ g) =
      (IndexedFiltered.fiber () ()).map f ⊗ₘ (IndexedFiltered.fiber () ()).map g :=
  IndexedDG.fiber_tensor (IndexedFiltered.total.map f) (IndexedFiltered.total.map g) () ()

private lemma pack_map (i : WeightSplit w) :
    ((IndexedFiltered.weight () () i.left).map f ⊗ₘ (IndexedFiltered.weight () () i.right).map g) ≫
        (X'.filtration () ()).includeSummand (Y'.filtration () ()) i =
      (X.filtration () ()).includeSummand (Y.filtration () ()) i ≫
        (IndexedFiltered.weight () () w).map (f ⊗ₘ g) := by
  let left := (X.filtration () ()).includeSummand (Y.filtration () ()) i
  let right := (X'.filtration () ()).includeSummand (Y'.filtration () ()) i
  let a :=
    (IndexedFiltered.weight () () i.left).map f ⊗ₘ (IndexedFiltered.weight () () i.right).map g
  let b := (IndexedFiltered.weight () () w).map (f ⊗ₘ g)
  apply DFunLike.ext
  intro z
  change right (a z) = b (left z)
  let F := (IndexedFiltered.weight () () i.left).obj X
  let G := (IndexedFiltered.weight () () i.right).obj Y
  change (CategoryTheory.BigradedDG.tensor F G).V at z
  induction z using Tensor.induction with
  | _zero => simp
  | _add _ _ e k => simp only [map_add,e,k]
  | _prod x y =>
    apply Subtype.ext
    change (product ..).e ((IndexedFiltered.fiber () ()).map f x.val)
          ((IndexedFiltered.fiber () ()).map g y.val) =
        (IndexedFiltered.fiber () ()).map (f ⊗ₘ g) ((product ..).e x.val y.val)
    rw [tensor_map]
    rfl

lemma natural_tensorInclusion (i : WeightSplit w) :
    tensorMap f g i ≫ tensorInclusion X' Y' i =
      tensorInclusion X Y i ≫ (weightModuleFunctor w).map (f ⊗ₘ g) :=
  ((weight_link f i.left).pair (weight_link g i.right)).square
    (weight_link (f ⊗ₘ g) w) (fused X Y i) (fused X' Y' i)
    (μ_natural PointedCat.weightZero f g) (pack_map f g i)

end Patch
end BigradedTrace.LayerBounds

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace BigradedTrace.LayerBounds

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DerivedBimodule
  OAI.CategoryTheory.FilteredDG
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open MonoidalCategory

abbrev criticalWeight : Weight := (1, 2)

abbrev criticalModule := PointedCat.weightModules (c := .bigraded) criticalWeight

abbrev criticalMap :=
  (PointedCat.homotopical_weightModules (c := .bigraded) criticalWeight).hoAction

variable {Z : AlgebraModule} {t : ModuleTest Z}

namespace Patch

lemma passesTest_tensorInclusion {X X' Y Y' : PointedCat .bigraded} (i : WeightSplit criticalWeight)
    {g : DerivedHom ((weightModuleFunctor criticalWeight).obj (X⊗Y)) Z}
    (u : X' ⟶ X) (v : Y' ⟶ Y)
    (p : IsCocartesian ((weightModuleFunctor i.left).map u)) (q : IsCocartesian
        ((weightModuleFunctor i.right).map v))
    (h : t.PassesTest (ho ((weightModuleFunctor criticalWeight).map (u ⊗ₘ v)) ≫ g)) :
    t.PassesTest (ho (tensorInclusion X Y i) ≫ g) := by
  refine ModuleTest.PassesTest.cocart (f := tensorMap u v i) ?_ (tensorMap_cocart u v i p q)
  rw [← assoc, ← ho_comp, natural_tensorInclusion, ho_comp, assoc]
  exact h.pre _

private lemma cocart_id (X : PointedCat .bigraded) (w) :
    IsCocartesian ((weightModuleFunctor w).map (𝟙 X)) :=
  cocartesian_weakEq (WeakEq.iso _)

private abbrev acyclic (X : AlgebraModule) := Chains.Acyclic ((module X).c () ())

private lemma vertexComparison {X : PointedCat .bigraded} (w : Weight) (z : w.1 = 0) (n : w ≠ 0)
    (h : IndexedFiltered.VerticallyAcyclic X) : acyclic ((weightModuleFunctor w).obj X) := by
  rcases w with ⟨p,_|k⟩ <;> cases z
  · exact False.elim (n rfl)
  · exact h () () k

private lemma acyclic_pair {X Y : PointedCat .bigraded} {i : WeightSplit criticalWeight}
    (h : acyclic ((weightModuleFunctor i.left).obj X) ∨ acyclic
        ((weightModuleFunctor i.right).obj Y)) :
    acyclic (tensorModule X Y i) := acyclic_tensor h

variable {X Y : PointedCat .bigraded}

lemma passesTest_left_right (u : 𝟙_ _ ⟶ X) (v : 𝟙_ _ ⟶ Y)
    (a : IndexedFiltered.VerticallyAcyclic X) (b : IndexedFiltered.VerticallyAcyclic Y)
    {g : DerivedHom ((weightModuleFunctor criticalWeight).obj (X⊗Y)) Z}
    (l : t.PassesTest (ho ((weightModuleFunctor criticalWeight).map (𝟙 X ⊗ₘ v)) ≫ g))
    (r : t.PassesTest (ho ((weightModuleFunctor criticalWeight).map (u ⊗ₘ 𝟙 Y)) ≫ g)) :
    t.PassesTest g := by
  apply passesTest
  intro i
  by_cases nl : i.left = 0
  · exact passesTest_tensorInclusion i u (𝟙 Y) (by rw [nl, weightModuleFunctor_eq]; exact weightModules_zero_cocartesian u) (cocart_id _ _) r
  by_cases nr : i.right = 0
  · exact passesTest_tensorInclusion i (𝟙 X) v (cocart_id _ _) (by rw [nr, weightModuleFunctor_eq]; exact weightModules_zero_cocartesian v) l
  have sum : i.left.1 + i.right.1 = 1 := congrArg Prod.fst i.add_eq
  apply ModuleTest.passesTest_acyclic
  change acyclic (tensorModule X Y i)
  apply acyclic_pair
  by_cases z : i.left.1 = 0
  · exact .inl (vertexComparison _ z nl a)
  · exact .inr (vertexComparison _ (by omega) nr b)

lemma passesTest_tensor (u : 𝟙_ _ ⟶ X) (v : 𝟙_ _ ⟶ Y)
    (a : IndexedFiltered.VerticallyAcyclic X) (b : IndexedFiltered.VerticallyAcyclic Y)
    {g : DerivedHom (criticalModule.obj (X⊗Y)) Z}
    (l : t.PassesTest (ho (criticalModule.map (𝟙 X ⊗ₘ v)) ≫ g))
    (r : t.PassesTest (ho (criticalModule.map (u ⊗ₘ 𝟙 Y)) ≫ g)) :
    t.PassesTest g := by
  revert g
  unfold criticalModule
  rw [← weightModuleFunctor_eq]
  intro _ l r
  exact passesTest_left_right u v a b l r

end Patch

variable {v l r : FilteredAlgebra}

lemma passesTest_split (s : FilteredAlgebra.Split v l r)
    {g : DerivedHom (criticalModule.obj v.filtration) Z}
    (a : t.PassesTest (criticalMap s.head ≫ g)) (b : t.PassesTest (criticalMap s.tail ≫ g)) :
    t.PassesTest g := by
  apply ModuleTest.PassesTest.iso (f := criticalMap s.filtration.inv)
  apply Patch.passesTest_tensor s.pointL s.pointR l.generic r.generic
  · have := (WeakEq.iso (criticalModule.map (ρ_ l.filtration).inv)).isIso
    apply ModuleTest.PassesTest.iso (f := ho (criticalModule.map (ρ_ l.filtration).inv))
    rw [← assoc, ← ho_comp, ← criticalModule.map_comp, id_tensorHom]
    rw [FilteredAlgebra.Split.head, HoAction.comp, criticalMap, Homotopical.hoAction_apply,
        Homotopical.map_ho, assoc] at a
    exact a
  · have := (WeakEq.iso (criticalModule.map (λ_ r.filtration).inv)).isIso
    apply ModuleTest.PassesTest.iso (f := ho (criticalModule.map (λ_ r.filtration).inv))
    rw [← assoc, ← ho_comp, ← criticalModule.map_comp, tensorHom_id]
    rw [FilteredAlgebra.Split.tail, HoAction.comp, criticalMap, Homotopical.hoAction_apply,
        Homotopical.map_ho, assoc] at b
    exact b

private lemma passesTest_weightModule {X : PointedCat .bigraded} {w}
    (h : Chains.Acyclic ((PointedCat.weightModule X w).c () ()))
    {g : DerivedHom ((PointedCat.weightModules w).obj X) Z} : t.PassesTest g :=
  ModuleTest.passesTest_acyclic (X := (PointedCat.weightModules w).obj X) h g

lemma passesTest_stack {n} (s : FilteredAlgebra.Stack l n v)
    {g : DerivedHom (criticalModule.obj v.filtration) Z}
    (h : ∀ i, t.PassesTest (criticalMap (s.key i) ≫ g)) :
    t.PassesTest g := by
  induction s with
  | nil e =>
    apply ModuleTest.PassesTest.iso (f := criticalMap e.inv)
    exact passesTest_weightModule (weightModule_unit (w := criticalWeight) (by decide))
  | cons z s ih =>
    apply passesTest_split z
    · simpa only [FilteredAlgebra.key_zero] using h 0
    · apply ih
      intro i
      simpa only [FilteredAlgebra.key_succ, HoAction.comp, assoc] using h i.succ

lemma span_stack {n} (s : FilteredAlgebra.Stack l n v)
    {I : Type} [Fintype I] (e : Fin n ≃ I)
    (R : Morita.RightModule (PointedCat.weightZero.obj v.filtration)) (r : Degree) :
    TestedSpanning (fun i => criticalMap (s.key (e.symm i))) R r := by
  refine ModuleTest.span fun _ h => passesTest_stack s ?_
  intro i
  rw [comp_id]
  simpa only [Equiv.symm_apply_apply] using h (e i)

end BigradedTrace.LayerBounds

end

end OAI.Geometry.ExoticSphere

/-! ## Testing the exceptional map -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace BigradedTrace.LayerBounds

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule JetCharts OAI.CategoryTheory.FilteredDG
  _root_.CategoryTheory Category

section

variable {I : Type} [Fintype I] {X Y : AlgebraModule} {U V : I → AlgebraModule}
variable {f : ∀ i, DerivedHom (U i) X} {g : ∀ i, DerivedHom (V i) Y}
variable {S : Morita.RightModule X.base} {R : Morita.RightModule Y.base} {r : Degree}

lemma cross_jointly (h : TestedIndependent f S r)
    (e : Ho.of X ≅ Ho.of Y)
    (tiles : ∀ i, ∃ a : Ho.of (U i) ≅ Ho.of (V i),
       a.hom ≫ g i = f i ≫ e.hom)
    (coin : S.zeroMark = R.zeroMark ⋈ₘ adjointClass (derivedAlgebra e.hom)) :
    TestedIndependent g R r := by
  choose a ha using tiles
  refine h.pre (fun i => (a i).inv) e.inv ?_ ?_
  · rw [coin, MarkedClass.assoc, ← adjointClass_comp, ← HoAction.comp, e.inv_hom_id,
        HoAction.id, adjointClass_id, MarkedClass.compose_unit]
  · intro i
    rw [← cancel_epi (a i).hom, Iso.hom_inv_id_assoc,
      ← assoc, ha, assoc, e.hom_inv_id, comp_id]

end

lemma exists_restrictedModule {A B : Morita.DGAlgebra} (D) (w : DerivedHom A B)
    (u : ∀ x ∈ D, IsUnit ((quasiFunctorClass w).algebraMap x)) {T : Morita.RightModule B} {b}
      (h : T.VanishesBelow b) :
    ∃ S : Morita.RightModule A, LocalModule D S ∧ S.VanishesBelow b ∧
      S.zeroMark = T.zeroMark ⋈ₘ adjointClass w := by
  let r := (representative w).rightAdjointData
  refine ⟨_, (localModule_bearer r T).mpr ?_, bearer_lower _ h, ?_⟩
  · rw [(Represents.representative w).ring]
    rintro _ ⟨x, hx, rfl⟩
    exact localModule_unit _ _ (u x hx)
  · rw [(Represents.representative w).adjointClass r]
    exact zeroMarkedClass_left T r.pointedBimodule

variable {c : SurfaceAlgebras} {a : c.Layers}

lemma independent_vertex {v : FilteredAlgebra} (j : v.LocalChart a .pants)
    {U : Legs .pants → AlgebraModule} {g : ∀ i, DerivedHom (U i) (criticalModule.obj v.filtration)}
    (s : a.Binary)
    (tiles : ∀ i, ∃ e : Ho.of (a.layerRep .annulus 0 2) ≅ Ho.of (U i),
      e.hom ≫ g i = ho (a.ray i) ≫ (j.layerChart.layer 0 2).hom)
    {R : Morita.RightModule (PointedCat.weightZero.obj v.filtration)} {b r}
    (h : DescendsBounded v.lift R b) (l : totalDegree r < b+2) :
    TestedIndependent g R r := by
  obtain ⟨T, low, p⟩ := h
  obtain ⟨S, t, m, k⟩ := exists_restrictedModule _ _ (j.inverts true) low
  refine cross_jointly ((s S t b m).testedIndependent l) (j.layerChart.layer 0 2) tiles ?_
  have eq : derivedAlgebra (j.layerChart.layer 0 2).hom = j.layerChart.base.hom :=
    j.layerChart.agrees_on_base 0 2
  rw [eq]
  change _ = R.zeroMark ⋈ₘ _
  rw [p, k, adjointClass_comp, MarkedClass.assoc]

variable {n : ℕ} {slot x y : FilteredAlgebra}

lemma critical
    (j : y.LocalChart a .pants) (s : a.Binary)
    (f : x.filtration ⟶ y.filtration) (stack : slot.Stack n x)
    (e : Fin n ≃ Legs .pants)
    (tiles : ∀ i, ∃ z : Ho.of (a.layerRep .annulus 0 2) ≅ Ho.of (criticalModule.obj slot.filtration),
      z.hom ≫ criticalMap (stack.key i ≫ ho f) =
        ho (a.ray (e i)) ≫ (j.layerChart.layer 0 2).hom) :
    Critical x y f := by
  intro R b h r l
  let u (i : Legs .pants) := criticalMap (stack.key (e.symm i))
  let g (i : Legs .pants) := u i ≫ ho (criticalModule.map f)
  have v : TestedIndependent g R r := by
    refine independent_vertex j s ?_ h l
    intro i
    have w := tiles (e.symm i)
    rw [HoAction.comp, criticalMap, Homotopical.hoAction_apply, Homotopical.hoAction_apply,
        Homotopical.map_ho, e.apply_symm_apply] at w
    exact w
  exact inj_mapBarH_of_testedIndependent (f := u) (criticalModule.map f) R
    (span_stack stack e _ _) v

lemma criticalBound_of_binary {L T} {d : DerivedHom L T} (h : IncidenceSquare a d)
    (s : a.Binary) : CriticalBound h :=
  critical (x := jointExtension h) (y := vertexExtension h) h.pants s h.place.filtration
    h.stack h.order fun i => (h.leg i).along

end BigradedTrace.LayerBounds

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace.HandleIncidence

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Incidence Decomposition Skein.EnhancedSewing Charge.Collar JetCharts JetBounds SlotAction
  OAI.CategoryTheory.HorizontalBar LayerBounds

variable {r : HeightSplitting} {P : SeamDecomposition r}
variable {H : Morita.PerfectHulls} {b : CylinderOps} {R : PhasedCategories}
  {D : AnnularWords.AnnularModel R b} {L : CurrentCharacterization}
variable {pin : Morita.DegreeZeroClass (AnnularWords.vacuumEnd D.models R) ()}
  {F : CollarData H b pin P}
variable {T : JetRealization L D} {Z : AnnularWords.AnnulusInTorus D.models}
  {j : IntegrationFiltration T Z}
variable {c : SurfaceAlgebras} {a : c.Layers} {k : GenericLocalization F}
  {m : AnnularComparison a j pin}
variable {l : Morita.JetLocalizations} {p : ClassicalComparison k m} {s : m.LocalizedComparison}

variable (o : HandleIncidence l p s) (u : HorizontalDescent.HorizontalComparison o.pair)

def terrace (i) (h) :=
  levels (o.incidenceSquare i h) (u.factorizations i h) (u.markedSquares i h)
    (layer_bound (o.incidenceSquare i h) s.weightBounds)

def ascent (i) (h) : AxisComparison.FilteredComparison (u.factorizations i h) :=
  (terrace o u i h).val

lemma exceptionalLayerBound (k : a.Binary) (i) (h) :
    AxisComparison.ExceptionalLayerBound (ascent o u i h) :=
  (terrace o u i h).property (criticalLayer_bound _ s.weightBounds (criticalBound_of_binary _ k))

end BigradedTrace.HandleIncidence

end

end OAI.Geometry.ExoticSphere
