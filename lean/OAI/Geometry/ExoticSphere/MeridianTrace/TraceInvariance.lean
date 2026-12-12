import OAI.CategoryTheory.DG.MoritaTensor
import OAI.CategoryTheory.DG.TraceIsomorphism
import OAI.Geometry.ExoticSphere.MeridianTrace.TraceAdditivity

/-!
Morita equivalence preserves the derived trace and its marked classes. For a compatible pair of
arrows these classes identify with Hochschild traces.
-/

/-!
## Morita invariance of derived shadow, with entrances

Across a Morita equivalence and a pointwise quasi-isomorphism of kernels over that
equivalence, we produce a graded homology isomorphism of derived shadows, compatible with
the maps of legs.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MeridianTrace
open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat MonoidalCategory
open OAI.CategoryTheory.DG.Grassmann (chainHom)

section
variable {X Y Z : Cochain} {I : Type*}

/-- Mark-preserving graded homology isomorphism exists. -/
def IdentifiesClasses (x : I → Morita.Cohomology X) (y : I → Morita.Cohomology Y) : Prop :=
  ∃ p : Morita.CohomologyMap X Y, Function.Bijective p ∧ ∀ i, p (x i) = y i

namespace IdentifiesClasses

theorem refl (x : I → Morita.Cohomology X) : IdentifiesClasses x x :=
  ⟨Morita.CohomologyMap.id X, Function.bijective_id, fun _ => rfl⟩

theorem pointwise {x y : I → Morita.Cohomology X} (h : ∀ i, x i = y i) : IdentifiesClasses x y := by
  rw [funext h]; exact refl _

variable {x : I → Morita.Cohomology X} {y : I → Morita.Cohomology Y} {z : I → Morita.Cohomology Z}

theorem symm (h : IdentifiesClasses x y) : IdentifiesClasses y x :=
  let ⟨p, b, e⟩ := h
  ⟨p.inv b, p.inv_bijective b, fun i => by rw [← e, p.inv_apply]⟩

theorem trans (h : IdentifiesClasses x y) (k : IdentifiesClasses y z) : IdentifiesClasses x z :=
  let ⟨p, b, e⟩ := h
  let ⟨q, c, d⟩ := k
  ⟨q.comp p, c.comp b, fun i => by rw [Morita.CohomologyMap.comp_apply, e, d]⟩

theorem reindex (h : IdentifiesClasses x y) {J : Type*} (i : J → I) :
    IdentifiesClasses (fun j => x (i j)) (fun j => y (i j)) :=
  let ⟨p, b, e⟩ := h
  ⟨p, b, fun _ => e _⟩

end IdentifiesClasses
end

variable {A B : DGCat}

open OAI.CategoryTheory.DG.DGModule (pull ProjectivelyCofibrant)

lemma resolvedModule_hp (M : Kernel A A) : ProjectivelyCofibrant (resolvedModule M) :=
  (DGModule.free_iff _).mp (cofibrant_replacement M)

abbrev envelopingMap (F : A ⟶ B) := F ⊗ₘ opp.map F

abbrev restrictBimodule (F : A ⟶ B) (N : Kernel B B) : Kernel A A :=
  (pull (envelopingMap F)).obj N

variable {M : Kernel A A} {N : Kernel B B}
    (F : A ⟶ B) (u : M ⟶ restrictBimodule F N)

lemma leg_meridianPlacement (a : A.Obj) :
    coend.leg M a ≫ coend.over F u =
    (DGModule.ev (A := A ⊗ opp.obj A) (a, a)).map u ≫ coend.leg N (F.obj a) :=
  Grassmann.faithful fun x =>
    (Grassmann.map_comp (coend.leg M a) (coend.over F u) x).trans ((coend.over_coendι F u a x).trans
      (Grassmann.map_comp ((DGModule.ev (A := A ⊗ opp.obj A) (a, a)).map u) (coend.leg N (F.obj a)) x).symm)

abbrev mapDiagonal (a : A.Obj) :
    Morita.CohomologyMap (M.C (a, a)) (N.C (F.obj a, F.obj a)) :=
  cohomologyMap ((DGModule.ev (A := A ⊗ opp.obj A) (a, a)).map u)

/-- Source an `ProjectivelyCofibrant` kernel. -/
theorem ordinary_map (f : MoritaEquivalence F) (w : WeakEq u) (h : ProjectivelyCofibrant M) :
    ∃ p : Morita.CohomologyMap (coend M) (derivedCoend N),
      Function.Bijective p ∧ ∀ a x, p (cohomologyMap (coend.leg M a) x) =
        derivedCoend.leg N (F.obj a) (mapDiagonal F u a x) := by
  let z : restrictBimodule F (resolvedModule N) ⟶ restrictBimodule F N :=
    (pull (envelopingMap F)).map (augment.app N)
  have tz : DGModule.TrivialFibration z :=
    ((DGModule.trivialFib_iff _).mp (trivialFib_augment N)).pull _
  obtain ⟨v, rfl⟩ := h z tz u
  have wz : WeakEq z := fun a => (tz a).2
  have wv : WeakEq v := wz.left.mp w
  refine ⟨cohomologyMap (coend.over F v), cohomologyMap_bij _
    (coend.weakEq_over f h (resolvedModule_hp N) wv), ?_⟩
  intro a x
  refine (cohomologyMap_comp ..).symm.trans ?_
  rw [leg_meridianPlacement, cohomologyMap_comp, mapDiagonal, Functor.map_comp, cohomologyMap_comp]
  exact (derivedCoend.leg_aug N (F.obj a) (mapDiagonal F v a x)).symm

theorem derived_map (f : MoritaEquivalence F) (w : WeakEq u) :
    ∃ p : Morita.CohomologyMap (derivedCoend M) (derivedCoend N),
      Function.Bijective p ∧ ∀ a x, p (derivedCoend.leg M a x) =
        derivedCoend.leg N (F.obj a) (mapDiagonal F u a x) := by
  obtain ⟨p, b, c⟩ := ordinary_map F (augment.app M ≫ u) f
    ((weakEq_augment M).comp w) (resolvedModule_hp M)
  refine ⟨p, b, ?_⟩
  intro a x
  obtain ⟨y, rfl⟩ := ((resolutionAugmentation M).bij (resolutionAugmentation_we _) a a).surjective x
  rw [resolutionAugmentation_leg]
  refine (c a y).trans ?_
  rw [mapDiagonal, Functor.map_comp, cohomologyMap_comp]
  rfl

namespace HochschildChains

def diagonalMap : diagonalModule A ⟶ restrictBimodule F (diagonalModule B) :=
  (TotalKernel.diag.map F).hom

theorem unitClass_natural (h : MoritaEquivalence F) :
    IdentifiesClasses (unitClass A) (fun a => unitClass B (F.obj a)) := by
  obtain ⟨p, b, c⟩ := derived_map F (diagonalMap F) h
    (fun a => h.1 a.2 a.1)
  refine ⟨p, b, fun a => (c a _).trans (congrArg (includeClass B (F.obj a)) ?_)⟩
  exact Cochain.cl_congr _ (F.map_unit _)

/-- Morita invariance at selected objects. -/
theorem ally_marks (h : MoritaEquivalence F)
    {I : Type*} (a : I → A.Obj) (b : I → B.Obj)
    (e : ∀ i, B.bundled.Iso (F.obj (a i)) (b i)) :
    IdentifiesClasses (fun i => unitClass A (a i)) (fun i => unitClass B (b i)) :=
  ((unitClass_natural F h).reindex a).trans (IdentifiesClasses.pointwise fun i => same (e i))

end HochschildChains
end MeridianTrace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false

namespace MeridianTrace

open _root_.CategoryTheory Category Functor
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat

structure MarkedArrowPair (I : Type) where
  source : DGCat
  target : DGCat
  first : source ⟶ target
  second : source ⟶ target
  object : I → source.Obj
  classAt (i : I) : target.bundled.cohomology (first.obj (object i)) (second.obj (object i))

namespace MarkedArrowPair
variable {I : Type}

def trivial (A : DGCat) (key : I → A.Obj) : MarkedArrowPair I where
  source := A
  target := A
  first := 𝟙 _
  second := 𝟙 _
  object := key
  classAt _ := A.bundled.one _

structure CommutativeSquare (k l : MarkedArrowPair I) where
  a : k.source ⟶ l.source
  m : k.target ⟶ l.target
  first_comm : k.first ≫ m = a ≫ l.first
  second_comm : k.second ≫ m = a ≫ l.second

def CommutativeSquare.carry {k l : MarkedArrowPair I} (p : CommutativeSquare k l) (i : I) :
    Morita.CohomologyMap
      (k.target.homComplex (k.first.obj (k.object i)) (k.second.obj (k.object i)))
      (l.target.homComplex (l.first.obj (p.a.obj (k.object i))) (l.second.obj (p.a.obj (k.object i)))) :=
  Morita.CohomologyMap.ofMap (on p.m (obj_congr p.first_comm _) (obj_congr p.second_comm _))

structure Equivalence (k l : MarkedArrowPair I) extends CommutativeSquare k l where
  source_equivalence : WeakEq a
  target_equivalence : WeakEq m
  comparisonIso (i) : l.source.bundled.Iso (a.obj (k.object i)) (l.object i)
  preserve (i) :
    BarGluing.mapAt l.second rfl rfl (comparisonIso i).val ⋄ toCommutativeSquare.carry i (k.classAt i) =
      l.classAt i ⋄ BarGluing.mapAt l.first rfl rfl (comparisonIso i).val

def Equivalent : MarkedArrowPair I → MarkedArrowPair I → Prop :=
  Relation.EqvGen (fun k l => Nonempty (Equivalence k l))

def EquivalentToTrivial (k : MarkedArrowPair I) : Prop :=
  ∃ A b, k.Equivalent (trivial A b)

end MarkedArrowPair
end MeridianTrace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MeridianTrace
open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat MonoidalCategory
open OAI.CategoryTheory.DG.Grassmann (chainHom)

private lemma conjugate {I : Type} {D : Morita.IndexedCategory I} (P : Morita.Bimodule D D)
    {a b : I}
    (v : Morita.CohomologyIso D a b) (m : P.cohomology a a) (n : P.cohomology b b)
    (h : P.leftAction v.val m = P.rightAction n v.val) :
    P.leftAction v.inv (P.leftAction v.val m) = m ∧ P.rightAction (P.leftAction v.val m) v.inv =
      n :=
  ⟨by rw [← Morita.leftAction_assoc, v.inverse_laws.2, Morita.one_leftAction],
    by rw [h, Morita.rightAction_assoc, v.inverse_laws.1, Morita.rightAction_one]⟩

lemma slide_iso {A : DGCat} (M : Kernel A A) {a b : A.Obj}
    (v : A.bundled.Iso a b) (m : M.bimodule.cohomology a a) (n : M.bimodule.cohomology b b)
    (h : M.bimodule.leftAction v.val m = M.bimodule.rightAction n v.val) :
    derivedCoend.leg M a m = derivedCoend.leg M b n := by
  have k := slide_zero M v.inv_degree (M.bimodule.leftAction v.val m)
  exact (congrArg (derivedCoend.leg M a) (conjugate M.bimodule v m n h).1.symm).trans
    (k.trans (congrArg (derivedCoend.leg M b) (conjugate M.bimodule v m n h).2))

section
open OAI.CategoryTheory.DG.Grassmann

lemma cohomologyPairing_map {X Y Z X' Y' : Cochain} (p : Pairing X Y Z) (q : Pairing X' Y' Z)
    (f : X ⟶ X') (g : Y ⟶ Y')
    (e : ∀ a b, bi p a b = bi q (Grassmann.map f a) (Grassmann.map g b))
    (x : Morita.Cohomology X) (y : Morita.Cohomology Y) :
    p.H.e x y = q.H.e (cohomologyMap f x) (cohomologyMap g y) := by
  obtain ⟨_, _, rfl⟩ := X.surj x
  obtain ⟨_, _, rfl⟩ := Y.surj y
  rw [Pairing.H_cl, cohomologyMap_cl, cohomologyMap_cl, Pairing.H_cl]
  exact Cochain.cl_congr _ ((pair_naturality_iff p q f g (𝟙 Z)).mp
    (fun a b => (Grassmann.map_id _).trans (e a b)) _ _)

lemma cohomologyPairing_map_left {X Y Z X' : Cochain} (p : Pairing X Y Z) (q : Pairing X' Y Z)
    (f : X ⟶ X')
    (e : ∀ a b, bi p a b = bi q (Grassmann.map f a) b)
    (x : Morita.Cohomology X) (y : Morita.Cohomology Y) :
    p.H.e x y = q.H.e (cohomologyMap f x) y := by
  simpa only [cohomologyMap_id] using cohomologyPairing_map p q f (𝟙 Y)
    (fun _ _ => by rw [map_id, e]) x y

lemma cohomologyPairing_map_right {X Y Z Y' : Cochain} (p : Pairing X Y Z) (q : Pairing X Y' Z)
    (g : Y ⟶ Y')
    (e : ∀ a b, bi p a b = bi q a (Grassmann.map g b))
    (x : Morita.Cohomology X) (y : Morita.Cohomology Y) :
    p.H.e x y = q.H.e x (cohomologyMap g y) := by
  simpa only [cohomologyMap_id] using cohomologyPairing_map p q (𝟙 X) g
    (fun _ _ => by rw [map_id, e]) x y

variable {A B C D : DGCat} (F : A ⟶ C) (G : B ⟶ D) (N : Kernel C D)

abbrev restrictAlong : Kernel A B :=
  DGModule.restrict (F ⊗ₘ opp.map G) N

lemma rescaleHeight_act {a a' : A.Obj} {b b' : (opp.obj B).Obj}
    (x : GrassmannHom A a a') (y : GrassmannHom (opp.obj B) b b') (m) :
    act (restrictAlong F G N) (tensorHom x y) m =
      act N (tensorHom (via F x) (via (opp.map G) y)) m :=
  (act_restrict ..).trans (congrArg (act N · m) (via_tensorHom ..))

variable {a a' : A.Obj} {b b' : B.Obj}

attribute [local irreducible] Grassmann.act Grassmann.map Grassmann.bi

lemma rescaleHeight_lact (x : A.bundled.cohomology a a')
    (m : (restrictAlong F G N).bimodule.cohomology a b) :
    (restrictAlong F G N).bimodule.leftAction x m =
      N.bimodule.leftAction (j := G.obj b) (BarGluing.mapAt F rfl rfl x) m := by
  refine cohomologyPairing_map_left ((restrictAlong F G N).bimodule.pairLeft a a' b) (N.bimodule.pairLeft (F.obj a)
      (F.obj a') (G.obj b))
    (viaHom F a a') ?_ x m
  intro u v
  refine (Kernel.leftAct_bimodule (restrictAlong F G N) u v).trans ?_
  refine Eq.trans ?_ (Kernel.leftAct_bimodule N (via F u) (j := G.obj b) v).symm
  refine (act_column ..).trans ?_
  refine Eq.trans ?_ (act_column ..).symm
  exact (rescaleHeight_act ..).trans (congrArg (fun z => act N (tensorHom (via F u) z) v)
    (via_ident (A := opp.obj B) (opp.map G) (a := b)))

lemma rescaleHeight_ract (m : (restrictAlong F G N).bimodule.cohomology a b)
    (y : B.bundled.cohomology b' b) :
    (restrictAlong F G N).bimodule.rightAction m y =
      N.bimodule.rightAction (i := F.obj a) m (BarGluing.mapAt G rfl rfl y) := by
  refine cohomologyPairing_map_right ((restrictAlong F G N).bimodule.pairRight ..)
    (N.bimodule.pairRight (F.obj a) _ _)
    (viaHom G b' b) ?_ m y
  intro u v
  refine (Kernel.rightAct_bimodule (restrictAlong F G N) v u).trans ?_
  refine Eq.trans ?_ (Kernel.rightAct_bimodule N (via G v) (i := F.obj a) u).symm
  refine (act_row ..).trans ?_
  refine Eq.trans ?_ (act_row ..).symm
  exact (rescaleHeight_act ..).trans (congrArg₂ (fun z w => act N (tensorHom z w) u)
    (via_ident F (a := a)) (via_opp_op G v))

end

namespace MarkedArrowPair

variable {I : Type} (k : MarkedArrowPair I)

abbrev lateral := k.second ⊗ₘ opp.map k.first

abbrev scale : Kernel k.source k.source :=
  DGModule.restrict k.lateral (HochschildChains.diagonalModule k.target)

abbrev place (i : I) :=
  derivedCoend.leg k.scale (k.object i) (k.classAt i)

abbrev ring (i : I) :=
  HochschildChains.unitClass k.source (k.object i)

lemma leftAction_eq_mapAt_comp {a b : k.source.Obj} (v : k.source.bundled.cohomology a b)
    (m : k.scale.bimodule.cohomology a a) :
    k.scale.bimodule.leftAction v m = BarGluing.mapAt k.second rfl rfl v ⋄ m :=
  (rescaleHeight_lact k.second k.first (HochschildChains.diagonalModule k.target) v m).trans (HochschildChains.diagonalModule_lact ..)

lemma rightAction_eq_comp_mapAt {a b : k.source.Obj} (v : k.source.bundled.cohomology a b)
    (n : k.scale.bimodule.cohomology b b) :
    k.scale.bimodule.rightAction n v = (show k.target.bundled.cohomology (k.first.obj b) (k.second.obj b) from n) ⋄ BarGluing.mapAt k.first rfl rfl v :=
  (rescaleHeight_ract k.second k.first (HochschildChains.diagonalModule k.target) n v).trans (HochschildChains.diagonalModule_ract ..)

open OAI.CategoryTheory.DG.DGModule

private lemma cohomologyMap_cast {A B : DGCat} {F G : A ⟶ B} (e : F = G)
    {M : DGModule A} {N : DGModule B} (u : M ⟶ restrict F N) (a : A.Obj) :
    HEq (cohomologyMap ((DGModule.ev a).map (overCast e u))) (cohomologyMap ((DGModule.ev a).map u)) := by subst e; rfl

private lemma cohomologyMap_on {A B : DGCat} (F : A ⟶ B) {a b : A.Obj} {x y : B.Obj}
    (e : F.obj a = x) (e' : F.obj b = y) :
    HEq (cohomologyMap (on F rfl rfl (a:=a) (b:=b))) (cohomologyMap (on F e e')) := by cases e; cases e'; rfl

variable {k} {l : MarkedArrowPair I}

lemma CommutativeSquare.box (p : CommutativeSquare k l) :
    k.lateral ≫ envelopingMap p.m = envelopingMap p.a ≫ l.lateral := by
  unfold envelopingMap lateral
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    ← Functor.map_comp, ← Functor.map_comp, p.second_comm, p.first_comm]

def CommutativeSquare.low (p : CommutativeSquare k l) :
    k.scale ⟶ restrict (k.lateral ≫ envelopingMap p.m) (HochschildChains.diagonalModule l.target) :=
  (pull k.lateral).map (HochschildChains.diagonalMap p.m)

def CommutativeSquare.scaleMap (p : CommutativeSquare k l) :
    k.scale ⟶ restrictBimodule p.a l.scale :=
  show k.scale ⟶ restrict _ (HochschildChains.diagonalModule l.target) from overCast p.box p.low

lemma CommutativeSquare.scaleMap_weakEq (p : CommutativeSquare k l) (h : MoritaEquivalence p.m) :
    WeakEq p.scaleMap :=
  (overCast_weakEq p.box p.low).mpr (fun x =>
    h.1 (k.first.obj x.2) (k.second.obj x.1))

lemma CommutativeSquare.transport_basis (p : CommutativeSquare k l) (i : I) :
    mapDiagonal p.a p.scaleMap (k.object i) = p.carry i :=
  eq_of_heq ((cohomologyMap_cast p.box p.low (k.object i, k.object i)).trans
    (cohomologyMap_on p.m (obj_congr p.first_comm (k.object i)) (obj_congr p.second_comm (k.object i))))

theorem Equivalence.place (s : Equivalence k l) : IdentifiesClasses k.place l.place := by
  obtain ⟨p, b, c⟩ :=
    derived_map s.a s.toCommutativeSquare.scaleMap s.source_equivalence
      (s.toCommutativeSquare.scaleMap_weakEq s.target_equivalence)
  refine ⟨p, b, fun i => (c _ (k.classAt i)).trans ?_⟩
  refine (congrArg (derivedCoend.leg l.scale (s.a.obj (k.object i)))
    (DFunLike.congr_fun (s.toCommutativeSquare.transport_basis i) (k.classAt i))).trans ?_
  let m : l.scale.bimodule.cohomology (s.a.obj (k.object i)) (s.a.obj (k.object i)) :=
    s.toCommutativeSquare.carry i (k.classAt i)
  exact slide_iso l.scale (s.comparisonIso i) m (l.classAt i)
    ((leftAction_eq_mapAt_comp l (s.comparisonIso i).val m).trans ((s.preserve i).trans
      (rightAction_eq_comp_mapAt l (s.comparisonIso i).val (l.classAt i)).symm))

theorem Equivalence.ring (s : Equivalence k l) : IdentifiesClasses k.ring l.ring :=
  HochschildChains.ally_marks s.a s.source_equivalence k.object l.object s.comparisonIso

lemma plain (A : DGCat) (a : I → A.Obj) :
    IdentifiesClasses (trivial A a).place (trivial A a).ring := by
  obtain ⟨p, b, c⟩ := derived_map (N := HochschildChains.diagonalModule A) (𝟙 A)
    (𝟙 (restrictBimodule (𝟙 A) (HochschildChains.diagonalModule A)))
    (show WeakEq (𝟙 A) from WeakEq.iso _) (WeakEq.iso _)
  refine ⟨p, b, fun i => (c (a i) (A.bundled.one (a i))).trans ?_⟩
  exact congrArg (HochschildChains.includeClass A (a i)) (cohomologyMap_id _)

lemma Equivalent.both (h : k.Equivalent l) :
    IdentifiesClasses k.place l.place ∧ IdentifiesClasses k.ring l.ring := by
  induction h with
  | rel _ _ h =>
      obtain ⟨s⟩ := h
      exact ⟨s.place, s.ring⟩
  | refl => exact ⟨.refl _, .refl _⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih jh => exact ⟨ih.1.trans jh.1, ih.2.trans jh.2⟩

theorem EquivalentToTrivial.identifiesClasses (h : k.EquivalentToTrivial) :
    IdentifiesClasses k.place k.ring :=
  let ⟨_, _, w⟩ := h
  w.both.1.trans ((plain ..).trans w.both.2.symm)

end MarkedArrowPair
end MeridianTrace

end

end OAI.Geometry.ExoticSphere
