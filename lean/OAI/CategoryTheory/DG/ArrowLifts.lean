import OAI.CategoryTheory.DG.AsphericCovers
import OAI.CategoryTheory.DG.DiagramLifting
import OAI.CategoryTheory.DG.NerveProducts

/-!
Categories of lifts of individual arrows control the homotopy fibers of a diagram lift. Projection
to the slots describes the induced maps on these fibers.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Limits Functor Category

namespace Displayed
variable {J : Type} [SmallCategory J] (W : Displayed.{0, 0, 0, 0} J)

structure SmallFiber (i : J) where
  val : W.Obj i

instance (i) : SmallCategory (W.SmallFiber i) where
  Hom x y := W.Hom (𝟙 i) x.val y.val
  id x := W.id' x.val rfl
  comp a b := W.comp' a b (id_comp _)
  id_comp a := W.id_comp' rfl a
  comp_id a := W.comp_id' a rfl
  assoc a b c := W.assoc' a b c (id_comp _) (id_comp _) (id_comp _) (id_comp _)

def fiberInclusion (i : J) : W.SmallFiber i ⥤ W.Total where
  obj x := ⟨i, x.val⟩
  map u := totalHom u
  map_id _ := rfl
  map_comp a b := totalHom_comp a b (id_comp _)

def toFiber (i : J) : W.SmallFiber i ⥤ W.fst.Fiber i where
  obj x := ⟨(W.fiberInclusion i).obj x, rfl⟩
  map u := ⟨(W.fiberInclusion i).map u, (SameEdge.refl (𝟙 i)).lift⟩
  map_id _ := rfl
  map_comp a b := Subtype.ext ((W.fiberInclusion i).map_comp a b)

instance (i : J) : (W.fiberInclusion i).Faithful where
  map_injective h := arrow_inj.mp h

instance (i : J) : (W.toFiber i).IsEquivalence where
  faithful := ⟨fun e => (W.fiberInclusion i).map_injective (congrArg Subtype.val e)⟩
  full := ⟨fun f => by
    obtain ⟨u, e⟩ := exists_overHom f.1 (fiber_edge f).eq
    exact ⟨u, Subtype.ext e⟩⟩
  essSurj := ⟨by
    rintro ⟨⟨j, x⟩, e⟩
    change j = i at e; subst j
    exact ⟨⟨x⟩, ⟨Iso.refl _⟩⟩⟩

variable {W} {i j : J} {x x' : W.SmallFiber i} {f : i ⟶ j}

structure LiftFrom (W : Displayed.{0, 0, 0, 0} J) (x : W.SmallFiber i) (f : i ⟶ j) where
  tgt : W.SmallFiber j
  step : W.Hom f x.val tgt.val

namespace LiftFrom

def path (a : W.LiftFrom x f) : (W.fiberInclusion i).obj x ⟶ (W.fiberInclusion j).obj a.tgt :=
  totalHom a.step

@[ext]
structure Hom (a b : W.LiftFrom x f) where
  right : a.tgt ⟶ b.tgt
  face : a.path ≫ (W.fiberInclusion j).map right = b.path

instance : SmallCategory (W.LiftFrom x f) where
  Hom := Hom
  id _ := ⟨𝟙 _, by rw [CategoryTheory.Functor.map_id, comp_id]⟩
  comp u v := ⟨u.right ≫ v.right, by rw [map_comp, ← assoc, u.face, v.face]⟩
  id_comp _ := Hom.ext (id_comp _)
  comp_id _ := Hom.ext (comp_id _)
  assoc _ _ _ := Hom.ext (assoc ..)

variable (W x f) in
def toLiftCat : W.LiftFrom x f ⥤ LiftCat W.fst ((W.fiberInclusion i).obj x) f where
  obj a := LiftCat.mk a.path (.refl _)
  map a := LiftCat.homMk ((W.fiberInclusion j).map a.right) (.refl _) a.face
  map_id _ := LiftCat.hom_ext rfl
  map_comp a b := LiftCat.hom_ext ((W.fiberInclusion j).map_comp a.right b.right)

private lemma targets (y : W.Total) (u : (W.fiberInclusion i).obj x ⟶ y)
    (e : SameEdge (W.fst.map u) f) :
    ∃ a : W.LiftFrom x f, SameEdge a.path u := by
  obtain ⟨k, y⟩ := y
  obtain rfl : k = j := e.dst
  obtain ⟨s, rfl⟩ := exists_overHom u e.eq
  exact ⟨⟨⟨y⟩, s⟩, .refl _⟩

open LiftCat

instance : (toLiftCat W x f).IsEquivalence where
  faithful := ⟨fun e => Hom.ext ((W.fiberInclusion j).map_injective (congrArg leg e))⟩
  full := ⟨fun {a b} u => by
    obtain ⟨s, e⟩ := exists_overHom (leg u) (leg_edge u).eq
    change (W.fiberInclusion j).map (s : a.tgt ⟶ b.tgt) = _ at e
    exact ⟨⟨s, by rw [e]; exact LiftCat.w u⟩, LiftCat.hom_ext e⟩⟩
  essSurj := ⟨fun a =>
    let ⟨b, k⟩ := targets _ a.arrow a.edge
    ⟨b, ⟨eqToIso (LiftCat.obj_ext k)⟩⟩⟩

lemma comm {a b : W.LiftFrom x f} {v : a.tgt ⟶ b.tgt} :
    a.path ≫ (W.fiberInclusion j).map v = b.path ↔
    W.comp' a.step v (comp_id _) = b.step := by
  erw [← totalHom_comp a.step v (comp_id _)]
  exact arrow_inj

end LiftFrom

lemma totalHom_inj {x : W.Obj i} {y : W.Obj j} {a b : W.Hom f x y} :
    totalHom a = totalHom b ↔ a = b := arrow_inj

lemma asphericLifts :
    AsphericLifts W.fst ↔
    ∀ ⦃i j : J⦄ (x : W.SmallFiber i) (f : i ⟶ j), Aspheric (W.LiftFrom x f) :=
  ⟨fun h _ _ x f => (aspheric_iff_of_equivalence (LiftFrom.toLiftCat W x f).asEquivalence).mpr
      (h _ _),
    fun h y _ f =>
      (aspheric_iff_of_equivalence (LiftFrom.toLiftCat W ⟨y.val⟩ f).asEquivalence).mp (h _ _)⟩

structure ArrowLifts (W : Displayed.{0, 0, 0, 0} J) (f : i ⟶ j) where
  src : W.SmallFiber i
  liftFrom : W.LiftFrom src f

namespace ArrowLifts

@[ext]
structure Hom (a b : W.ArrowLifts f) where
  left : a.src ⟶ b.src
  right : a.liftFrom.tgt ⟶ b.liftFrom.tgt
  sq : a.liftFrom.path ≫ (W.fiberInclusion j).map right = (W.fiberInclusion i).map left ≫ b.liftFrom.path

instance : SmallCategory (W.ArrowLifts f) where
  Hom := Hom
  id _ := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp u v := ⟨u.left ≫ v.left, u.right ≫ v.right, by
    rw [map_comp, map_comp, ← assoc, u.sq, assoc, v.sq, assoc]⟩
  id_comp _ := Hom.ext (id_comp _) (id_comp _)
  comp_id _ := Hom.ext (comp_id _) (comp_id _)
  assoc _ _ _ := Hom.ext (assoc ..) (assoc ..)

lemma Hom.link {a b : W.ArrowLifts f} (u : a ⟶ b) :
    W.comp' a.liftFrom.step u.right (comp_id _) = W.comp' u.left b.liftFrom.step (id_comp _) := by
  refine totalHom_inj.mp ?_
  erw [totalHom_comp, totalHom_comp]
  exact u.sq

variable (W f)

def source : W.ArrowLifts f ⥤ W.SmallFiber i where
  obj := src
  map := fun u => u.left

def target : W.ArrowLifts f ⥤ W.SmallFiber j where
  obj := fun a => a.liftFrom.tgt
  map := fun u => u.right

def arrow : source W f ⋙ W.fiberInclusion i ⟶ target W f ⋙ W.fiberInclusion j where
  app := fun a => a.liftFrom.path
  naturality := fun _ _ u => u.sq.symm

/- The inclusion of the fiber has a right adjoint in the slice, by precomposition. -/

variable {W f}

abbrev Under (W : Displayed.{0, 0, 0, 0} J) (x : W.SmallFiber i) (f : i ⟶ j) :=
  StructuredArrow x (source W f)

def pre (a : Under W x f) : W.LiftFrom x f where
  tgt := a.right.liftFrom.tgt
  step := W.comp' a.hom a.right.liftFrom.step (id_comp _)

lemma pre_path (a : Under W x f) :
    (pre a).path = (W.fiberInclusion i).map a.hom ≫ a.right.liftFrom.path :=
  totalHom_comp ..

def precomp (W : Displayed.{0, 0, 0, 0} J) (x : W.SmallFiber i) (f : i ⟶ j) :
    Under W x f ⥤ W.LiftFrom x f where
  obj := pre
  map u := ⟨u.right.right, by
    rw [pre_path, pre_path, assoc, u.right.sq, ← assoc, ← map_comp]
    erw [StructuredArrow.w u]⟩

variable (W x f)

def inclus : W.LiftFrom x f ⥤ Under W x f where
  obj a := StructuredArrow.mk (Y := (⟨x, a⟩ : W.ArrowLifts f)) (𝟙 x)
  map u := StructuredArrow.homMk ⟨𝟙 _, u.right, u.face.trans (id_comp _).symm⟩ (id_comp _)
  map_id _ := rfl
  map_comp _ _ := StructuredArrow.hom_ext _ _ (Hom.ext (id_comp _).symm rfl)

def back : precomp W x f ⋙ inclus W x f ⟶ 𝟭 _ where
  app a := StructuredArrow.homMk
    ⟨a.hom, 𝟙 _, (comp_id _).trans (pre_path a)⟩ (id_comp _)
  naturality _ b u := StructuredArrow.hom_ext _ _
    (Hom.ext ((id_comp b.hom).trans (StructuredArrow.w u).symm)
      ((comp_id u.right.right).trans (id_comp _).symm))

lemma final (c : AsphericLifts W.fst) : HomotopyFinal (source W f) :=
  fun x => (asphericLifts.mp c x f).retract (precomp W x f) (inclus W x f) (.of_hom (back W x f))

end ArrowLifts
end Displayed

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory
open LaxMonoidal (ε)

universe v u t

namespace DiagramLifting
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type t} [Category.{0} D] [MonoidalCategory D] [SymmetricCategory D]
  {J : Type} [SmallCategory J] {s : MarkedSlots J}
  {F : D ⥤ C} [F.Braided] {A : MarkedDiagram s C}
  {x y z : J}
  {P : DiagramLifting F A}

abbrev Fiber (P : DiagramLifting F A) := P.displayed.SmallFiber

abbrev LiftFrom (P : DiagramLifting F A) {x y : J} (u : P.Fiber x) (f : x ⟶ y) :=
  P.displayed.LiftFrom u f

variable (P)

def fiberProjections (x : J) : P.Fiber x ⥤ (∀ i, P.LiftedSlot x i) where
  obj u := u.val
  map a i := ⟨⟨a.singletonMap i, a.singletonMap_comm i⟩, a.pointedMap.point_singletonMap a.preservesSupport i⟩
  map_id _ := funext fun i => LiftedPoint.ext (LiftedMap.id_singletonMap i)
  map_comp a b := funext fun i => LiftedPoint.ext (LiftedMap.comp_singletonMap a b i)

instance (x : J) : (P.fiberProjections x).IsEquivalence where
  faithful := ⟨fun e => LiftedMap.singletonMap_ext fun i => congrArg (fun f => (f i).indexMap.map) e⟩
  full := ⟨fun {u v} h => by
    obtain ⟨a, k⟩ := LiftedMap.of_singletonMap (u := u.val) (u' := v.val)
      (fun i => (h i).indexMap.map) (fun i => (h i).comm) (fun i => (h i).indexMap.comm)
    exact ⟨a, funext fun i => LiftedPoint.ext (k i)⟩⟩
  essSurj := ⟨fun u => ⟨⟨u⟩, ⟨Iso.refl _⟩⟩⟩

abbrev ComponentFactor (u : P.Fiber x) (f : x ⟶ y) (j : s.Cell y) :=
  Factorization (P.choices y j) (input A f j) (P.comparisonMap u.val (s.preimage f {j}))

lemma triangle {u : P.Fiber x} {f : x ⟶ y} {a b : P.LiftFrom u f} (v : a.tgt ⟶ b.tgt) :
    a.path ≫ (P.displayed.fiberInclusion y).map v = b.path ↔
    ∀ j, a.step.component j ≫ v.singletonMap j = b.step.component j := by
  rw [Displayed.LiftFrom.comm]
  refine ⟨fun e j => ?_, fun e => LiftedMap.component_ext fun j => ?_⟩
  · erw [← a.step.post_component v]
    exact congrArg (fun k => k.component j) e
  · exact (a.step.post_component v j).trans (e j)

def toComponents (u : P.Fiber x) (f : x ⟶ y) : P.LiftFrom u f ⥤ (∀ j, P.ComponentFactor u f j) where
  obj a j := ⟨(a.tgt.val j).index, a.step.component j, a.step.component_comm j⟩
  map v j :=
    ⟨⟨v.right.singletonMap j, v.right.singletonMap_comm j⟩, ((P.triangle _).mp v.face j)⟩
  map_id _ := funext fun j => Factorization.ext (LiftedMap.id_singletonMap j)
  map_comp v w := funext fun j => Factorization.ext (LiftedMap.comp_singletonMap v.right w.right j)

instance (u : P.Fiber x) (f : x ⟶ y) : (P.toComponents u f).Faithful :=
  ⟨fun e => Displayed.LiftFrom.Hom.ext (LiftedMap.singletonMap_ext fun i =>
    congrArg (fun g => (g i).indexMap.map) e)⟩

instance (u : P.Fiber x) (f : x ⟶ y) : (P.toComponents u f).Full :=
  ⟨fun {a b} h => by
    have r j : a.step.component j ≫ (h j).indexMap.map = b.step.component j := (h j).comm
    obtain ⟨v, k⟩ := LiftedMap.of_singletonMap (u := a.tgt.val) (u' := b.tgt.val)
      (fun j => (h j).indexMap.map)
      (fun j hj => by rw [← a.step.component_fillComm j hj, assoc, r, b.step.component_fillComm]) (fun j => (h j).indexMap.comm)
    exact ⟨⟨v, (P.triangle _).mpr fun j => by rw [k, r]⟩,
      funext fun j => Factorization.ext (k j)⟩⟩

variable {P} {u : P.Fiber x} {f : x ⟶ y} {j : s.Cell y}

def liftSlot (b : P.ComponentFactor u f j) : P.LiftedSlot y j where
  index := b.index
  point hj := (P.pointedDiagram u.val).markedPoint (s.preimage_marked f (Set.singleton_subset_iff.mpr hj)) ≫ b.lift
  comm hj := by
    have h := s.preimage_marked f (Set.singleton_subset_iff.mpr hj)
    rw [F.map_comp, ← assoc, ← P.comparisonMap_markedPoint, assoc, ← b.comm, ← assoc,
      (input_out A f j).fill_comm hj h]

private lemma factor_ext (b : P.ComponentFactor u f j) {m}
    (sq) (e : m = b.lift) :
    (⟨b.index,m,sq⟩ : P.ComponentFactor u f j) = b := by subst m; rfl

instance (P : DiagramLifting F A) (u : P.Fiber x) (f : x ⟶ y) :
    (P.toComponents u f).IsEquivalence where
  essSurj := ⟨fun b => by
    let v : P.Fiber y := ⟨fun j => liftSlot (b j)⟩
    obtain ⟨k, e⟩ := LiftedMap.of_component (u := u.val) (v := v.val) (f := f)
      (fun j => (b j).lift) (by intros; rfl) (fun j => (b j).comm)
    exact ⟨⟨v, k⟩, ⟨eqToIso (funext fun j => factor_ext (b j) _ (e j))⟩⟩⟩

end DiagramLifting

end

end OAI.CategoryTheory.DG

/-! ## `DiagramLifting` gluing tests -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Limits Functor Category

open Function (Bijective)
open SimplicialPostcomp

namespace Displayed
variable {J : Type} [SmallCategory J] (W : Displayed.{0, 0, 0, 0} J)
  {X : J ⥤ SmallSSet}

abbrev ConeOver (X : J ⥤ SmallSSet) :=
  DerivedHom ((const W.Total).obj (⊤_ SmallSSet)) (W.fst ⋙ X)

variable {W} {η : W.ConeOver X}

def coneOverAt (η : W.ConeOver X) (x) :
    DerivedHom ((const (W.SmallFiber x)).obj (⊤_ SmallSSet)) ((const _).obj (X.obj x)) :=
  res (W.toFiber x) (fiberAt W.fst η x)

open SimplicialHomotopy

def nerveMapOfCone (η : W.ConeOver X) (x) :
    DerivedHom (nerve (W.SmallFiber x)) (X.obj x) :=
  (isHocolim_nerve _).desc (coneOverAt η x)

lemma coneOver_nerveMapOfCone (η : W.ConeOver X) (x) :
    nerveCocone _ ≫ hoConst _ (nerveMapOfCone η x) = coneOverAt η x :=
  (isHocolim_nerve _).fac _

lemma nerveMapOfCone_iso (h : IsLan W.fst η) (c : AsphericLifts W.fst) (x) :
    IsIso (nerveMapOfCone η x) := by
  apply ((isHocolim_nerve _).post_iff _).mp
  erw [coneOver_nerveMapOfCone]
  exact (((HomotopyFinal.right_adjoint (W.toFiber x)).preservesHocolim _).cocone (h.fiber c x))

private def evalFiber (W : Displayed.{0, 0, 0, 0} J) (X : J ⥤ SmallSSet) (x) :
    W.fiberInclusion x ⋙ W.fst ⋙ X ⟶ (const _).obj (X.obj x) :=
  whiskerLeft (W.toFiber x) (fiberLeg W.fst x X)

private lemma coneOver_eq (η : W.ConeOver X) (x) :
    coneOverAt η x = res (W.fiberInclusion x) η ≫ ho (evalFiber W X x) := by
  unfold coneOverAt fiberAt
  erw [HoAction.comp, res_ho, ← res_comp]
  rfl

open ArrowLifts

private lemma coneOver_triangle (η : W.ConeOver X) {x y : J} (f : x ⟶ y) :
    res (source W f) (coneOverAt η x) ≫ hoConst _ (ho (X.map f)) =
      res (target W f) (coneOverAt η y) := by
  have h := res_natural (ArrowLifts.arrow W f) η
  erw [ho_id, id_comp] at h

  erw [coneOver_eq, coneOver_eq, HoAction.comp, HoAction.comp, res_ho, res_ho, hoConst_ho,
    ← res_comp, ← res_comp, ← h, assoc, assoc, ← ho_comp, ← ho_comp]
  congr 2
  apply NatTrans.ext
  funext s
  change X.map (𝟙 x) ≫ X.map f = X.map f ≫ X.map (𝟙 y)
  rw [X.map_id, X.map_id, id_comp, comp_id]

private lemma coneOverOn (η : W.ConeOver X) {x : J} {L : Type} [SmallCategory L]
    (p : L ⥤ W.SmallFiber x) :
    nerveCocone L ≫ hoConst L (ho (nerveMap p) ≫ nerveMapOfCone η x) = res p (coneOverAt η x) := by
  conv => rhs; rw [← coneOver_nerveMapOfCone]
  erw [HoAction.comp, HoAction.comp (res p), res_nerveCocone, res_hoConst]
  exact (Category.assoc ..).symm

lemma nerveMapOfCone_triangle (η : W.ConeOver X) {x y : J} (f : x ⟶ y) :
    ho (nerveMap (source W f)) ≫ nerveMapOfCone η x ≫ ho (X.map f) =
      ho (nerveMap (target W f)) ≫ nerveMapOfCone η y := by
  rw [← assoc]
  apply (isHocolim_nerve _).ext
  erw [HoAction.comp, ← assoc, coneOverOn, coneOverOn]
  exact coneOver_triangle η f

variable {x y : J} {Z : SmallSSet}

lemma nerveMapOfCone_move (η : W.ConeOver X) (f : x ⟶ y) (n : MapToNerve Z (W.ArrowLifts f)) :
    send (ho (X.map f)) (send (nerveMapOfCone η x) (move (source W f) n)) =
      send (nerveMapOfCone η y) (move (target W f) n) := by
  unfold move send
  rw [assoc, assoc, nerveMapOfCone_triangle, assoc]

lemma nerveMapOfCone_bij (h : IsLan W.fst η) (c : AsphericLifts W.fst) (x : J) (Z : SmallSSet) :
    Bijective (fun p : MapToNerve Z (W.SmallFiber x) => send (nerveMapOfCone η x) p) :=
  have := nerveMapOfCone_iso h c x
  bij _ Z

lemma exists_compatibleLifts (h : IsLan W.fst η) (c : AsphericLifts W.fst)
    (f : x ⟶ y) (p : MapToNerve Z (W.SmallFiber x)) (q : MapToNerve Z (W.SmallFiber y))
    (e : send (ho (X.map f)) (send (nerveMapOfCone η x) p) = send (nerveMapOfCone η y) q) :
    ∃ n : MapToNerve Z (W.ArrowLifts f), move (source W f) n = p ∧ move (target W f) n = q := by
  obtain ⟨n, rfl⟩ := (move_weakEq (ArrowLifts.final W f c).nerve_weakEq Z).2 p
  exact ⟨n, rfl, (nerveMapOfCone_bij h c _ _).1 ((nerveMapOfCone_move ..).symm.trans e)⟩

end Displayed

universe v u t
namespace DiagramLifting
open Displayed
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type t} [Category.{0} D] [MonoidalCategory D] [SymmetricCategory D]
  {J : Type} [SmallCategory J] {s : MarkedSlots J}
  {F : D ⥤ C} [F.Braided] {A : MarkedDiagram s C}
  {x y z : J}
variable (P : DiagramLifting F A)

lemma asphericLifts (k : ∀ ⦃x y : J⦄ (a : P.Fiber x) (f : x ⟶ y) (j : s.Cell y),
      Aspheric (P.ComponentFactor a f j)) :
    AsphericLifts P.projection :=
  (Displayed.asphericLifts (W := P.displayed)).mpr (fun _ _ a f =>
    (aspheric_iff_of_equivalence (P.toComponents a f).asEquivalence).mpr
      (aspheric_pi _ (k a f)))

lemma aspheric (x : J) (r : ∀ i, Aspheric (P.LiftedSlot x i)) : Aspheric (P.Fiber x) :=
  (aspheric_iff_of_equivalence (P.fiberProjections x).asEquivalence).mpr (aspheric_pi _ r)

lemma covers (c : AsphericLifts P.projection) (r : ∀ x i, Aspheric (P.LiftedSlot x i)) :
    AsphericCover P.projection :=
  ⟨c, fun x =>
    (aspheric_iff_of_equivalence (P.displayed.toFiber x).asEquivalence).mp
      (P.aspheric _ (r x))⟩

def observe (x : J) (i : s.Cell x) : P.Fiber x ⥤ P.LiftedSlot x i :=
  P.fiberProjections x ⋙ Pi.eval _ i

lemma bijective_projections (Z : SmallSSet) (x : J) :
    Bijective (fun p : MapToNerve Z (P.Fiber x) => fun i => move (P.observe x i) p) := by
  have h := (nerve_pi (P.LiftedSlot x) Z).comp (move_bij (P.fiberProjections x) Z)
  convert! h using 1
  funext p i
  exact move_comp ..

variable {X : J ⥤ SmallSSet} {P} {η : P.displayed.ConeOver X}

lemma terminal_we (h : IsLan P.projection η) (c : AsphericLifts P.projection)
    (r : ∀ i, Aspheric (P.LiftedSlot x i)) :
    WeakEq (terminal.from (X.obj x)) :=
  have := Displayed.nerveMapOfCone_iso (W := P.displayed) h c x
  (terminalUpToHomotopy_iff _).mp <| ((terminalUpToHomotopy_iff _).mpr (P.aspheric _ r)).iso (nerveMapOfCone η x)

open Displayed.ArrowLifts

variable (P) in
/-- The lift graph goes along an equivalence on marked factors. -/
def SlotTransport (f : x ⟶ y) (i : s.Cell x) (j : s.Cell y) : Prop :=
  ∃ e : P.LiftedSlot y j ⥤ P.LiftedSlot x i, e.IsEquivalence ∧
    Nonempty (source P.displayed f ⋙ P.observe x i ⟶ target P.displayed f ⋙ P.observe y j ⋙ e)

variable (h : IsLan P.projection η) (c : AsphericLifts P.projection) {Z : SmallSSet}

def unpack (h : IsLan P.projection η) (c : AsphericLifts P.projection) {x : J} :
    DerivedHom Z (X.obj x) ≃ MapToNerve Z (P.Fiber x) :=
  (Equiv.ofBijective _ (Displayed.nerveMapOfCone_bij (W := P.displayed) h c x Z)).symm

lemma unpack_send (r : DerivedHom Z (X.obj x)) :
    send (nerveMapOfCone η x) (unpack h c r) = r :=
  (Equiv.ofBijective _ (Displayed.nerveMapOfCone_bij (W := P.displayed) h c x Z)).apply_symm_apply _

def slotClass (h : IsLan P.projection η) (c : AsphericLifts P.projection)
    (p : DerivedHom Z (X.obj x)) (i : s.mark x) :=
  move (P.observe x i) (unpack h c p)

private lemma parts {I : Type} {B : I → Type*} {M : Set I}
    (t : ∀ i, i ∉ M → ∃! _ : B i, True) :
    Bijective (fun f : ∀ i, B i => fun i : M => f i) := by
  classical
  refine ⟨fun _ _ e => funext fun i => ?_, fun g => ?_⟩
  · by_cases h : i ∈ M
    · exact congrFun e ⟨i, h⟩
    exact (t _ h).unique trivial trivial
  · exact ⟨fun i => if h : i ∈ M then g ⟨i, h⟩ else (t _ h).choose,
      funext fun i => dite_eq_left i.property⟩

lemma bijective_slotClass (r : ∀ i, i ∉ s.mark x → Aspheric (P.LiftedSlot x i)) :
    Bijective (fun p : DerivedHom Z (X.obj x) => slotClass h c p) :=
  ((parts (M := s.mark x) (fun i w => unique_mapToNerve (r i w) Z)).comp
      (P.bijective_projections Z x)).comp
    (unpack h c).bijective

lemma slotTransport {f : x ⟶ y} {i : s.mark x} {j : s.mark y}
    (e : P.SlotTransport f i j) :
    ∃ w : MapToNerve Z (P.LiftedSlot y j) → MapToNerve Z (P.LiftedSlot x i), Bijective w ∧
      ∀ p : DerivedHom Z (X.obj x), w (slotClass h c (send (ho (X.map f)) p) j) =
        slotClass h c p i := by
  obtain ⟨k, _, ⟨v⟩⟩ := e
  refine ⟨move k, move_bij k Z, fun p => ?_⟩
  obtain ⟨n, a, b⟩ := Displayed.exists_compatibleLifts (W := P.displayed) h c f (unpack h c p)
    (unpack h c (send (ho (X.map f)) p)) (by rw [unpack_send, unpack_send])
  unfold slotClass
  rw [← a, ← b, ← move_comp, ← move_comp,
      ← move_comp]
  exact (move_hom v n).symm

variable {I : Type} {y : I → J}

include h c in
lemma product_we
    (r : ∀ x i, i ∉ s.mark x → Aspheric (P.LiftedSlot x i))
    [Finite I] (f : ∀ k, x ⟶ y k)
    (e : (Σ k, s.mark (y k)) ≃ s.mark x)
    (swing : ∀ k (j : s.mark (y k)), P.SlotTransport (f k) (e ⟨k, j⟩) j) :
    WeakEq (Pi.lift (fun k => X.map (f k))) := by
  apply weakEq_pi
  intro Z
  choose w bw m using fun k j => slotTransport h c (Z := Z) (swing k j)
  constructor
  · intro p q a
    apply (bijective_slotClass h c (r x)).1
    funext i
    obtain ⟨⟨k, j⟩, rfl⟩ := e.surjective i
    have h' := congrFun a k
    dsimp only at h' ⊢
    rw [← m, ← m k j q, h']
  · intro u
    let g : ∀ i : s.mark x, MapToNerve Z (P.LiftedSlot x i) :=
      Equiv.piCongrLeft (fun i : s.mark x => MapToNerve Z (P.LiftedSlot x i)) e (fun p => w p.1 p.2 (slotClass h c (u p.1) p.2))
    obtain ⟨p, hp⟩ := (bijective_slotClass h c (r x)).2 g
    refine ⟨p, funext fun k => (bijective_slotClass h c (r _)).1 ?_⟩
    funext j
    apply (bw k j).1
    dsimp only at hp
    erw [m, hp]
    simp [g]

end DiagramLifting

end

end OAI.CategoryTheory.DG

/-! Reading unary components, including along a lift graph. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory
open LaxMonoidal (ε)

universe v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type t} [Category.{0} D] [MonoidalCategory D] [SymmetricCategory D]

namespace PointedMap

variable {I J : Type} {α : Set I} {β : Set J} {i : I} {j : J}
  {a a' : PointedDiagram α C} {b b' : PointedDiagram β C}

def UnaryComponent (f : PointedMap a b) (i j) (d : a.factor i ⟶ b.factor j) : Prop :=
  f.IsComponent j {i} ((a.singletonIso i).hom ≫ d)

def unaryComponent (f : PointedMap a b) (e : (f.op j).support = {i}) : a.factor i ⟶ b.factor j :=
  (a.singletonIso i).inv ≫ (f.op j).atSupport e

lemma unaryComponent_spec (f : PointedMap a b) (e : (f.op j).support = {i}) :
    f.UnaryComponent i j (f.unaryComponent e) := by
  unfold UnaryComponent unaryComponent
  rw [Iso.hom_inv_id_assoc]
  exact SupportedMap.at_atSupport ..

variable {f : PointedMap a b} {d d' : a.factor i ⟶ b.factor j}

lemma UnaryComponent.eq (h : f.UnaryComponent i j d) (k : f.UnaryComponent i j d') : d = d' :=
  (cancel_epi (a.singletonIso i).hom).mp (SupportedMap.At.eq h k)

lemma UnaryComponent.post (h : f.UnaryComponent i j d) (k : PointedMap b b')
    (s : k.PreservesSupport) :
    (f.comp k).UnaryComponent i j (d ≫ k.singletonMap s j) := by
  unfold UnaryComponent; rw [← Category.assoc]; exact IsComponent.post h k s

lemma UnaryComponent.pre (h : f.UnaryComponent i j d) (k : PointedMap a' a)
    (s : k.PreservesSupport) :
    (k.comp f).UnaryComponent i j (k.singletonMap s i ≫ d) := by
  unfold UnaryComponent; rw [← Category.assoc, k.singletonIso_singletonMap, Category.assoc]
  exact IsComponent.pre h k _

lemma markedPoint_singletonIso (a : PointedDiagram α C) (hi : i ∈ α) :
    a.markedPoint (Set.singleton_subset_iff.mpr hi) ≫ (a.singletonIso i).hom =
    a.point i hi :=
  let h : a.var i = ⟨_, _⟩ := rfl
  SupportedMap.ofPoint_injective a.subsetDiagram ((a.markedPoint_sub _ h).symm.trans
      (a.fillMarked_var i hi))

lemma UnaryComponent.point (h : f.UnaryComponent i j d) (hi : i ∈ α) (hj : j ∈ β) :
    a.point i hi ≫ d = b.point j hj := by
  rw [← markedPoint_singletonIso, Category.assoc]; exact IsComponent.fill_comm h hj _

lemma UnaryComponent.mapAlong {a : PointedDiagram α D} {b : PointedDiagram β D} {f : PointedMap a b}
    {d : a.factor i ⟶ b.factor j} (h : f.UnaryComponent i j d) (F : D ⥤ C) [F.Braided] :
    (f.mapAlong F).UnaryComponent i j (F.map d) := by
  have t := IsComponent.mapAlong h F
  rw [F.map_comp] at t; exact t

end PointedMap

namespace DiagramLifting

variable {J : Type} [SmallCategory J] {s : MarkedSlots J}
  {F : D ⥤ C} [F.Braided] {A : MarkedDiagram s C}
  {x y : J} {f : x ⟶ y} {i : s.Cell x} {j : s.Cell y}
  {P : DiagramLifting F A} {u : P.LiftFamily x} {v : P.LiftFamily y}
  {d : (A.pointedDiagram x).factor i ⟶ (A.pointedDiagram y).factor j}
  (h : (A.map f).UnaryComponent i j d)

include h

private lemma singleton_support (a : P.LiftedMap f u v) : (a.pointedMap.op j).support = {i} :=
  (a.over {j}).trans ((A.over _ _).symm.trans (SupportedMap.At.support (q := (A.map f).op j) h))

def LiftedMap.trace (a : P.LiftedMap f u v) : P.value u i ⟶ P.value v j :=
  a.pointedMap.unaryComponent (singleton_support h a)

lemma LiftedMap.unaryComponent_spec (a : P.LiftedMap f u v) :
    a.pointedMap.UnaryComponent i j (a.trace h) :=
  a.pointedMap.unaryComponent_spec _

lemma LiftedMap.trace_compare (a : P.LiftedMap f u v) :
    d ≫ P.compareSlot v j = P.compareSlot u i ≫ F.map (a.trace h) := by
  rw [← P.singletonMap, ← P.singletonMap]
  apply (h.post _ (P.preservesSupport v)).eq
  rw [a.comm]
  exact ((a.unaryComponent_spec h).mapAlong F).pre _ (P.preservesSupport u)

lemma LiftedMap.trace_point (a : P.LiftedMap f u v) (hi : i ∈ s.mark x) (hj : j ∈ s.mark y) :
    (u i).point hi ≫ a.trace h = (v j).point hj :=
  (a.unaryComponent_spec h).point hi hj

lemma trace_natural {a b : P.displayed.ArrowLifts f} (m : a ⟶ b) :
    a.liftFrom.step.trace h ≫ m.right.singletonMap j =
      m.left.singletonMap i ≫ b.liftFrom.step.trace h := by
  have e :
      a.liftFrom.step.pointedMap.comp m.right.pointedMap =
        m.left.pointedMap.comp b.liftFrom.step.pointedMap :=
    congrArg (fun k => k.pointedMap) m.link
  apply ((a.liftFrom.step.unaryComponent_spec h).post _ m.right.preservesSupport).eq
  rw [e]
  exact (b.liftFrom.step.unaryComponent_spec h).pre _ m.left.preservesSupport

end DiagramLifting

end

end OAI.CategoryTheory.DG
