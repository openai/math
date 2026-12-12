import OAI.CategoryTheory.BigradedDG.Morita.GradedRestriction
import OAI.CategoryTheory.Graded.RootEigenspaces
import OAI.Geometry.ExoticSphere.SlotActions.GeometricActions

/-!
Graded restriction carries balanced slot actions to the split system.
-/

namespace OAI

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open OAI.Geometry.ExoticSphere.Decomposition OAI.Geometry.ExoticSphere.Charge.Collar
  OAI.Geometry.ExoticSphere.Incidence OAI.Geometry.Manifold.TorusGluing
open OAI.CategoryTheory.Graded.ScalarExtension

set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.toQuasiFunctor Morita.IndexedCategory.identity

namespace CategoryTheory.BigradedDG.Morita.BundledCategory

variable (S : BundledCategory) {I : Type} (u : I → S)

abbrev gradedRestriction : GradedCategory where
  Obj := I
  h x y := S.cohomology (u x) (u y)
  homogeneousPart x y := S.gradedHomCategory.homogeneousPart (u x) (u y)
  span p := S.gradedHomCategory.span p
  mul := S.gradedHomCategory.mul
  one x := S.one (u x)
  assoc := S.gradedHomCategory.assoc
  one_mul := S.gradedHomCategory.one_mul
  mul_one := S.gradedHomCategory.mul_one
  one_mem x := S.gradedHomCategory.one_mem (u x)
  mul_mem := S.gradedHomCategory.mul_mem

abbrev gradedRestrictionIn : (S.gradedRestriction u).GradedFunctor S.gradedHomCategory where
  obj := u
  h := .id
  grade g := g
  iden _ := rfl
  comp _ _ := rfl

lemma gradedRestriction_retractOfShifts {x : I} {Q : I → Degree → Prop}
    (h : S.RetractOfShifts (u x) (fun z d => ∃ y, Q y d ∧ z = u y)) :
    (S.gradedRestriction u).GeneratedBy x Q :=
  GradedCategory.GeneratedBy.pull (S.gradedRestrictionIn u)
    (fun _ _ _ a g => ⟨a, g, rfl⟩) (fun _ _ e => e) h

lemma gradedRestriction_one {x y : I} {d} (h : S.RetractOfCopies (u x) (u y) d) :
    (S.gradedRestriction u).GeneratedByOne x y d := by
  apply S.gradedRestriction_retractOfShifts
  exact h.use ⟨y, ⟨rfl, rfl⟩, rfl⟩

lemma gradedRestriction_mutuallyGenerate {x y : I} {d} (h : S.MutuallyGenerate (u x) (u y) d) :
    (S.gradedRestriction u).EquivalentShift x y d :=
  ⟨S.gradedRestriction_one u h.1, S.gradedRestriction_one u h.2⟩

def gradedRestrictionIso {x y : I} (p : S.Iso (u x) (u y)) : (S.gradedRestriction u).Iso x y :=
  ⟨p.val, p.inv, p.degree, p.inv_degree, p.inverse_laws.2, p.inverse_laws.1⟩

def gradedRestrictionView (x : I) :
    DegreeZeroEnd S.underlying (u x) →ₐ[ℂ] (S.gradedRestriction u).EndZero x where
  toFun a := GradedCategory.EndZero.mk a.cls a.gr
  map_zero' := GradedCategory.EndZero.ext rfl
  map_one' := GradedCategory.EndZero.ext rfl
  map_add' _ _ := GradedCategory.EndZero.ext rfl
  map_mul' _ _ := GradedCategory.EndZero.ext rfl
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact GradedCategory.EndZero.ext rfl

def gradedRestrictionLeadingHom : S.Center →ₐ[ℂ] (S.gradedRestriction u).Center :=
  GradedCategory.Center.lift (fun x => (S.gradedRestrictionView u x).comp (Center.proj S (u x)))
    (fun z {_ _} a => z.nat a)

lemma gradedRestriction_edge {x y z : I}
    (h : S.FormsTriangle (u x) (u y) (u z)) :
    (S.gradedRestriction u).ExactTriangle x y z ∧ (S.gradedRestriction u).ExactTriangle y z x := by
  obtain ⟨f, g, i, t⟩ := formsTriangle_iff.mp h
  exact ⟨⟨f, g, i, t.gr₁,
    fun w _ _ ga e => (t.post (u w)).fg.graded_zero ga e,
    fun w _ _ ga e => (t.pre (u w)).fg.graded_zero ga e⟩,
    ⟨g, i, f, t.gr₂,
    fun w _ _ ga e => (t.post (u w)).gh.graded_zero ga e,
    fun w _ _ ga e => (t.pre (u w)).hf.graded_zero ga e⟩⟩

end CategoryTheory.BigradedDG.Morita.BundledCategory

namespace Geometry.ExoticSphere.SlotActions.SlotSystem
variable (p : SlotSystem)

def Balanced (x) := ∀ a, p.gradedTensor.BalancedAt a x

lemma balanced_vac : p.Balanced p.slotUnit := p.gradedTensor.unit_balancedAt

lemma balanced_of_generates {x P} (h : p.slots.RetractOfShifts x P)
    (f : ∀ y d, P y d → p.Balanced y) :
    p.Balanced x := by
  intro a
  apply Morita.DegreeZeroEnd.unique
  change (p.gradedTensor.leftActionOfUnitEnd a).cls x = (p.gradedTensor.rightActionOfUnitEnd a).cls
    x
  apply h.detects_out
  intro y d b m _
  rw [(p.gradedTensor.leftActionOfUnitEnd a).nat, (p.gradedTensor.rightActionOfUnitEnd a).nat,
      (f y d m a).cls]

lemma balanced_via {x y} (h : p.slots.DiagonalRetract x y) (f : p.Balanced y) : p.Balanced x :=
  p.balanced_of_generates h.retractOfShifts (by rintro _ _ ⟨rfl, _⟩; exact f)

lemma balanced_one {x y d} (h : p.slots.RetractOfCopies x y d) (f : p.Balanced y) : p.Balanced x :=
  p.balanced_of_generates h.retractOfShifts (by rintro _ _ ⟨rfl, _⟩; exact f)

abbrev balancedSlots := p.slots.gradedRestriction (Subtype.val (p := p.Balanced))

def balancedUnit : p.balancedSlots := (⟨p.slotUnit, p.balanced_vac⟩ : {x // p.Balanced x})

def balancedTensor : p.balancedSlots.BilinearFunctor p.balancedSlots p.balancedSlots where
  obj x y := (⟨p.tensor.obj₂ x.val y.val,
    fun a => (x.property a).tensor (y.property a)⟩ : {x // p.Balanced x})
  h {x x' y y'} := Morita.crossProduct.compr₂
    ((p.tensor.mapCohomology (x := (x.val, y.val)) (y := (x'.val, y'.val))).toLinearMap)
  iden x y := p.tensor.mapCohomology₂_one x.val y.val
  comp a b c d g := (p.tensor.mapCohomology₂_mul a b c d g).symm
  grade ga gb := p.tensor.mapCohomology.map_degree (Morita.Homogeneous.crossProduct ga gb)

def balancedAction {i} (j : IncidentSlots i) :
    (p.vertices i).gradedHomCategory.BilinearFunctor p.balancedSlots
      (p.vertices i).gradedHomCategory where
  obj x y := (p.leg j).obj₂ x y.val
  h {x x' y y'} := Morita.crossProduct.compr₂
    (((p.leg j).mapCohomology (x := (x, y.val)) (y := (x', y'.val))).toLinearMap)
  iden x y := (p.leg j).mapCohomology₂_one x y.val
  comp a b c d g := ((p.leg j).mapCohomology₂_mul a b c d g).symm
  grade ga gb := (p.leg j).mapCohomology.map_degree (Morita.Homogeneous.crossProduct ga gb)

def balancedTurn (l : TorusMatrix) : p.balancedSlots.GradedFunctor p.balancedSlots where
  obj x := (⟨(p.turn l).obj x.val, p.turn_balancedAt_all l x.property⟩ : {x // p.Balanced x})
  h {x y} := ((p.turn l).mapCohomology (x := x.val) (y := y.val)).toLinearMap
  iden x := (p.turn l).h_one x.val
  comp a b := (p.turn l).h_mul a b
  grade g := (p.turn l).mapCohomology.map_degree g

def balancedTensor_unitR : GradedCategory.IsoToId (p.balancedTensor.left p.balancedUnit) where
  app x := p.slots.gradedRestrictionIso _ (p.unitR.app x.val)
  square a := by
    have g := p.unitR.naturality a
    rw [QuasiFunctor.left_h, identity_h] at g
    exact g

def balancedTensor_unitL : GradedCategory.IsoToId (p.balancedTensor.right p.balancedUnit) where
  app x := p.slots.gradedRestrictionIso _ (p.unitL.app x.val)
  square a := by
    have g := p.unitL.naturality a
    rw [QuasiFunctor.right_h, identity_h] at g
    exact g

def balancedAction_unit {i} (j : IncidentSlots i) :
    GradedCategory.IsoToId ((p.balancedAction j).left p.balancedUnit) where
  app x := (p.vertices i).gradedRestrictionIso id ((p.legUnit j).app x)
  square a := by
    have g := (p.legUnit j).naturality a
    rw [QuasiFunctor.left_h, identity_h] at g
    exact g

def balancedTensor_assoc : GradedCategory.Associator p.balancedTensor p.balancedTensor where
  app x y z := p.slots.gradedRestrictionIso _ (p.assoc.app x.val y.val z.val)
  square a b c := p.assoc.naturality a b c

def balancedAction_assoc {i} (j : IncidentSlots i) :
    GradedCategory.Associator (p.balancedAction j) p.balancedTensor where
  app x y z := (p.vertices i).gradedRestrictionIso id ((p.legAssoc j).app x y.val z.val)
  square a b c := (p.legAssoc j).naturality a b c

def balancedAction_cross {i} {j k : IncidentSlots i} (n : j ≠ k) :
    GradedCategory.Interchange (p.balancedAction j) (p.balancedAction k) where
  app x y z := (p.vertices i).gradedRestrictionIso id ((p.cross j k n).app x y.val z.val)
  square a b c g := (p.cross j k n).naturality a b c (.inl g)

def balancedTurn_stack {l : TorusMatrix} (d : l.det = 1) :
    GradedCategory.CommutesLeft (p.balancedTurn l) p.balancedTensor where
  app x y := p.slots.gradedRestrictionIso _ ((p.pos l d).app x.val y.val)
  square a b := (p.pos l d).naturality a b

def face : p.slots.Center →ₐ[ℂ] p.balancedSlots.Center := p.slots.gradedRestrictionLeadingHom _

def side (i) : (p.vertices i).Center →ₐ[ℂ] (p.vertices i).gradedHomCategory.Center :=
  (p.vertices i).gradedRestrictionLeadingHom id

def faceScalarAction : p.gradedTensor.UnitEnd →ₐ[ℂ] p.balancedSlots.Center :=
  p.face.comp p.gradedTensor.rightActionOfUnitEnd

def sideScalarAction {i} (j : IncidentSlots i) :
    p.gradedTensor.UnitEnd →ₐ[ℂ] (p.vertices i).gradedHomCategory.Center :=
  (p.side i).comp (p.action j).centralAction

lemma balancedTensorL (a) :
    p.balancedTensor.SendsL (p.faceScalarAction a) (p.faceScalarAction a) := by
  intro y
  apply GradedCategory.GradedFunctor.Sends.of_cls
  intro x
  have e :=
    congrArg Morita.DegreeZeroEnd.cls (p.gradedTensor.left_rightActionOfUnitEnd x.val
        (y.property a))
  change (p.tensor.left y.val).mapCohomology _ = _ at e
  rw [QuasiFunctor.left_h] at e
  exact e

lemma balancedTensorR (a) :
    p.balancedTensor.SendsR (p.faceScalarAction a) (p.faceScalarAction a) := by
  intro x
  apply GradedCategory.GradedFunctor.Sends.of_cls
  intro y
  have e :=
    congrArg Morita.DegreeZeroEnd.cls (p.gradedTensor.right_rightActionOfUnitEnd a x.val y.val)
  change (p.tensor.right x.val).mapCohomology _ = _ at e
  rw [QuasiFunctor.right_h] at e
  exact e

lemma balancedActionL {i} (j k : IncidentSlots i) (a) :
    (p.balancedAction j).SendsL (p.sideScalarAction k a) (p.sideScalarAction k a) := by
  intro y
  apply GradedCategory.GradedFunctor.Sends.of_cls
  intro x
  have g : ((p.leg j).left y.val).mapEnd x (((p.action k).centralAction a).at x) =
      ((p.action k).centralAction a).at ((p.leg j).obj₂ x y.val) := by
    by_cases n : k = j
    · subst k
      exact (p.action j).left_centralAction x (y.property a)
    · exact (p.cross k j n).centralAction a x y.val
  have e := congrArg Morita.DegreeZeroEnd.cls g
  change ((p.leg j).left y.val).mapCohomology _ = _ at e
  rw [QuasiFunctor.left_h] at e
  exact e

lemma balancedActionR {i} (j : IncidentSlots i) (a) :
    (p.balancedAction j).SendsR (p.faceScalarAction a) (p.sideScalarAction j a) := by
  intro x
  apply GradedCategory.GradedFunctor.Sends.of_cls
  intro y
  have e := congrArg Morita.DegreeZeroEnd.cls ((p.action j).right_centralAction a x y.val)
  change ((p.leg j).right x).mapCohomology _ = _ at e
  rw [QuasiFunctor.right_h] at e
  exact e

lemma balancedTurn_scalarAction (l) (a) :
    (p.balancedTurn l).Sends (p.faceScalarAction a) (p.faceScalarAction (p.turnUnitEnd l a)) := by
  apply GradedCategory.GradedFunctor.Sends.of_cls
  intro x
  rcases Skein.TorusSlopes.det_or l with d|d
  · exact congrArg Morita.DegreeZeroEnd.cls ((p.pos l d).rightActionOfUnitEnd
        (p.turnUnitEnd_match l a) x.val)
  · exact congrArg Morita.DegreeZeroEnd.cls (((p.neg l d).rightActionOfUnitEnd
          (p.turnUnitEnd_match l a) x.val).trans
      (((p.balancedTurn l).obj x).property _))

def discriminant : p.gradedTensor.UnitEnd := p.t * (p.t - 4)

lemma turn_discriminant (l) : p.turnUnitEnd l p.discriminant = p.discriminant := by
  rw [discriminant, map_mul, map_sub, p.turnUnitEnd_t, map_ofNat]

def slotDiscriminant : p.balancedSlots.CentralFamily Unit :=
  ⟨fun _ => p.faceScalarAction p.discriminant⟩

def vertexDiscriminants (i) : (p.vertices i).gradedHomCategory.CentralFamily (IncidentSlots i) :=
  ⟨fun j => p.sideScalarAction j p.discriminant⟩

lemma fold_focus :
    GradedCategory.PreservesBoth p.slotDiscriminant p.slotDiscriminant p.slotDiscriminant id id
      p.balancedTensor :=
  ⟨fun y _ => p.balancedTensorL _ y, fun x _ => p.balancedTensorR _ x⟩

lemma actAtPort_focus {i} (j : IncidentSlots i) :
    GradedCategory.PreservesBoth (p.vertexDiscriminants i) p.slotDiscriminant
      (p.vertexDiscriminants i) id (fun _ => j) (p.balancedAction j) :=
  ⟨fun y k => p.balancedActionL j k _ y, fun x _ => p.balancedActionR j _ x⟩

lemma balancedTurn_preservesCharacter (l) :
    GradedCategory.PreservesFamily p.slotDiscriminant p.slotDiscriminant id (p.balancedTurn l) := by
  intro _
  have g := p.balancedTurn_scalarAction l p.discriminant
  rw [p.turn_discriminant] at g
  exact g

abbrev splitSlots := p.slotDiscriminant.splitExtension

abbrev splitVertex (i) := (p.vertexDiscriminants i).splitExtension

abbrev raiseSlot := p.slotDiscriminant.baseChange

abbrev raiseVertex (i) := (p.vertexDiscriminants i).baseChange

abbrev splitSlotsVac : p.splitSlots := p.raiseSlot.obj p.balancedUnit

abbrev splitVertexVac (i) : p.splitVertex i := (p.raiseVertex i).obj (p.vertexVacuum i)

attribute [local irreducible] GradedCategory.CentralFamily.rootExtension GradedCategory.Karoubi
  GradedCategory.CentralFamily.baseChange
  GradedCategory.PreservesBoth.extendFunctor GradedCategory.PreservesFamily.extendFunctor

def splitTensor : p.splitSlots.BilinearFunctor p.splitSlots p.splitSlots := p.fold_focus.extendFunctor

def actAtPort {i} (j : IncidentSlots i) :
    (p.splitVertex i).BilinearFunctor p.splitSlots (p.splitVertex i) :=
  (p.actAtPort_focus j).extendFunctor

def changeBasis (l : TorusMatrix) : p.splitSlots.GradedFunctor p.splitSlots :=
  (p.balancedTurn_preservesCharacter l).extendFunctor

lemma tensor_enter (x y) :
    p.splitTensor.obj (p.raiseSlot.obj x) (p.raiseSlot.obj y) =
      p.raiseSlot.obj (p.balancedTensor.obj x y) :=
  p.fold_focus.baseChange x y

lemma actAtPort_enter {i} (j : IncidentSlots i) (x y) :
    (p.actAtPort j).obj ((p.raiseVertex i).obj x) (p.raiseSlot.obj y) =
      (p.raiseVertex i).obj ((p.leg j).obj₂ x y.val) :=
  (p.actAtPort_focus j).baseChange x y

lemma changeBasis_enter (l x) :
    (p.changeBasis l).obj (p.raiseSlot.obj x) = p.raiseSlot.obj ((p.balancedTurn l).obj x) :=
  (p.balancedTurn_preservesCharacter l).baseChange x

def tensor_unitR : GradedCategory.IsoToId (p.splitTensor.left p.splitSlotsVac) := by
  unfold SlotSystem.splitTensor splitSlotsVac raiseSlot
  exact GradedCategory.IsoToId.extendFunctorL (m := p.balancedTensor)
    (y := p.balancedUnit) p.balancedTensor_unitR p.fold_focus

def tensor_unitL : GradedCategory.IsoToId (p.splitTensor.right p.splitSlotsVac) := by
  unfold SlotSystem.splitTensor splitSlotsVac raiseSlot
  exact GradedCategory.IsoToId.extendFunctorR (m := p.balancedTensor)
    (x := p.balancedUnit) p.balancedTensor_unitL p.fold_focus

def tensor_assoc : GradedCategory.Associator p.splitTensor p.splitTensor :=
  p.balancedTensor_assoc.extendFunctor p.fold_focus p.fold_focus

def actAtPort_unit {i} (j : IncidentSlots i) :
    GradedCategory.IsoToId ((p.actAtPort j).left p.splitSlotsVac) :=
  (p.balancedAction_unit j).extendFunctorL (p.actAtPort_focus j)

def actAtPort_assoc {i} (j : IncidentSlots i) :
    GradedCategory.Associator (p.actAtPort j) p.splitTensor :=
  (p.balancedAction_assoc j).extendFunctor (p.actAtPort_focus j) p.fold_focus

def actAtPort_cross {i} {j k : IncidentSlots i} (n : j ≠ k) :
    GradedCategory.Interchange (p.actAtPort j) (p.actAtPort k) :=
  (p.balancedAction_cross n).extendFunctor (p.actAtPort_focus j) (p.actAtPort_focus k)

def changeBasis_tensor {l : TorusMatrix} (d : l.det = 1) :
    GradedCategory.CommutesLeft (p.changeBasis l) p.splitTensor :=
  (p.balancedTurn_stack d).extendFunctor (p.balancedTurn_preservesCharacter l) p.fold_focus

def splitSlotsCenterMap : p.slots.Center →ₐ[ℂ] p.splitSlots.Center :=
  p.slotDiscriminant.extendKaroubiCenter.comp p.face

def splitVertexCenterMap (i) : (p.vertices i).Center →ₐ[ℂ] (p.splitVertex i).Center :=
  (p.vertexDiscriminants i).extendKaroubiCenter.comp (p.side i)

def splitSlotsScalarAction : p.gradedTensor.UnitEnd →ₐ[ℂ] p.splitSlots.Center :=
  p.splitSlotsCenterMap.comp p.gradedTensor.rightActionOfUnitEnd

def splitVertexScalarAction {i} (j : IncidentSlots i) :
    p.gradedTensor.UnitEnd →ₐ[ℂ] (p.splitVertex i).Center :=
  (p.splitVertexCenterMap i).comp (p.action j).centralAction

lemma raiseSlot_sends_center (z) : p.raiseSlot.Sends (p.face z) (p.splitSlotsCenterMap z) :=
  p.slotDiscriminant.sends _

lemma raiseVertex_sends_center (i z) : (p.raiseVertex i).Sends (p.side i z) (p.splitVertexCenterMap i z) :=
  (p.vertexDiscriminants i).sends _

lemma tensor_scalarActionL (a) :
    p.splitTensor.SendsL (p.splitSlotsScalarAction a) (p.splitSlotsScalarAction a) :=
  p.fold_focus.extendKaroubiCenterL (p.balancedTensorL a)

lemma tensor_scalarActionR (a) :
    p.splitTensor.SendsR (p.splitSlotsScalarAction a) (p.splitSlotsScalarAction a) :=
  p.fold_focus.extendKaroubiCenterR (p.balancedTensorR a)

lemma tensor_shardL :
    p.splitTensor.SendsL (p.slotDiscriminant.karoubiRoot ()) (p.slotDiscriminant.karoubiRoot ()) :=
  p.fold_focus.karoubiRootL ()

lemma tensor_shardR :
    p.splitTensor.SendsR (p.slotDiscriminant.karoubiRoot ()) (p.slotDiscriminant.karoubiRoot ()) :=
  p.fold_focus.karoubiRootR ()

lemma actAtPort_scalarActionL {i} (j k : IncidentSlots i) (a) :
    (p.actAtPort j).SendsL (p.splitVertexScalarAction k a) (p.splitVertexScalarAction k a) :=
  (p.actAtPort_focus j).extendKaroubiCenterL (p.balancedActionL j k a)

lemma actAtPort_scalarActionR {i} (j : IncidentSlots i) (a) :
    (p.actAtPort j).SendsR (p.splitSlotsScalarAction a) (p.splitVertexScalarAction j a) :=
  (p.actAtPort_focus j).extendKaroubiCenterR (p.balancedActionR j a)

lemma actAtPort_shardL {i} (j k : IncidentSlots i) :
    (p.actAtPort j).SendsL ((p.vertexDiscriminants i).karoubiRoot k)
      ((p.vertexDiscriminants i).karoubiRoot k) :=
  (p.actAtPort_focus j).karoubiRootL k

lemma actAtPort_shardR {i} (j : IncidentSlots i) :
    (p.actAtPort j).SendsR (p.slotDiscriminant.karoubiRoot ())
      ((p.vertexDiscriminants i).karoubiRoot j) :=
  (p.actAtPort_focus j).karoubiRootR ()

lemma changeBasis_scalarAction (l a) :
    (p.changeBasis l).Sends (p.splitSlotsScalarAction a) (p.splitSlotsScalarAction
        (p.turnUnitEnd l a)) :=
  (p.balancedTurn_preservesCharacter l).extendKaroubiCenter (p.balancedTurn_scalarAction l a)

lemma changeBasis_shard (l) :
    (p.changeBasis l).Sends (p.slotDiscriminant.karoubiRoot ()) (p.slotDiscriminant.karoubiRoot
        ()) :=
  (p.balancedTurn_preservesCharacter l).karoubiRoot ()

end Geometry.ExoticSphere.SlotActions.SlotSystem

namespace Geometry.ExoticSphere.SlotActions.TranslationAction
variable {p : SlotSystem} (t : TranslationAction p)

def splitAction (v : TorusLabel) := p.splitSlotsCenterMap (t.slot v)

def splitVertex (i) := p.splitVertexCenterMap i (t.vertex i)

lemma splitSlots_tensor (v) :
    p.splitTensor.PreservesCenterProduct (t.splitAction v) (t.splitAction v) (t.splitAction v) := by
  have h :
      p.balancedTensor.PreservesCenterProduct (p.face (t.slot v)) (p.face (t.slot v))
        (p.face (t.slot v)) :=
    .of_cls (fun x y => t.stack v x.val y.val)
  exact p.fold_focus.braid h

lemma splitVertex_actAtPort {i} (j : IncidentSlots i) :
    (p.actAtPort j).PreservesCenterProduct (t.splitVertex i)
      (t.splitAction Skein.TorusSlopes.firstSlope) (t.splitVertex i) := by
  have h :
      (p.balancedAction j).PreservesCenterProduct (p.side i (t.vertex i))
        (p.face (t.slot Skein.TorusSlopes.firstSlope))
      (p.side i (t.vertex i)) :=
    .of_cls (fun x y => t.leg j x y.val)
  exact ((p.actAtPort_focus j).braid h : _)

lemma splitSlots_changeBasis (l v) :
    (p.changeBasis l).Sends (t.splitAction v) (t.splitAction (transform l v)) := by
  have h : (p.balancedTurn l).Sends (p.face (t.slot v)) (p.face (t.slot (transform l v))) :=
    .of_cls (fun x => (t.turn l v x.val).symm)
  exact (p.balancedTurn_preservesCharacter l).extendKaroubiCenter h

lemma splitVertex_at (i) (x) :
    (GradedCategory.component ((p.raiseVertex i).obj x) (t.splitVertex i)).cls =
      (p.raiseVertex i).h ((t.vertex i).cls x) :=
  ((p.raiseVertex_sends_center i (t.vertex i)).cls x).symm

private lemma vac_rule {S : Morita.BundledCategory} {I : Type} {u : I → S} {T : GradedCategory}
    (F : (S.gradedRestriction u).GradedFunctor T) {z : S.Center} {w : T.Center}
    (e : F.Sends (S.gradedRestrictionLeadingHom u z) w) (x : I) (h : z.cls (u x) = S.one (u x)) :
    GradedCategory.component (F.obj x) w = 1 := by
  apply GradedCategory.EndZero.ext
  refine (e.cls x).symm.trans ?_
  change F.h (x := x) (y := x) (z.cls (u x)) = _
  rw [h]
  exact F.iden x

lemma splitSlots_vac (v) : GradedCategory.component p.splitSlotsVac (t.splitAction v) = 1 :=
  vac_rule (z := t.slot v) p.raiseSlot (p.raiseSlot_sends_center (t.slot v)) p.balancedUnit (t.slot_vac v)

lemma splitVertex_vac (i) : GradedCategory.component (p.splitVertexVac i) (t.splitVertex i) = 1 :=
  vac_rule (S := p.vertices i) (u := id) (z := t.vertex i) (p.raiseVertex i)
    (p.raiseVertex_sends_center i (t.vertex i)) (p.vertexVacuum i) (t.vertex_vac i)

end Geometry.ExoticSphere.SlotActions.TranslationAction

lemma CategoryTheory.GradedTensor.balancedAt_cancel {S : Morita.BundledCategory}
    {W : CategoryTheory.GradedTensor S}
    {a b} (u : IsUnit a) {x}
    (s : W.BalancedAt a x) (t : W.BalancedAt (a*b) x) :
    W.BalancedAt b x := by
  let l := (Center.proj S x).comp W.leftActionOfUnitEnd
  let r := (Center.proj S x).comp W.rightActionOfUnitEnd
  change l b = r b
  change l a = r a at s
  change l (a*b) = r (a*b) at t
  rw [map_mul, map_mul, s] at t
  exact (u.map r).mul_left_cancel t

lemma CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.lift_last_of_lift
    {S T : Morita.BundledCategory} (F : S ⥤ₕ T)
    {x} (b : Morita.DegreeZeroEnd T.underlying (F.obj x))
    (h : ∃ a : S.cohomology x x, F.mapCohomology a = b.cls) :
    ∃ a, F.mapEnd x a = b := by
  obtain ⟨a, g, k⟩ := Morita.Homogeneous.exists_lift (r := 0) (d := 0) F.mapCohomology.toLinearMap
    (fun ga => by rw [add_zero]; exact F.mapCohomology.map_degree ga) (by rw [add_zero]; exact b.gr) h
  exact ⟨⟨a, g⟩, Morita.DegreeZeroEnd.unique k⟩

namespace Geometry.ExoticSphere.SlotActions.LocalizedActions
variable {H : Morita.PerfectHulls} {p : SlotSystem} (D : LocalizedActions H p)

lemma unitEnd_fraction (b : D.localized.gradedTensor.UnitEnd) :
    ∃ v, IsUnit (D.rinsed v) ∧ ∃ w, D.rinsed w = D.rinsed v * b := by
  obtain ⟨_, ⟨f, n, rfl⟩, a, k⟩ :=
    (D.slot.isLocalization.post p.slotUnit p.slotUnit).clearsDenominators b.cls
  have u : IsUnit (D.rinsed (p.coeff f)) := by
    have e : D.rinsed (p.coeff f) = D.localized.coeff f :=
      D.localizePreservesMark.slot f p.slotUnit
    rw [e]
    exact D.localized_localScalars.coeff n
  refine ⟨_, u, D.localize.slots.lift_last_of_lift (x := p.slotUnit) _ ⟨a, ?_⟩⟩
  dsimp only at k
  rw [D.slot_pre] at k
  exact k.symm

lemma balanced_localize {x} (sx : p.Balanced x) :
    D.localized.Balanced (D.localize.slots.obj x) := by
  have g (z) := D.localizePreservesMark.carry.balancedAt (D.rinsed_match z) (sx z)
  intro b
  obtain ⟨v, u, w, h⟩ := D.unitEnd_fraction b
  exact CategoryTheory.GradedTensor.balancedAt_cancel u (g v) (by rw [← h]; exact g w)

lemma balanced_includeHull {x} (sx : D.localized.Balanced x) :
    D.localizedHull.Balanced (D.includeHull.slots.obj x) := by
  intro b
  obtain ⟨a, h⟩ := D.includeHull.slots.lift_last_of_lift (x := D.localized.slotUnit) b
    ((D.includeHull_ff D.localized.slotUnit D.localized.slotUnit).surjective b.cls)
  rw [← h]
  have m :
      D.localized.gradedTensor.MapsUnitEnd D.localizedHull.gradedTensor D.includeHull.slots a
        (D.includeHull.slots.mapEnd _ a) :=
    Morita.IsConjugate.refl _
  exact D.includeHullPreservesMark.carry.balancedAt m (sx a)

/-- `Balanced` objects stay so after full localization and completion. -/
lemma balanced_inlay {x} (sx : p.Balanced x) :
    D.localizedHull.Balanced (D.localizationMap.slots.obj x) :=
  D.balanced_includeHull (D.balanced_localize sx)

end Geometry.ExoticSphere.SlotActions.LocalizedActions

end

end OAI
