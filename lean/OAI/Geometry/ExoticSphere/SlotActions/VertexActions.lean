import OAI.CategoryTheory.GradedTensor.UnitAndAssociator
import OAI.Geometry.Skein.TorusSlopes.PrimitiveVectors

/-!
Slot categories act at the incident vertices. The actions have compatible vacuum and composition
maps.
-/

/-! ## Slot/vertex action system -/

namespace OAI

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open OAI.Geometry.ExoticSphere.Decomposition OAI.Geometry.ExoticSphere.Charge.Collar
  OAI.Geometry.ExoticSphere.Incidence OAI.Geometry.Manifold.TorusGluing

set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.toQuasiFunctor Morita.IndexedCategory.identity

namespace CategoryTheory.BigradedDG.Morita.BundledCategory.CohomologyNatIso
variable {S T : BundledCategory} {F G : S ⥤ₕ T}

lemma fullyFaithful (p : CohomologyNatIso F G) (f : F.underlying.FullyFaithful) :
    G.underlying.FullyFaithful := by
  intro x y
  have h : (G.mapCohomology (x := x) (y := y) : _ → _) =
      (p.app x).transportHom (p.app y) ∘ F.mapCohomology := funext fun a => (p.naturality a).transportHom.symm
  exact h.symm ▸ ((p.app x).transportHom_bijective (p.app y)).comp (f x y)

lemma iso_fullyFaithful (F : S ⥤ₕ S) (p : CohomologyNatIso F S.identity) :
    F.underlying.FullyFaithful :=
  p.symm.fullyFaithful (fun x y => by
    change Function.Bijective (S.identity.mapCohomology (x := x) (y := y))
    have e : (S.identity.mapCohomology (x := x) (y := y) : _ → _) = id := funext identity_h
    exact e.symm ▸ Function.bijective_id)

/-- A homotopy equivalence on cohomology implies full faithfulness on cohomology. -/
lemma equiv_fullyFaithful (F : S ⥤ₕ T) (G : T ⥤ₕ S)
    (p : CohomologyNatIso (G.after F) S.identity)
    (q : CohomologyNatIso (F.after G) T.identity) : F.underlying.FullyFaithful := by
  intro x y
  have h : Function.Bijective (G.mapCohomology ∘ F.mapCohomology (x := x) (y := y)) := by
    have e :
        ((G.after F).mapCohomology (x := x) (y := y) : _ → _) = G.mapCohomology ∘ F.mapCohomology :=
      funext (G.after_h F)
    exact e ▸ iso_fullyFaithful _ p x y
  constructor
  · exact h.injective.of_comp
  intro a
  obtain ⟨b, w⟩ := h.surjective (G.mapCohomology a)
  refine ⟨b, (iso_fullyFaithful _ q _ _).injective ?_⟩
  change (F.after G).mapCohomology (F.mapCohomology b) = (F.after G).mapCohomology a
  rw [F.after_h, F.after_h]
  exact congrArg F.mapCohomology w

end CategoryTheory.BigradedDG.Morita.BundledCategory.CohomologyNatIso

namespace Geometry.ExoticSphere.SlotActions

structure SlotCategories where
  slots : Morita.BundledCategory
  vertices (i : Seam) : Morita.BundledCategory
  slotUnit : slots
  vertexVacuum (i) : vertices i

structure SlotOperations (g : SlotCategories) where
  tensor : Bifunctor g.slots g.slots g.slots
  leg {i} (d : IncidentSlots i) : Bifunctor (g.vertices i) g.slots (g.vertices i)
  turn (t : TorusMatrix) : g.slots ⥤ₕ g.slots

variable {g g' : SlotCategories} {e : SlotOperations g}

structure UnitAssociators (e : SlotOperations g) where
  unitR : CohomologyNatIso (e.tensor.left g.slotUnit) g.slots.identity
  unitL : CohomologyNatIso (e.tensor.right g.slotUnit) g.slots.identity
  assoc : CategoryTheory.GradedTensor.Associator e.tensor e.tensor
  legUnit {i} (d : IncidentSlots i) : CohomologyNatIso ((e.leg d).left g.slotUnit) (g.vertices i).identity
  legAssoc {i} (d : IncidentSlots i) : CategoryTheory.GradedTensor.Associator (e.leg d) e.tensor

abbrev UnitAssociators.gradedTensor (a : UnitAssociators e) : CategoryTheory.GradedTensor g.slots :=
  ⟨_, _, a.unitR, a.unitL, a.assoc⟩

abbrev UnitAssociators.action (a : UnitAssociators e) {i} (d : IncidentSlots i) :
    a.gradedTensor.RightAction (g.vertices i) :=
  ⟨_, a.legUnit d, a.legAssoc d⟩

structure CompatibleActions (e : SlotOperations g) extends UnitAssociators e where
  cross {i} (d f : IncidentSlots i) : d ≠ f → (toUnitAssociators.action d).CommutesWith (toUnitAssociators.action f)
  pos (t : TorusMatrix) : t.det = 1 → toUnitAssociators.gradedTensor.PreservesTensor toUnitAssociators.gradedTensor (e.turn t)
  neg (t : TorusMatrix) : t.det = -1 → toUnitAssociators.gradedTensor.ReversesTensor toUnitAssociators.gradedTensor (e.turn t)
  oneTurn : CohomologyNatIso (e.turn 1) g.slots.identity
  mulTurn (t u) : CohomologyNatIso ((e.turn t).after (e.turn u)) (e.turn (t*u))

structure MarkedActions (e : SlotOperations g) extends CompatibleActions e where
  t : toUnitAssociators.gradedTensor.UnitEnd
  turn_t (l) : toUnitAssociators.gradedTensor.MapsUnitEnd toUnitAssociators.gradedTensor (e.turn l) t t

structure SlotSystem extends SlotCategories, SlotOperations toSlotCategories, MarkedActions toSlotOperations

abbrev MarkedActions.pack (r : MarkedActions e) : SlotSystem := ⟨_, _, r⟩

structure ActionMap (g g' : SlotCategories) where
  slots : g.slots ⥤ₕ g'.slots
  vertices (i) : g.vertices i ⥤ₕ g'.vertices i

structure PreservesActions (e : SlotOperations g) (f : SlotOperations g') (j : ActionMap g g') where
  stack : CohomologyNatIso (j.slots.after e.tensor) (f.tensor.after (j.slots.tensor j.slots))
  leg {i} (d : IncidentSlots i) : CohomologyNatIso ((j.vertices i).after (e.leg d)) ((f.leg d).after ((j.vertices i).tensor j.slots))
  turn (t) : CohomologyNatIso (j.slots.after (e.turn t)) ((f.turn t).after j.slots)
  vacV (i) : (g'.vertices i).Isomorphic ((j.vertices i).obj (g.vertexVacuum i)) (g'.vertexVacuum i)

structure PreservesMark (p q : SlotSystem) (j : ActionMap p.toSlotCategories q.toSlotCategories)
    extends PreservesActions p.toSlotOperations q.toSlotOperations j where
  t : p.gradedTensor.MapsUnitEnd q.gradedTensor j.slots p.t q.t

namespace PreservesMark
variable {p q : SlotSystem} {j : ActionMap p.toSlotCategories q.toSlotCategories}
  (k : PreservesMark p q j)

def carry : p.gradedTensor.PreservesTensor q.gradedTensor j.slots := .ofNatIso k.stack

def mate {i} (d : IncidentSlots i) :
    (p.action d).Equivariance (q.action d) j.slots (j.vertices i) :=
  .ofNatIso (k.leg d)

include k
lemma vac : q.slots.Isomorphic (j.slots.obj p.slotUnit) q.slotUnit := k.t.unit

end PreservesMark

namespace SlotSystem
variable (p : SlotSystem)

open scoped Skein.TorusSlopes

lemma turn_vac (t) : p.slots.Isomorphic ((p.turn t).obj p.slotUnit) p.slotUnit :=
  (p.turn_t t).unit

def turnUnitEnd (l : TorusMatrix) : p.gradedTensor.UnitEnd →ₐ[ℂ] p.gradedTensor.UnitEnd :=
  (p.turn_vac l).some.conjugateEnd.comp ((p.turn l).mapEnd _)

lemma turnUnitEnd_match (l a) :
    p.gradedTensor.MapsUnitEnd p.gradedTensor (p.turn l) a (p.turnUnitEnd l a) := by
  rw [turnUnitEnd, AlgHom.comp_apply]
  exact CategoryTheory.GradedTensor.MapsUnitEnd.of_iso (W := p.gradedTensor) (W' := p.gradedTensor)
    (F := p.turn l) (p.turn_vac l).some a

lemma turnUnitEnd_t (l) : p.turnUnitEnd l p.t = p.t :=
  (p.turnUnitEnd_match l p.t).unique (p.turn_t l)

lemma turnUnitEnd_one (a) : p.turnUnitEnd 1 a = a :=
  ((p.turnUnitEnd_match 1 a).along p.oneTurn).unique (.id a)

lemma turnUnitEnd_mul (l k a) :
    p.turnUnitEnd l (p.turnUnitEnd k a) = p.turnUnitEnd (l*k) a :=
  (((p.turnUnitEnd_match k a).trans (p.turnUnitEnd_match l _)).along (p.mulTurn l k)).unique
    (p.turnUnitEnd_match _ a)

lemma turn_balancedAt_all (l : TorusMatrix) {x} (h : ∀ a, p.gradedTensor.BalancedAt a x) (a) :
    p.gradedTensor.BalancedAt a ((p.turn l).obj x) := by
  have m := p.turnUnitEnd_match l (p.turnUnitEnd l⁻¹ a)
  rw [turnUnitEnd_mul, mul_inv_cancel, turnUnitEnd_one] at m
  rcases Skein.TorusSlopes.det_or l with d|d
  · exact (p.pos l d).balancedAt m (h _)
  · exact (p.neg l d).balancedAt m (h _)

open MvPolynomial (X rename)

def slot : Morita.PolynomialRing Unit →ₐ[ℂ] p.slots.Center :=
  MvPolynomial.aeval (fun _ => p.gradedTensor.rightActionOfUnitEnd p.t)

def vertex (i) : Morita.PolynomialRing (IncidentSlots i) →ₐ[ℂ] (p.vertices i).Center :=
  MvPolynomial.aeval (fun d => (p.action d).centralAction p.t)

lemma slot_X (i) : p.slot (X i) = p.gradedTensor.rightActionOfUnitEnd p.t :=
  MvPolynomial.aeval_X ..

lemma vertex_X {i} (d : IncidentSlots i) :
    p.vertex i (X d) = (p.action d).centralAction p.t :=
  MvPolynomial.aeval_X ..

/-- Localized scalars available at this level. -/
structure LocalScalars : Prop where
  slot {f} : f ≠ 0 → IsUnit (p.slot f)
  vertex {i f} : f ∈ seamDenominators i → IsUnit (p.vertex i f)

def coeff : Morita.PolynomialRing Unit →ₐ[ℂ] p.gradedTensor.UnitEnd :=
  (Center.proj _ p.slotUnit).comp p.slot

lemma coeff_X (i) : p.coeff (X i) = p.t := by
  change (p.slot _).at p.slotUnit = _
  rw [slot_X]
  exact p.gradedTensor.rightActionOfUnitEnd_unit _

lemma insR_coeff (f) : p.gradedTensor.rightActionOfUnitEnd (p.coeff f) = p.slot f := by
  have h : p.gradedTensor.rightActionOfUnitEnd.comp p.coeff = p.slot :=
    MvPolynomial.algHom_ext (fun i => by rw [AlgHom.comp_apply, coeff_X, slot_X])
  exact DFunLike.congr_fun h f

lemma LocalScalars.coeff {p : SlotSystem} (h : p.LocalScalars) {f} (n : f ≠ 0) :
    IsUnit (p.coeff f) :=
  (h.slot n).map (Center.proj _ p.slotUnit)

end SlotSystem

namespace PreservesMark
variable {p q : SlotSystem} {j : ActionMap p.toSlotCategories q.toSlotCategories}
  (k : PreservesMark p q j)
include k

lemma coeff (f) : p.gradedTensor.MapsUnitEnd q.gradedTensor j.slots (p.coeff f) (q.coeff f) := by
  let l := k.vac.some
  have e : l.conjugateEnd.comp ((j.slots.mapEnd _).comp p.coeff) = q.coeff :=
    MvPolynomial.algHom_ext (fun _ => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, SlotSystem.coeff_X, SlotSystem.coeff_X]
      exact k.t.conjugate l)
  rw [← e, AlgHom.comp_apply, AlgHom.comp_apply]
  exact .of_iso (W := p.gradedTensor) (W' := q.gradedTensor) (F := j.slots) l _

lemma slot (f x) :
    j.slots.mapEnd x ((p.slot f).at x) = (q.slot f).at (j.slots.obj x) := by
  rw [← p.insR_coeff, ← q.insR_coeff]
  exact k.carry.rightActionOfUnitEnd (k.coeff f) x

lemma vertex (i f x) :
    (j.vertices i).mapEnd x ((p.vertex i f).at x) = (q.vertex i f).at ((j.vertices i).obj x) := by
  have e : ((j.vertices i).mapEnd x).comp ((Center.proj _ x).comp (p.vertex i)) =
      (Center.proj _ _).comp (q.vertex i) :=
    MvPolynomial.algHom_ext (fun d => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, SlotSystem.vertex_X,
          SlotSystem.vertex_X]
      exact (k.mate d).centralAction k.t x)
  exact DFunLike.congr_fun e f

end PreservesMark

lemma legGood_slot {i} (d : IncidentSlots i) {f : Morita.PolynomialRing Unit} (n : f ≠ 0) :
    MvPolynomial.rename (fun _ => d) f ∈ seamDenominators i := by
  change MvPolynomial.rename _ (MvPolynomial.rename _ f) ≠ 0
  rw [MvPolynomial.rename_rename]
  exact fun h => n (MvPolynomial.rename_injective _ (fun _ _ _ => rfl)
    (h.trans (map_zero _).symm))

end Geometry.ExoticSphere.SlotActions

namespace CategoryTheory.BigradedDG.Morita.BundledCategory
variable {S T U S' T' U' : BundledCategory}

def CohomologyNatIso.paste {f : S ⥤ₕ S'} {g : T ⥤ₕ T'} {h : U ⥤ₕ U'}
    {i : S ⥤ₕ T} {i' : S' ⥤ₕ T'} {j : T ⥤ₕ U} {j' : T' ⥤ₕ U'}
    (p : CohomologyNatIso (i'.after f) (g.after i))
    (q : CohomologyNatIso (j'.after g) (h.after j)) :
    CohomologyNatIso ((j'.after i').after f) (h.after (j.after i)) where
  app x := ((p.app x).map j'.underlying).trans (q.app (i.obj x))
  naturality a := by
    rw [QuasiFunctor.after_h, QuasiFunctor.after_h, QuasiFunctor.after_h h, QuasiFunctor.after_h]
    have l := p.naturality a
    have r := q.naturality (i.mapCohomology a)
    rw [QuasiFunctor.after_h, QuasiFunctor.after_h] at l r
    exact (l.map j'.underlying).trans r

@[elab_as_elim] lemma tensorProductInduction {x y : S.tensorProduct T}
    (p : (S.tensorProduct T).cohomology x y → Prop) (zero : p 0)
    (add : ∀ a b, p a → p b → p (a + b))
    (outer : ∀ (a : S.cohomology x.1 y.1) (b : T.cohomology x.2 y.2), p (crossProduct a b))
    (v) : p v :=
  Kunneth.induction (p := p) zero add outer v

def CohomologyNatIso.tensorComp (i : S ⥤ₕ T) (i' : S' ⥤ₕ T') (j : T ⥤ₕ U) (j' : T' ⥤ₕ U') :
    CohomologyNatIso ((j.tensor j').after (i.tensor i')) ((j.after i).tensor (j'.after i')) where
  app x := .refl _ _
  naturality {x y} a := by
    have e :
        ((j.tensor j').after (i.tensor i')).mapCohomology a =
          ((j.after i).tensor (j'.after i')).mapCohomology a := by
      induction a using tensorProductInduction with
      | zero => rw [map_zero,map_zero]
      | add a b ha hb => rw [map_add,map_add,ha,hb]
      | outer a b =>
        change ((j.tensor j').after (i.tensor i')).mapCohomology₂ a b =
          ((j.after i).tensor (j'.after i')).mapCohomology₂ a b
        rw [QuasiFunctor.plug_mapCohomology₂, QuasiFunctor.tensor_mapCohomology₂,
            QuasiFunctor.tensor_mapCohomology₂, QuasiFunctor.after_h, QuasiFunctor.after_h]
    rw [e]
    exact .refl _

variable {S'' T'' U'' : BundledCategory}

def CohomologyNatIso.pasteBi {f : Bifunctor S S' S''} {g : Bifunctor T T' T''}
    {h : Bifunctor U U' U''}
    {i : S ⥤ₕ T} {i' : S' ⥤ₕ T'} {i'' : S'' ⥤ₕ T''}
    {j : T ⥤ₕ U} {j' : T' ⥤ₕ U'} {j'' : T'' ⥤ₕ U''}
    (p : CohomologyNatIso (i''.after f) (g.after (i.tensor i')))
    (q : CohomologyNatIso (j''.after g) (h.after (j.tensor j'))) :
    CohomologyNatIso ((j''.after i'').after f) (h.after ((j.after i).tensor (j'.after i'))) :=
  (p.paste q).trans ((tensorComp ..).post h)

end CategoryTheory.BigradedDG.Morita.BundledCategory

namespace Geometry.ExoticSphere.SlotActions
variable {s t u : SlotCategories}

abbrev ActionMap.after (j : ActionMap t u) (i : ActionMap s t) : ActionMap s u :=
  ⟨j.slots.after i.slots, fun d => (j.vertices d).after (i.vertices d)⟩

def PreservesActions.trans {i : ActionMap s t} {j : ActionMap t u} {p q r}
    (a : PreservesActions p q i) (b : PreservesActions q r j) : PreservesActions p r
      (j.after i) where
  stack := a.stack.pasteBi b.stack
  leg d := (a.leg d).pasteBi (b.leg d)
  turn l := (a.turn l).paste (b.turn l)
  vacV d := ⟨((a.vacV d).some.map (j.vertices d).underlying).trans (b.vacV d).some⟩

def PreservesMark.trans {p q r : SlotSystem} {i j}
    (a : PreservesMark p q i) (b : PreservesMark q r j) : PreservesMark p r (j.after i) where
  toPreservesActions := a.toPreservesActions.trans b.toPreservesActions
  t := a.t.trans b.t

end Geometry.ExoticSphere.SlotActions

end

end OAI

namespace OAI

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open OAI.Geometry.ExoticSphere.Decomposition OAI.Geometry.ExoticSphere.Charge.Collar
  OAI.Geometry.ExoticSphere.Incidence OAI.Geometry.Manifold.TorusGluing

set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.toQuasiFunctor Morita.IndexedCategory.identity

namespace Geometry.ExoticSphere.SlotActions

abbrev NonzeroPolynomials : Set (Morita.PolynomialRing Unit) := {f | f ≠ 0}

structure Localizations (p : SlotSystem) where
  slot : Morita.PolynomialLocalization p.slots.underlying NonzeroPolynomials
  vertex (i) : Morita.PolynomialLocalization (p.vertices i).underlying (seamDenominators i)
  slot_pre (x f) : (slot.eval x f).val = (p.slot f).cls x
  vertex_pre (i x f) : ((vertex i).eval x f).val = (p.vertex i f).cls x

variable {p : SlotSystem}

lemma Localizations.slot_center (t : Localizations p) (f) {x y} (a : p.slots.cohomology x y) :
    (t.slot.eval y f).val ⋄ a = a ⋄ (t.slot.eval x f).val := by
  rw [t.slot_pre, t.slot_pre]
  exact (p.slot f).nat a

abbrev Localizations.localizedG (t : Localizations p) : SlotCategories :=
  ⟨t.slot.target.bundled, fun i => (t.vertex i).target.bundled, p.slotUnit, p.vertexVacuum⟩

abbrev Localizations.localize (t : Localizations p) : ActionMap p.toSlotCategories t.localizedG :=
  ⟨⟨_, t.slot.map⟩, fun i => ⟨_, (t.vertex i).map⟩⟩

abbrev SlotCategories.bulk (g : SlotCategories) (h : Morita.PerfectHulls) : SlotCategories where
  slots := (h.hull g.slots.underlying).category
  slotUnit := (h.hull g.slots.underlying).includeObj g.slotUnit
  vertices i := (h.hull (g.vertices i).underlying).category
  vertexVacuum i := (h.hull (g.vertices i).underlying).includeObj (g.vertexVacuum i)

abbrev SlotCategories.includeHull (g : SlotCategories) (h : Morita.PerfectHulls) :
    ActionMap g (g.bulk h) :=
  ⟨(h.hull _).inclusionFunctor, fun _ => (h.hull _).inclusionFunctor⟩

structure LocalizedOperations (h : Morita.PerfectHulls)
    (p : SlotSystem) extends Localizations p where
  stack : Morita.PolynomialLocalization.BinaryLift h slot slot p.tensor.underlying
  leg {i} (d : IncidentSlots i) : Morita.PolynomialLocalization.BinaryLift h (vertex i) slot (p.leg d).underlying
  turn (l) : Morita.PolynomialLocalization.UnaryLift h slot (p.turn l).underlying

variable {h : Morita.PerfectHulls}

namespace LocalizedOperations
variable (a : LocalizedOperations h p)

abbrev localizedHullG := a.localizedG.bulk h

abbrev includeHull : ActionMap a.localizedG a.localizedHullG := a.localizedG.includeHull h

abbrev localizationMap : ActionMap p.toSlotCategories a.localizedHullG :=
  a.includeHull.after a.localize

abbrev localizedE : SlotOperations a.localizedG where
  tensor := ⟨_, a.stack.liftedMap⟩
  leg d := ⟨_, (a.leg d).liftedMap⟩
  turn l := ⟨_, (a.turn l).liftedMap⟩

abbrev localizedHullE : SlotOperations a.localizedHullG where
  tensor := a.stack.act
  leg d := (a.leg d).act
  turn l := (a.turn l).act

def localizePreservesActions : PreservesActions p.toSlotOperations a.localizedE a.localize where
  stack := .ofDerivedIso _ _ a.stack.commutes.eqv.symm
  leg d := .ofDerivedIso _ _ (a.leg d).commutes.eqv.symm
  turn l := .ofDerivedIso _ _ (a.turn l).commutes.eqv.symm
  vacV _ := ⟨.refl _ _⟩

def includeHullPreservesActions : PreservesActions a.localizedE a.localizedHullE a.includeHull where
  stack := .ofDerivedIso _ _ a.stack.extendsAct.some.symm
  leg d := .ofDerivedIso _ _ (a.leg d).extendsAct.some.symm
  turn l := .ofDerivedIso _ _ (a.turn l).extendsAct.some.symm
  vacV _ := ⟨.refl _ _⟩

end LocalizedOperations

structure LocalizedActions (h : Morita.PerfectHulls)
    (p : SlotSystem) extends LocalizedOperations h p where
  localizedB : CompatibleActions toLocalizedOperations.localizedE
  localizedHullB : CompatibleActions toLocalizedOperations.localizedHullE

lemma lift_t {g : SlotCategories} {f : SlotOperations g} {j : ActionMap p.toSlotCategories g}
    (k : PreservesActions p.toSlotOperations f j) (l) :
    Morita.IsConjugate ((f.turn l).mapCohomology (j.slots.mapCohomology p.t.cls))
      (j.slots.mapCohomology p.t.cls) := by
  have w := (k.turn l).symm.conjugateMaps p.t.cls
  rw [QuasiFunctor.after_h, QuasiFunctor.after_h] at w
  exact w.trans (Morita.IsConjugate.map (p.turn_t l) j.slots)

namespace LocalizedActions
variable (a : LocalizedActions h p)

abbrev localized : SlotSystem where
  toSlotCategories := a.localizedG
  toSlotOperations := a.localizedE
  toCompatibleActions := a.localizedB
  t := a.localize.slots.mapEnd p.slotUnit p.t
  turn_t := lift_t a.localizePreservesActions

def localizePreservesMark : PreservesMark p a.localized a.localize where
  toPreservesActions := a.localizePreservesActions
  t := Morita.IsConjugate.refl _

abbrev localizedHull : SlotSystem where
  toSlotCategories := a.localizedHullG
  toSlotOperations := a.localizedHullE
  toCompatibleActions := a.localizedHullB
  t := a.includeHull.slots.mapEnd a.localized.slotUnit a.localized.t
  turn_t := lift_t (p := a.localized) a.includeHullPreservesActions

def includeHullPreservesMark : PreservesMark a.localized a.localizedHull a.includeHull where
  toPreservesActions := a.includeHullPreservesActions
  t := Morita.IsConjugate.refl _

def inlayPreservesMark : PreservesMark p a.localizedHull a.localizationMap :=
  a.localizePreservesMark.trans a.includeHullPreservesMark

lemma slot_post (x f) : (a.slot.localizedEval x f).val = (a.localized.slot f).cls x := by
  change a.localize.slots.mapCohomology (a.slot.eval x f).val = _
  rw [a.slot_pre]
  exact congrArg Morita.DegreeZeroEnd.cls (a.localizePreservesMark.slot f x)

lemma vertex_post (i x f) :
    ((a.vertex i).localizedEval x f).val = (a.localized.vertex i f).cls x := by
  change (a.localize.vertices i).mapCohomology ((a.vertex i).eval x f).val = _
  rw [a.vertex_pre]
  exact congrArg Morita.DegreeZeroEnd.cls (a.localizePreservesMark.vertex i f x)

lemma localized_localScalars : a.localized.LocalScalars where
  slot {f} n := by
    rw [Center.unit_iff]
    intro x
    rw [Morita.DegreeZeroEnd.unit_iff]
    have e : a.slot.localizedEval x f = ((a.localized.slot f).at x).val :=
      a.slot_post x f
    exact e ▸ a.slot.isUnit x n
  vertex {i f} n := by
    rw [Center.unit_iff]
    intro x
    rw [Morita.DegreeZeroEnd.unit_iff]
    have e : (a.vertex i).localizedEval x f = ((a.localized.vertex i f).at x).val :=
      a.vertex_post i x f
    exact e ▸ (a.vertex i).isUnit x n

lemma includeHull_gen : a.localizedHull.slots.Generates a.includeHull.slots.obj :=
  (a.slot.perfectHull h).generates

lemma includeHull_genV (i) :
    (a.localizedHull.vertices i).Generates (a.includeHull.vertices i).obj :=
  ((a.vertex i).perfectHull h).generates

lemma includeHull_ff : a.includeHull.slots.underlying.FullyFaithful :=
  (a.slot.perfectHull h).fullyFaithful

lemma perfect : a.localizedHull.slots.IsComplete := (a.slot.perfectHull h).perfect

end LocalizedActions

structure ActionLocalization (h : Morita.PerfectHulls)
    (p : SlotSystem) extends LocalizedActions h p where
  localizedHull_localScalars : toLocalizedActions.localizedHull.LocalScalars

end Geometry.ExoticSphere.SlotActions

abbrev CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.extendToHull
    {s t : Morita.BundledCategory} (f : s ⥤ₕ t) (h : Morita.PerfectHulls) :
    (h.hull s.underlying).category ⥤ₕ (h.hull t.underlying).category :=
      (h.extendMap f.underlying).lift

section
attribute [local semireducible] Morita.QuasiFunctor.compose

def CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.extendToHullDerivedIso
    {s t : Morita.BundledCategory} (f : s ⥤ₕ t) (h : Morita.PerfectHulls) :
    Morita.DerivedEquivalence ((f.extendToHull h).after
        (h.hull s.underlying).inclusionFunctor).underlying.bimodule
      ((h.hull t.underlying).inclusionFunctor.after f).underlying.bimodule :=
  (h.extendMap f.underlying).comparison.symm

end

def CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.extendToHullPut
    {s t : Morita.BundledCategory} (f : s ⥤ₕ t) (h : Morita.PerfectHulls) :
    CohomologyNatIso ((f.extendToHull h).after (h.hull s.underlying).inclusionFunctor)
      ((h.hull t.underlying).inclusionFunctor.after f) :=
  .ofDerivedIso _ _ (f.extendToHullDerivedIso h)

namespace Geometry.ExoticSphere.SlotActions
variable {h : Morita.PerfectHulls} {p q : SlotSystem}

abbrev ActionMap.bulk {s t : SlotCategories} (j : ActionMap s t) (h : Morita.PerfectHulls) :
    ActionMap (s.bulk h) (t.bulk h) :=
  ⟨j.slots.extendToHull h, fun i => (j.vertices i).extendToHull h⟩

abbrev LocalizedOperations.localizeHull (a : LocalizedOperations h p) :
    ActionMap (p.toSlotCategories.bulk h) a.localizedHullG := a.localize.bulk h

structure ActionMap.NaturalIso {s t : SlotCategories} (i j : ActionMap s t) where
  slots : CohomologyNatIso i.slots j.slots
  vertices (d) : CohomologyNatIso (i.vertices d) (j.vertices d)

def ActionMap.bulkIncludeHull {s t : SlotCategories} (i : ActionMap s t) (h : Morita.PerfectHulls) :
    ((i.bulk h).after (s.includeHull h)).NaturalIso ((t.includeHull h).after i) :=
  ⟨i.slots.extendToHullPut h, fun d => (i.vertices d).extendToHullPut h⟩

abbrev LocalizedOperations.localizedInclusion (a : LocalizedOperations h p) :
    (a.localizeHull.after (p.toSlotCategories.includeHull h)).NaturalIso a.localizationMap :=
  a.localize.bulkIncludeHull h

structure DescendedMap (a : Localizations p) (b : Localizations q)
    (j : ActionMap p.toSlotCategories q.toSlotCategories) where
  slots : Morita.QuasiFunctor a.slot.target b.slot.target j.slots.obj
  vertices (i) : Morita.QuasiFunctor (a.vertex i).target (b.vertex i).target (j.vertices i).obj
  path : (a.slot.map.compose slots).MarkedIso (j.slots.underlying.compose b.slot.map)
  pathV (i) : ((a.vertex i).map.compose (vertices i)).MarkedIso
    ((j.vertices i).underlying.compose (b.vertex i).map)

variable {j : ActionMap p.toSlotCategories q.toSlotCategories}

namespace DescendedMap
variable {a : Localizations p} {b : Localizations q} (d : DescendedMap a b j)

abbrev localized : ActionMap a.localizedG b.localizedG :=
  ⟨⟨_, d.slots⟩, fun i => ⟨_, d.vertices i⟩⟩

lemma localized_h {x y} (f : p.slots.cohomology x y) :
    d.localized.slots.mapCohomology (a.localize.slots.mapCohomology f) =
      b.localize.slots.mapCohomology (j.slots.mapCohomology f) := by
  rw [← QuasiFunctor.after_h, ← QuasiFunctor.after_h]
  exact d.path.map f

lemma localized_hV (i) {x y} (f : (p.vertices i).cohomology x y) :
    (d.localized.vertices i).mapCohomology ((a.localize.vertices i).mapCohomology f) =
      (b.localize.vertices i).mapCohomology ((j.vertices i).mapCohomology f) := by
  rw [← QuasiFunctor.after_h, ← QuasiFunctor.after_h]
  exact (d.pathV i).map f

end DescendedMap

/-- Jump between flows, compatible at all levels. -/
structure LocalizationMap (a : ActionLocalization h p) (b : ActionLocalization h q)
    (j : ActionMap p.toSlotCategories q.toSlotCategories)
    extends DescendedMap a.toLocalizations b.toLocalizations j where
  rawPreservesMark : PreservesMark p q j
  localizedPreservesActions : PreservesActions a.localizedE b.localizedE toDescendedMap.localized
  localizedHullPreservesActions : PreservesActions a.localizedHullE b.localizedHullE (toDescendedMap.localized.bulk h)
  localizeHullNaturalIso : ((toDescendedMap.localized.bulk h).after a.localizeHull).NaturalIso (b.localizeHull.after (j.bulk h))

namespace LocalizationMap
variable {a : ActionLocalization h p} {b : ActionLocalization h q} (r : LocalizationMap a b j)

abbrev localizedHull : ActionMap a.localizedHullG b.localizedHullG := r.localized.bulk h

def localizedPreservesMark : PreservesMark a.localized b.localized r.localized where
  toPreservesActions := r.localizedPreservesActions
  t := by
    change Morita.IsConjugate (r.localized.slots.mapCohomology
        (a.localize.slots.mapCohomology p.t.cls)) (b.localize.slots.mapCohomology q.t.cls)
    rw [r.localized_h]
    exact Morita.IsConjugate.map r.rawPreservesMark.t b.localize.slots

abbrev includeHullNaturalIso :
    (r.localizedHull.after a.includeHull).NaturalIso (b.includeHull.after r.localized) :=
  r.localized.bulkIncludeHull h

def localizedHullPreservesMark : PreservesMark a.localizedHull b.localizedHull r.localizedHull where
  toPreservesActions := r.localizedHullPreservesActions
  t := by
    change Morita.IsConjugate (r.localizedHull.slots.mapCohomology
        (a.includeHull.slots.mapCohomology a.localized.t.cls))
      (b.includeHull.slots.mapCohomology b.localized.t.cls)
    have w := r.includeHullNaturalIso.slots.conjugateMaps a.localized.t.cls
    change Morita.IsConjugate ((r.localizedHull.slots.after _).mapCohomology _)
      ((b.includeHull.slots.after _).mapCohomology _) at w
    rw [QuasiFunctor.after_h, QuasiFunctor.after_h] at w
    exact w.trans (Morita.IsConjugate.map r.localizedPreservesMark.t b.includeHull.slots)

end LocalizationMap

namespace LocalizedActions
variable (a : LocalizedActions h p)

abbrev rinsed : p.gradedTensor.UnitEnd →ₐ[ℂ] a.localized.gradedTensor.UnitEnd :=
  a.localize.slots.mapEnd p.slotUnit

lemma rinsed_match (z) :
    p.gradedTensor.MapsUnitEnd a.localized.gradedTensor a.localize.slots z (a.rinsed z) :=
  Morita.IsConjugate.refl _

abbrev localizedUnitEnd : p.gradedTensor.UnitEnd →ₐ[ℂ] a.localizedHull.gradedTensor.UnitEnd :=
  (a.includeHull.slots.mapEnd a.localized.slotUnit).comp a.rinsed

lemma localizedUnitEnd_match (z) :
    p.gradedTensor.MapsUnitEnd a.localizedHull.gradedTensor a.localizationMap.slots z
      (a.localizedUnitEnd z) := by
  change Morita.IsConjugate ((a.includeHull.slots.after _).mapCohomology _) _
  rw [QuasiFunctor.after_h]
  exact Morita.IsConjugate.refl _

lemma localizedUnitEnd_t : a.localizedUnitEnd p.t = a.localizedHull.t := rfl

lemma turn_localizedUnitEnd (l z) :
    a.localizedHull.turnUnitEnd l (a.localizedUnitEnd z) = a.localizedUnitEnd (p.turnUnitEnd l z) :=
  ((a.localizedUnitEnd_match z).trans (a.localizedHull.turnUnitEnd_match l _)).unique
    (((p.turnUnitEnd_match l z).trans (a.localizedUnitEnd_match _)).along
        (a.inlayPreservesMark.turn l))

end LocalizedActions
end Geometry.ExoticSphere.SlotActions

end

end OAI
