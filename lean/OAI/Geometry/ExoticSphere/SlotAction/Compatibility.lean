import OAI.Geometry.ExoticSphere.CoveredActionSquares
import OAI.Geometry.ExoticSphere.SlotAction.DiagramLocalization
import OAI.Geometry.ExoticSphere.SlotAction.GeneratorCompatibility
import OAI.Geometry.ExoticSphere.SlotActions.CentralLocalization

/-!
The action on both sides of a slot is determined by its compatibility on generating inputs.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace SlotAction
open _root_.CategoryTheory OAI.CategoryTheory.DG SlotActions

variable {F G : VertexDiagram}

abbrev VacuumCharge.slot (s : VacuumCharge F bandContext) :
    PolynomialAction Unit (F.obj bandContext.ctx).bundled :=
  (s.polynomialMap bandContext () true).comp (MvPolynomial.rename (fun _ => VertexActions.bandSlot))

structure LocalizedCharges (s : VacuumCharge F bandContext) (f : F ⟶ G) : Prop where
  segal : G.Segal
  onto (x) : Function.Surjective (f.app x).obj
  slot (x y) : LocalizesHoms NonzeroPolynomials s.slot (DGCat.quasiFunctor (f.app _)) x y
  vertex (i x y) :
    LocalizesHoms (Charge.Collar.seamDenominators i) (s.polynomialMap (.atom (vertex i)) () true)
      (DGCat.quasiFunctor (f.app _)) x y

end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

namespace SlotAction
open _root_.CategoryTheory OAI.CategoryTheory.DG SlotActions
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

attribute [local irreducible] Cochain.coh Morita.QuasiFunctor.mapCohomology

variable {F G : VertexDiagram}

section
variable {x : ContextPresentation SignedColor} {S : Morita.BundledCategory} {vac : S}
variable {u : SingletonComparison F x S.dgCategory vac} {f : F ⟶ G}

lemma comparisonLift_exists (u : SingletonComparison F x S.dgCategory vac) (f : F ⟶ G)
    (onto : Function.Surjective (f.app x.ctx).obj) :
    ∃ (B : Morita.IndexedCategory S) (i : Morita.QuasiFunctor S.underlying B id),
      Nonempty (ComparisonLift (B := B.toCategory) f u vac i.markedMap) := by
  let T := G.obj x.ctx
  let p := u.comparisonMap ≫ MarkedDG.strict (f.app x.ctx)
  let B := T.marked.dg.restrict p.obj
  let j : B.toCategory ⟶ T := T.marked.dg.inclusionFunctor p.obj
  have ff : DGCat.QuasiFullyFaithful j := fun _ _ => CochainMap.quasiIso_id _
  have n := (MarkedDG.qff_strict j).mpr ff
  let k := n.lift p id (fun _ => rfl)
  refine ⟨B, k.rep, ⟨j, ⟨ff, ?_⟩, ?_, ?_⟩⟩

  · intro t
    obtain ⟨s, rfl⟩ := onto t
    obtain ⟨a, _, e⟩ := u.dk.cover s
    exact ⟨a, ⟨((MarkedDG.strict (f.app _)).representsIso e).iso.symm⟩⟩
  · change (f.app x.ctx).obj (u.comparisonMap.obj vac) = _
    rw [u.vac, f.distinguishedObj_natural]
  · rw [MarkedDG.rep_marked]
    exact n.lift_comp ..

private lemma soak_square {S' T T' : Morita.BundledCategory} {D : Type}
    {gate : Set (Morita.PolynomialRing D)}
    {a : PolynomialAction D S} {b : PolynomialAction D T}
    (i : S ⥤ₕ S') (g : T ⥤ₕ T')
    (k : S.underlying.indexed ⟶ T.underlying.indexed)
    (j : S' ⥤ₕ T')
    (square : i.underlying.markedMap ≫ j.underlying.markedMap = k ≫ g.underlying.markedMap)
    (kf : MarkedDG.QuasiFullyFaithful k) (jf : j.underlying.FullyFaithful)
    (ink : ∀ p x,
      ((a p).markedEnd x).mapMarked k = (b p).markedEnd (k.obj x))
    (sw : ∀ x y, LocalizesHoms gate b g x y) (x y) :
    LocalizesHoms gate a i x y := by
  induction k using MarkedDG.induction with | named _ r =>
  let t : S ⥤ₕ T := ⟨_, r⟩
  let d : CohomologyNatIso (j.after i) (g.after t) :=
    .ofUnmarked _ _ (congrArg UnmarkedDG.U.map square)
  rw [localizesHoms_post i j jf, localizesHoms_fellow d, localizesHoms_pre t g (b := b) kf]
  · exact sw _ _
  · intro p
    have h := ink p y
    exact congrArg Morita.DegreeZeroEnd.cls ((BasedEnd₀.ext_mk _).mp h)

variable {D : Type}

lemma SingletonComparison.localizedMap (u : SingletonComparison F x S.dgCategory vac) (f : F ⟶ G)
    (onto : Function.Surjective (f.app x.ctx).obj)
    (gate : Submonoid (Morita.PolynomialRing D))
    (a : PolynomialAction D S) (b : PolynomialAction D (F.obj x.ctx).bundled)
    (ink : ∀ p y,
      ((a p).markedEnd y).mapMarked u.comparisonMap = (b p).markedEnd (u.comparisonMap.obj y))
    (sw : ∀ y z, LocalizesHoms gate b (DGCat.quasiFunctor (f.app x.ctx)) y z) :
    ∃ t : Morita.PolynomialLocalization S.underlying (gate : Set (Morita.PolynomialRing D)),
      (∀ y p, (t.eval y p).val = (a p).cls y) ∧
      Nonempty (ComparisonLift (B := t.target.toCategory) f u vac t.map.markedMap) := by
  obtain ⟨B, i, ⟨v⟩⟩ := comparisonLift_exists u f onto
  have h := soak_square (S := S) (S' := B.bundled) (a := a)
    ⟨_, i⟩ (DGCat.quasiFunctor (f.app x.ctx)) u.comparisonMap (DGCat.quasiFunctor v.incl)
    v.align u.dk.qff ((DGCat.qff_iff_quasiFunctor _).mp v.dk.1) ink sw
  exact ⟨a.tap gate i h, fun _ _ => rfl, ⟨v⟩⟩

end

lemma LocalizedCharges.localizedMap {p : SlotSystem}
    {u : GeneratingComparisons F p.toSlotCategories}
    {s : VacuumCharge F bandContext} {f : F ⟶ G}
    (h : LocalizedCharges s f)
    (shine : IntertwinesActions u p.toSlotOperations)
    (ok : PreservesCell (p := p) u s) :
    ∃ t : Localizations p, Nonempty (LiftedComparisons f u t.localize) := by
  obtain ⟨slot, pre, ⟨v⟩⟩ := u.S.localizedMap f (h.onto _) slotDenominators
    p.slot s.slot (IntertwinesActions.slot_poly shine ok) h.slot

  choose T tp tv using fun i =>
    (u.V i).localizedMap f (h.onto _) (legDenominators i)
      (p.vertex i) _ (IntertwinesActions.vertex_poly shine ok i) (h.vertex i)
  exact ⟨⟨slot, T, pre, tp⟩, ⟨v, fun i => (tv i).some⟩⟩

end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

namespace SlotAction

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.UnmarkedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory SlotActions

attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh CategoryTheory.BigradedDG.tensor

abbrev underlyingDiagram : VertexDiagram ⥤ UnderlyingDiagram :=
  SplitDiagram.post _ forgetMarks

variable {F G : VertexDiagram}
variable {A B C : DGCat} {x y z : ContextPresentation SignedColor}

open Functor.OplaxMonoidal

lemma face_splitSum (F : VertexDiagram) (x y) :
    (underlyingDiagram.obj F).splitSum x y = forgetMarks.map (F.splitSum x y) := by
  have h (A B : DGCat) : δ forgetMarks A B = 𝟙 _ := id_comp (𝟙 _)
  unfold underlyingDiagram
  rw [SplitDiagram.splitSum, SplitDiagram.post_obj_split, h, comp_id]
  rfl

lemma face_run (F : VertexDiagram) (x y : ContextPresentation SignedColor)
    {f : x.toInputs ⟶ y.toInputs} (hf : Inputs.Total f) :
    (underlyingDiagram.obj F).totalMap x y hf = forgetMarks.map (F.totalMap x y hf) := rfl

lemma face_idle (F : VertexDiagram) (x : ContextPresentation SignedColor) :
    (underlyingDiagram.obj F).unitValue x = forgetMarks.map (F.unitValue x) := by
  have h : η forgetMarks = 𝟙 _ := id_comp (𝟙 _)
  open OAI.CategoryTheory.DG.SplitDiagram in
    rw [unitValue, unitValue, ← cancel_epi (((underlyingDiagram.obj F).unit blank_nil).hom),
        Iso.hom_inv_id_assoc]
  rw [face_run]
  unfold underlyingDiagram
  rw [SplitDiagram.post_obj_unit, h, comp_id, ← forgetMarks.map_comp, Iso.hom_inv_id_assoc]

lemma face_mono (h : F.Segal) (x y) :
    Mono ((underlyingDiagram.obj F).splitSum x y) := by
  rw [face_splitSum]
  exact ((MarkedDG.Q_qff _).mpr ((DGCat.weakEq_morita _).mp (F.segal_splitSum h x y)).1).unmarkedDG

lemma face_thorough (h : F.Segal) (x y) :
    CategoryTheory.Monoidal.RightTensorEpi ((underlyingDiagram.obj F).splitSum x y) := by
  rw [face_splitSum]
  have m := (DGCat.weakEq_morita _).mp (F.segal_splitSum h x y)
  exact (CategoryTheory.BigradedDG.Morita.QuasiFunctor.hasRightInverse_morita
      ((DGCat.qff_iff_quasiFunctor _).mp m.1) m.2).thorough

variable {a : A.Obj} {b : B.Obj} {c : C.Obj}

local instance (u : SingletonComparison F x A a) : IsIso (U.map u.comparisonMap) := u.dk.unmarkedDG

namespace SingletonComparison

def layer (u : SingletonComparison F x A a) (h : F.Segal) :
    CoveredObject (underlyingDiagram.obj F) x (U.obj A.marked) where
  p := inv (U.map u.comparisonMap)
  thorough := CategoryTheory.Monoidal.RightTensorEpi.of_isIso _
  cleaves := face_thorough h

lemma point (u : SingletonComparison F x A a) (h : F.Segal) :
    (u.layer h).point = U.map (A.marked.point a) := by
  unfold CoveredObject.point
  rw [face_idle, idle_vacuum]
  have e :
      A.marked.point a ≫ u.comparisonMap = MarkedDG.strict
        (DGCat.point (F.distinguishedObj x.ctx)) :=
    MarkedDG.point_ext u.vac
  change U.map (MarkedDG.strict _) ≫ inv _ = _
  rw [← e, U.map_comp, assoc, IsIso.hom_inv_id, comp_id]

lemma along (u : SingletonComparison F x A a) (v : SingletonComparison G x B b)
    (h : F.Segal) (k : G.Segal) (α : F ⟶ G) (i : A.marked ⟶ B.marked)
    (e : U.map (u.comparisonMap ≫ MarkedDG.strict (α.app x.ctx)) = U.map (i ≫ v.comparisonMap)) :
    (u.layer h).Along (v.layer k) (underlyingDiagram.map α) (U.map i) := by
  unfold CoveredObject.Along
  change inv _ ≫ U.map i = U.map (MarkedDG.strict (α.app x.ctx)) ≫ inv _
  rw [← cancel_epi (U.map u.comparisonMap), IsIso.hom_inv_id_assoc,
    ← U.map_comp_assoc, e, U.map_comp, assoc, IsIso.hom_inv_id, comp_id]

end SingletonComparison

lemma OperationCompatible.inducesMap {u : SingletonComparison F x A a}
    {v : SingletonComparison F y B b}
    {p : A.marked ⟶ B.marked} {f : x.toInputs ⟶ y.toInputs} {hf}
    (d : OperationCompatible u v p (f := f) hf) (h : F.Segal) :
    (u.layer h).InducesMap (v.layer h) f (U.map p) := by
  obtain ⟨_, e, _⟩ := d
  refine ⟨hf, ?_⟩
  rw [face_run]
  change inv _ ≫ U.map p = U.map (MarkedDG.strict _) ≫ inv _
  rw [← cancel_epi (U.map u.comparisonMap), IsIso.hom_inv_id_assoc,
    ← U.map_comp_assoc, e.unmarkedDG, U.map_comp, assoc, IsIso.hom_inv_id, comp_id]

lemma TensorCompatible.inducesMap {u : SingletonComparison F x A a}
    {v : SingletonComparison F y B b} {w : SingletonComparison F z C c}
    {p : A.marked ⊗ B.marked ⟶ C.marked} {f : (x.sum y).toInputs ⟶ z.toInputs} {hf}
    (d : TensorCompatible u v w p (f := f) hf) (h : F.Segal) :
    ((u.layer h).pair (v.layer h)).InducesMap (w.layer h) f (U.map p) := by
  obtain ⟨i, square, _, _, e, _⟩ := d
  have mono : Mono (U.map (MarkedDG.strict (F.splitSum x y))) :=
    (by have m := face_mono h x y; rw [face_splitSum] at m; exact m)
  let k := ((u.layer h).pair (v.layer h)).p
  have left : k ≫ U.map i = 𝟙 _ := by
    unfold k
    simp only [CoveredObject.pair, face_splitSum]
    change (U.map (MarkedDG.strict (F.splitSum x y)) ≫
        (inv (U.map u.comparisonMap) ⊗ₘ inv (U.map v.comparisonMap))) ≫ U.map i = 𝟙 _
    erw [← cancel_mono (U.map (MarkedDG.strict (F.splitSum x y))), id_comp, assoc,
        ← U.map_comp, square, U_tensor, assoc, tensorHom_comp_tensorHom,
        IsIso.inv_hom_id, IsIso.inv_hom_id, id_tensorHom_id, comp_id]
  refine ⟨hf, ?_⟩
  rw [face_run]
  change k ≫ U.map p = U.map (MarkedDG.strict _) ≫ inv (U.map w.comparisonMap)
  rw [← cancel_mono (U.map w.comparisonMap), assoc, ← U.map_comp, ← e.unmarkedDG,
    U.map_comp, ← assoc, left, id_comp, assoc, IsIso.inv_hom_id, comp_id]

variable {g g' : SlotCategories}

def GeneratingComparisons.coveredGenerators (u : GeneratingComparisons F g) (h : F.Segal) :
    CoveredGenerators (underlyingDiagram.obj F) g where
  S := u.S.layer h
  V i := (u.V i).layer h

lemma IntertwinesActions.compatible {u : GeneratingComparisons F g} {e : SlotOperations g}
    (hu : IntertwinesActions u e) (h : F.Segal) : (u.coveredGenerators h).Compatible e where
  vac := u.S.point h
  vacV i := (u.V i).point h
  stack := hu.stack.inducesMap h
  placement d := (hu.placement d).inducesMap h
  turn t := (hu.turn t).inducesMap h

open Charge.Collar Decomposition

def IntertwinesActions.action_on_vacuum {u : GeneratingComparisons F g} {e : SlotOperations g}
    (hu : IntertwinesActions u e) (h : F.Segal) {i} (d : IncidentSlots i)
      (f : g.slots ⥤ₕ g.vertices i)
    (hf : OperationCompatible u.S (u.V i) f.underlying.markedMap (VertexActions.total_insertIdentity
          (vertex i) d)) :
    CohomologyNatIso ((e.leg d).right (g.vertexVacuum i)) f :=
  (((hu.compatible h).placement d).right ((hu.compatible h).vacV i)).comparable
    (hf.inducesMap h) (VertexActions.right_merge ..)

end SlotAction

end

end OAI.Geometry.ExoticSphere

/-! Given raw `GeometricRealization` with `CompatibilityLaws` and raw `MarkedActions`, a
`SideAction` holds a `ActionLocalization` along with a matching `VacuumCharge`,
`DiagramLocalization`, and `LocalizedAction`. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000
set_option genInjectivity false

namespace SlotAction

open OAI.CategoryTheory.DG _root_.CategoryTheory SlotActions Decomposition Skein.EnhancedSewing
  Charge.Collar

attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh

variable {r : HeightSplitting} {P : SeamDecomposition r} {O : WestComplement P}
  {R : PhasedCategories}
variable {b : CylinderOps} {m : PlacementData AnnularWords.models P}
variable {X Y : SplitDiagram (TermContext Color) DGCat} {h : PhaseMode}
variable {k : GeometricRealization X R h (CollarSlots.chamber O)}

namespace CompatibilityLaws

theorem pulse (l : CompatibilityLaws k b m) : (GluingSquare.signedColor X).Segal := l.segal.pull _

def coveredGenerators (l : CompatibilityLaws k b m) :
    CoveredGenerators (underlyingDiagram.obj (GluingSquare.signedColor X))
      (geometricCategories R AnnularWords.models P h) :=
  k.generatingComparisons.coveredGenerators l.pulse

lemma compatible (l : CompatibilityLaws k b m) :
    l.coveredGenerators.Compatible (m.slotOperations R b h) :=
  l.intertwinesActions.compatible l.pulse

def seamActions (l : CompatibilityLaws k b m) : CompatibleActions (m.slotOperations R b h) :=
  l.compatible.seamActions

def placementOperationCompatible (l : CompatibilityLaws k b m) {i} (d : IncidentSlots i) :
    CategoryTheory.BigradedDG.Morita.BundledCategory.CohomologyNatIso
      (((m.slotOperations R b h).leg d).right emptyTangle) (m.unaryPlacementAction R h d) :=
  l.intertwinesActions.action_on_vacuum l.pulse d _ (l.touch d)

abbrev realization {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} (l : CompatibilityLaws k b m)
    (a : MarkedActions (m.slotOperations R b h))
    (f : ActionLocalization H a.pack) : GeometricActions H R b m h where
  markedActions := a
  actionLocalization := f
  legAtVacuumIso := l.placementOperationCompatible

end CompatibilityLaws

structure SideAction (H : CategoryTheory.BigradedDG.Morita.PerfectHulls)
    (l : CompatibilityLaws k b m) (a : MarkedActions (m.slotOperations R b h)) where
  vacuumCharge : VacuumCharge (GluingSquare.signedColor X) bandContext
  diagramLocalization : DiagramLocalization X vacuumCharge.denominators
  localizationData : ActionLocalization H a.pack
  localizedAction : LocalizedAction k vacuumCharge diagramLocalization.localizeVertices (l.realization a localizationData)

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}

abbrev SideAction.realization {l : CompatibilityLaws k b m} {a} (g : SideAction H l a) :
    GeometricActions H R b m h :=
  l.realization a g.localizationData

variable {k : GeometricRealization X R .lifted (CollarSlots.chamber O)}
variable {i : GeometricRealization Y R .bare (CollarSlots.chamber O)}
variable {l : CompatibilityLaws k b m} {u : CompatibilityLaws i b m}

variable {α : underlyingDiagram.obj (GluingSquare.signedColor X) ⟶ underlyingDiagram.obj
    (GluingSquare.signedColor Y)}
variable {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
    (AnnularWords.vacuumEnd AnnularWords.models R) ()}
variable {j : ForgetPhase R AnnularWords.models P}

def CompatibilityLaws.intertwines (along : l.coveredGenerators.Along u.coveredGenerators α j) :
    PreservesActions (m.slotOperations R b .lifted) (m.slotOperations R b .bare) j :=
  (along.intertwines l.compatible u.compatible).intertwines

variable {a : MarkedActions (m.slotOperations R b .lifted)}
  {a' : MarkedActions (m.slotOperations R b .bare)}

def SideAction.compareActions (g : SideAction H l a) (g' : SideAction H u a')
    (B : CategoryTheory.BigradedDG.Morita.FractionCalculus)
    (along : l.coveredGenerators.Along u.coveredGenerators α j)
    (matchup : a.gradedTensor.MapsUnitEnd a'.gradedTensor j.slots a.t a'.t)
    (sig : a.t.cls = pin.val) :
    PhasedActions H b pin m j where
  side
    | .lifted => g.realization
    | .bare => g'.realization
  localizationMap := along.endomorphismIso (p := a.pack) (q := a'.pack) B l.compatible u.compatible matchup g.localizationData g'.localizationData
  legs := g.realization.ports B
  mark_agrees := sig

end SlotAction

end

end OAI.Geometry.ExoticSphere
