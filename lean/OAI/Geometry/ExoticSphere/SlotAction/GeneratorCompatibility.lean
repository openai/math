import OAI.Geometry.ExoticSphere.CollarSlots.SlotAtlas
import OAI.Geometry.ExoticSphere.SlotAction.ChargeGenerators
import OAI.Geometry.ExoticSphere.SlotAction.GeometricRealization
import OAI.Geometry.ExoticSphere.SlotActions.GeometricActions

/-!
Elementary comparisons on the band and vertex generators lift through localization.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option maxHeartbeats 40000

namespace SlotAction

open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open SlotActions Skein.EnhancedSewing Decomposition Charge.Collar
open _root_.OAI.Geometry.ExoticSphere.SlotAction.Incidence Manifold.TorusGluing Manifold.Gluing

attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh CategoryTheory.BigradedDG.tensor

abbrev VertexDiagram := SplitDiagram (TermContext SignedColor) DGCat

variable {F G : VertexDiagram} {x y z : ContextPresentation SignedColor}
section
variable {A B C : DGCat} {a : A.Obj} {b : B.Obj} {c : C.Obj}

def PreservesVacuum {S T : MarkedDG} (vac : S.Obj) (f g : S ⟶ T) : Prop :=
  ∃ t, MarkedDG.Comparison f g t ∧ t vac = 1

structure SingletonComparison (F : VertexDiagram) (x : ContextPresentation SignedColor) (A : DGCat)
    (a : A.Obj) where
  comparisonMap : A.marked ⟶ (F.obj x.ctx).marked
  dk : MarkedDG.DKEquivalence comparisonMap
  vac : comparisonMap.obj a = F.distinguishedObj _

def OperationCompatible (u : SingletonComparison F x A a) (v : SingletonComparison F y B b)
    (p : A.marked ⟶ B.marked) {f : x.toInputs ⟶ y.toInputs} (hf : Inputs.Total f) : Prop :=
  PreservesVacuum a (u.comparisonMap ≫ MarkedDG.strict (F.totalMap x y hf)) (p ≫ v.comparisonMap)

def TensorCompatible (u : SingletonComparison F x A a) (v : SingletonComparison F y B b)
    (w : SingletonComparison F z C c)
    (p : (A.marked ⊗ B.marked) ⟶ C.marked)
    {f : (x.sum y).toInputs ⟶ z.toInputs} (hf : Inputs.Total f) : Prop :=
  ∃ i,
    i ≫ MarkedDG.strict (F.splitSum x y) = u.comparisonMap ⊗ₘ v.comparisonMap ∧
    i.obj (a, b) = F.distinguishedObj _ ∧
    PreservesVacuum (a, b) (i ≫ MarkedDG.strict (F.totalMap _ z hf)) (p ≫ w.comparisonMap)

structure GeneratingComparisons (F : VertexDiagram) (g : SlotCategories) where
  S : SingletonComparison F bandContext g.slots.dgCategory g.slotUnit
  V (i : Incidence.Seam) : SingletonComparison F (.atom (vertex i)) (g.vertices i).dgCategory (g.vertexVacuum i)

variable {g : SlotCategories}

structure IntertwinesActions (u : GeneratingComparisons F g) (e : SlotOperations g) : Prop where
  turn (t) : OperationCompatible u.S u.S (e.turn t).underlying.markedMap (VertexActions.total_step t)
  stack : TensorCompatible u.S u.S u.S e.tensor.underlying.markedMap VertexActions.total_stack
  placement {i} (d : IncidentSlots i) : TensorCompatible (u.V i) u.S (u.V i)
    (e.leg d).underlying.markedMap (VertexActions.total_merge (vertex i) d)

structure ComparisonLift (f : F ⟶ G) (u : SingletonComparison F x A a) (b : B.Obj)
    (i : A.marked ⟶ B.marked) where
  incl : B ⟶ G.obj x.ctx
  dk : DGCat.DKEquivalence incl
  vac : incl.obj b = G.distinguishedObj _
  align : i ≫ MarkedDG.strict incl = u.comparisonMap ≫ MarkedDG.strict (f.app x.ctx)

abbrev ComparisonLift.singletonComparison {f : F ⟶ G} {u : SingletonComparison F x A a} {i}
    (v : ComparisonLift f u b i) : SingletonComparison G x B b where
  comparisonMap := MarkedDG.strict v.incl
  dk := (MarkedDG.dk_strict _).mpr v.dk
  vac := v.vac

variable {g' : SlotCategories}

structure LiftedComparisons (f : F ⟶ G) (u : GeneratingComparisons F g) (j : ActionMap g g') where
  S : ComparisonLift (B := g'.slots.dgCategory) f u.S g'.slotUnit j.slots.underlying.markedMap
  V (i) : ComparisonLift (B := (g'.vertices i).dgCategory) f (u.V i) (g'.vertexVacuum i) (j.vertices i).underlying.markedMap

abbrev LiftedComparisons.localized {f : F ⟶ G} {u : GeneratingComparisons F g} {j : ActionMap g g'}
    (w : LiftedComparisons f u j) : GeneratingComparisons G g' :=
  ⟨w.S.singletonComparison, fun i => (w.V i).singletonComparison⟩

end

variable {r : HeightSplitting} {P : SeamDecomposition r} {O : WestComplement P}
  {R : PhasedCategories} {h : PhaseMode}
variable {X : SplitDiagram (TermContext Color) DGCat}

abbrev GeometricRealization.generatingComparisons (k : GeometricRealization X R h
      (CollarSlots.chamber O)) :
    GeneratingComparisons (GluingSquare.signedColor X) (geometricCategories R AnnularWords.models P
        h) where
  S := ⟨k.signedColor.k .band, k.signedColor.dk .band, k.signedColor.vac .band⟩
  V i := ⟨k.signedColor.k (vertex i), k.signedColor.dk (vertex i), k.signedColor.vac (vertex i)⟩

structure CompatibilityLaws (k : GeometricRealization X R h (CollarSlots.chamber O))
    (b : CylinderOps)
    (m : PlacementData AnnularWords.models P) : Prop where
  segal : X.Segal
  intertwinesActions : IntertwinesActions k.generatingComparisons (m.slotOperations R b h)
  touch {i} (d : IncidentSlots i) :
    k.signedColor.RepresentsAction .band (vertex i) (VertexActions.total_insertIdentity (vertex i) d) (m.split d).r

variable {b : CylinderOps} {m : PlacementData AnnularWords.models P}
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}

structure LocalizedAction (k : GeometricRealization X R h (CollarSlots.chamber O))
    (s : VacuumCharge (GluingSquare.signedColor X) bandContext)
    (f : GluingSquare.signedColor X ⟶ G)
    (a : GeometricActions H R b m h) where
  compatibilityLaws : CompatibilityLaws k b m
  power : s.LocalizationConditions
  cell : (BasedEnd₀.mk (A := a.raw.slots.dgCategory) _ a.raw.t).mapMarked k.generatingComparisons.S.comparisonMap = s.cell
  segal : G.Segal
  liftedComparisons : LiftedComparisons f k.generatingComparisons a.actionLocalization.localize
  localized : IntertwinesActions liftedComparisons.localized a.actionLocalization.localizedE

end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

namespace SlotAction
open OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

attribute [local irreducible] Cochain.coh OAI.CategoryTheory.BigradedDG.tensor Morita.QuasiFunctor.compose

section
variable {I : Type} {A B : Morita.IndexedCategory I} {X Y : MarkedDG}

lemma fill_strict (u : Morita.QuasiFunctor A B id)
    (p : A.indexed ⟶ X) (q : B.indexed ⟶ Y) (v : X ⟶ Y)
    (ff : MarkedDG.QuasiFullyFaithful v) (e : u.markedMap ≫ q = p ≫ v) :
    ∃ h : B.indexed ⟶ X, u.markedMap ≫ h = p ∧ h ≫ v = q := by
  obtain ⟨h, ho, hv⟩ := ff.lift_exists q p.obj
    (congrFun (congrArg (·.obj) e))
  exact ⟨h, ff.cancel (congrFun ho) (by rw [assoc, hv, e]), hv⟩

lemma fill_tone (a : I) (u : Morita.QuasiFunctor A B id)
    (p : A.indexed ⟶ X) (q : B.indexed ⟶ Y) (v : X ⟶ Y)
    (ff : MarkedDG.QuasiFullyFaithful v) (e : PreservesVacuum a (u.markedMap ≫ q) (p ≫ v)) :
    ∃ h : Morita.QuasiFunctor B X.dg p.obj, u.markedMap ≫ h.markedMap = p ∧
      PreservesVacuum a q (h.markedMap ≫ v) := by

  obtain ⟨t, tp, ta⟩ := e
  let q' := q.shift (p ≫ v).obj t tp.representsIso
  have tq : MarkedDG.Comparison q q' t := q.comparison_shift ..
  obtain ⟨h, hu, hv⟩ := fill_strict u p q' v ff ((tq.pre _).eq tp)
  obtain ⟨g, rfl⟩ : ∃ g : Morita.QuasiFunctor B X.dg p.obj, g.markedMap = h := by
    rw [← show h.obj = p.obj from congrArg (·.obj) hu]
    exact ⟨_, MarkedDG.rep_marked h⟩
  exact ⟨g, hu, by rw [hv]; exact ⟨t, tq, ta⟩⟩

end

lemma PreservesVacuum.post {X Y Z : MarkedDG} {a : X.Obj} {p q : X ⟶ Y}
    (e : PreservesVacuum a p q) (r : Y ⟶ Z) :
    PreservesVacuum a (p ≫ r) (q ≫ r) := by
  obtain ⟨t, tp, ta⟩ := e
  refine ⟨_, tp.post r, ?_⟩
  rw [ta, map_one]

variable {F G : VertexDiagram} {α : F ⟶ G} {x y z : ContextPresentation SignedColor}
variable {I J K : Type} {A A' : Morita.IndexedCategory I} {B B' : Morita.IndexedCategory J}
  {C C' : Morita.IndexedCategory K}
variable {a : I} {b : J} {c : K}
variable {u : SingletonComparison F x A.toCategory a} {v : SingletonComparison F y B.toCategory b}
  {w : SingletonComparison F z C.toCategory c}
variable {i : Morita.QuasiFunctor A A' id} {j : Morita.QuasiFunctor B B' id}
  {k : Morita.QuasiFunctor C C' id}

lemma fill_run (i : Morita.QuasiFunctor A A' id)
    (r : A.indexed ⟶ (F.obj x.ctx).marked)
    (s : A'.indexed ⟶ (G.obj x.ctx).marked)
    (align : i.markedMap ≫ s = r ≫ MarkedDG.strict (α.app x.ctx))
    (V : ComparisonLift (B := B'.toCategory) α v b j.markedMap)
    {f : x.toInputs ⟶ y.toInputs} {hf : Inputs.Total f} {φ} (p : Morita.QuasiFunctor A B φ)
    (e : PreservesVacuum a (r ≫ MarkedDG.strict (F.totalMap x y hf)) (p.markedMap ≫
          v.comparisonMap)) :
    ∃ q : Morita.QuasiFunctor A' B' φ, Nonempty ((i.compose q).MarkedIso (p.compose j)) ∧
      PreservesVacuum a (s ≫ MarkedDG.strict (G.totalMap x y hf)) (q.markedMap ≫
          V.singletonComparison.comparisonMap) := by
  have sq : PreservesVacuum a
      (i.markedMap ≫ s ≫ MarkedDG.strict (G.totalMap x y hf))
      ((p.markedMap ≫ j.markedMap) ≫ MarkedDG.strict V.incl) := by
    rw [← assoc i.markedMap, align, assoc p.markedMap, V.align, assoc,
      ← MarkedDG.strict_comp, ← α.natural_totalMap, MarkedDG.strict_comp,
      ← assoc, ← assoc p.markedMap]
    exact e.post _
  obtain ⟨q, qi, gl⟩ := fill_tone a i _ _ _ V.singletonComparison.dk.qff sq
  refine ⟨q, MarkedDG.marked_eq.mp ?_, gl⟩
  rw [MarkedDG.marked_comp, MarkedDG.marked_comp]
  exact qi

lemma OperationCompatible.comparison (U : ComparisonLift (B := A'.toCategory) α u a i.markedMap)
    (V : ComparisonLift (B := B'.toCategory) α v b j.markedMap)
    {f : x.toInputs ⟶ y.toInputs} {hf : Inputs.Total f} {φ} (p : Morita.QuasiFunctor A B φ)
    (e : OperationCompatible u v p.markedMap hf) :
    ∃ q : Morita.QuasiFunctor A' B' φ, Nonempty ((i.compose q).MarkedIso (p.compose j)) ∧
      OperationCompatible U.singletonComparison V.singletonComparison q.markedMap hf :=
  fill_run i _ _ U.align V p e

lemma fill_split (U : ComparisonLift (B := A'.toCategory) α u a i.markedMap)
    (V : ComparisonLift (B := B'.toCategory) α v b j.markedMap)
    (sg : G.Segal)
    (r : (A ⊠ B).indexed ⟶ (F.obj (x.sum y).ctx).marked)
    (hr : r ≫ MarkedDG.strict (F.splitSum x y) = u.comparisonMap ⊗ₘ v.comparisonMap) :
    ∃ s : (A' ⊠ B').indexed ⟶ (G.obj (x.sum y).ctx).marked,
      (i.tensor j).markedMap ≫ s = r ≫ MarkedDG.strict (α.app (x.sum y).ctx) ∧
      s ≫ MarkedDG.strict (G.splitSum x y) = U.singletonComparison.comparisonMap ⊗ₘ
        V.singletonComparison.comparisonMap := by
  have ff : MarkedDG.QuasiFullyFaithful (MarkedDG.strict (G.splitSum x y)) :=
    (DGCat.qff_iff_quasiFunctor _).mp (G.segal_splitSum sg x y).1
  refine fill_strict (i.tensor j) _ (MarkedDG.strict U.incl ⊗ₘ MarkedDG.strict V.incl) _ ff ?_
  rw [MarkedDG.marked_box, tensorHom_comp_tensorHom, U.align, V.align,
    ← tensorHom_comp_tensorHom, ← hr, assoc, assoc, ← MarkedDG.strict_tensor,
    ← MarkedDG.strict_comp, ← MarkedDG.strict_comp, α.splitSum]

lemma TensorCompatible.comparison (U : ComparisonLift (B := A'.toCategory) α u a i.markedMap)
    (V : ComparisonLift (B := B'.toCategory) α v b j.markedMap)
    (W : ComparisonLift (B := C'.toCategory) α w c k.markedMap)
    (sg : G.Segal)
    {f : (x.sum y).toInputs ⟶ z.toInputs} {hf : Inputs.Total f}
    {φ} (p : Morita.QuasiFunctor (A ⊠ B) C φ)
    (e : TensorCompatible u v w p.markedMap hf) :
    ∃ q : Morita.QuasiFunctor (A' ⊠ B') C' φ, Nonempty (((i.tensor j).compose q).MarkedIso
        (p.compose k)) ∧
      TensorCompatible U.singletonComparison V.singletonComparison W.singletonComparison q.markedMap
        hf := by
  obtain ⟨r, hr, rv, gl⟩ := e
  obtain ⟨s, align, hs⟩ := fill_split U V sg r hr
  obtain ⟨q, qi, gq⟩ := fill_run _ r s align W p gl
  refine ⟨q, qi, s, hs, ?_, gq⟩
  have hv : s.obj (a, b) = (α.app _).obj (r.obj (a, b)) :=
    congrArg (fun t => t.obj (a, b)) align
  rw [hv, rv, α.distinguishedObj_natural]

end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

attribute [local irreducible] Cochain.coh OAI.CategoryTheory.BigradedDG.tensor Morita.QuasiFunctor.mapCohomology

namespace CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor

variable {V S : BundledCategory}

lemma injectR_isomorphic (m : Bifunctor V S V) {u : S}
    (ρ : CohomologyNatIso (m.left u) V.identity) (q : DegreeZeroEnd S.underlying u) (i : V) :
    ((m.injectR ρ q).markedEnd i).Conjugate
      (((BasedEnd₀.one (A := V.dgCategory) i).pair (BasedEnd₀.mk (A := S.dgCategory) _ q) :
        BasedEnd₀ (V.tensorProduct S).dgCategory).mapMarked m.underlying.markedMap) := by
  apply BasedEnd₀.Conjugate.symm
  have k := m.injectR_square ρ q i
  rw [right_h] at k
  exact ⟨_, k⟩

lemma injectL_isomorphic (m : Bifunctor S V V) {u : S}
    (ρ : CohomologyNatIso (m.right u) V.identity) (q : DegreeZeroEnd S.underlying u) (i : V) :
    ((m.injectL ρ q).markedEnd i).Conjugate
      (((BasedEnd₀.mk (A := S.dgCategory) _ q).pair (BasedEnd₀.one (A := V.dgCategory) i) :
        BasedEnd₀ (S.tensorProduct V).dgCategory).mapMarked m.underlying.markedMap) := by
  apply BasedEnd₀.Conjugate.symm
  have k := m.injectL_square ρ q i
  rw [left_h] at k
  exact ⟨_, k⟩

end CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor

namespace Geometry.ExoticSphere.SlotAction

variable {F : VertexDiagram} {x y z : ContextPresentation SignedColor}

section
variable {A B C : DGCat} {a : A.Obj} {b : B.Obj} {c : C.Obj}
variable {u : SingletonComparison F x A a} {v : SingletonComparison F y B b}
  {w : SingletonComparison F z C c}

lemma TensorCompatible.conjugate_map_totalMap {p : (A ⊗ B).marked ⟶ C.marked}
    {f : (x.sum y).toInputs ⟶ z.toInputs} {hf : Inputs.Total f}
    (h : TensorCompatible u v w p hf) (ff : DGCat.QuasiFullyFaithful (F.splitSum x y))
    (d : BasedEnd₀ (A ⊗ B)) (e : BasedEnd₀ (F.obj (x.sum y).ctx))
    (k : (d.mapMarked (u.comparisonMap ⊗ₘ v.comparisonMap)).Conjugate (e.map (F.splitSum x y))) :
    ((d.mapMarked p).mapMarked w.comparisonMap).Conjugate (e.map (F.totalMap _ z hf)) := by
  obtain ⟨i, s, _, t, n, _⟩ := h
  have hm : (d.mapMarked i).Conjugate e := by
    apply BasedEnd₀.reflect_map ff
    unfold BasedEnd₀.map
    rw [← BasedEnd₀.mapMarked_comp, s]
    exact k
  have hn := BasedEnd₀.conjugate_of_comparison n d
  rw [BasedEnd₀.mapMarked_comp, BasedEnd₀.mapMarked_comp] at hn
  exact hn.symm.trans (hm.map (F.totalMap _ z hf))

end

open VertexActions

namespace VertexActions
open Inputs

lemma swap_stack :
    Inputs.swap band band ≫ stack = attachBand band () bandSlot false := by
  apply hom_ext
  rintro ⟨⟩
  apply VertexOperation.ext
  · rw [vertexInput_comp_attachBand, vertexInput_attachBand]
    rfl
  funext d
  rw [bandWord_comp_attachBand, bandWord_attachBand,
      ← term_comp_fst, ← term_comp_snd, swap_fst, swap_snd, term_fst, term_snd]
  by_cases h : d = 0
  · subst d; rw [ite_eq_left ⟨rfl, rfl⟩]; rfl
  have n : d ≠ bandSlot.val := h
  rw [ite_eq_right (fun k => n k.2), ite_eq_left n, VertexOperation.var_eq',
      VertexOperation.bandWord_var, ite_eq_right (fun k => h k.2)]

end VertexActions

lemma VacuumCharge.slotCharge_inner (s : VacuumCharge F bandContext) (i) :
    (s.slotCharge bandContext () false bandSlot).markedEnd i =
    ((s.liftCharge bandContext i).map
      (F.totalMap (bandContext.sum bandContext) (bandContext.sum bandContext) (Inputs.total_swap _ _))).map
        (F.totalMap _ bandContext total_stack) := by
  rw [VacuumCharge.slotCharge_markedEnd, ← BasedEnd₀.map_comp, F.totalMap_comp]
  exact s.transportCharge_congr _ _ _ _ _ swap_stack.symm

open SlotActions Charge.Collar Decomposition _root_.OAI.Geometry.ExoticSphere.SlotAction.Incidence

def GeneratingComparisons.vacuumCharge (p : SlotSystem)
    (u : GeneratingComparisons F p.toSlotCategories) (s : F.Segal) :
    VacuumCharge F bandContext :=
  ⟨s, u.S.vac ▸ u.S.comparisonMap.mapEnd₀ p.slotUnit p.t⟩

section
variable {p : SlotSystem} (u : GeneratingComparisons F p.toSlotCategories)

def PreservesCell (s : VacuumCharge F bandContext) : Prop :=
  (BasedEnd₀.mk (A := p.slots.dgCategory) _ p.t).mapMarked u.S.comparisonMap = s.cell

lemma GeneratingComparisons.cell_vacuumCharge (s : F.Segal) :
    PreservesCell (p := p) u (u.vacuumCharge p s) := by
  have e {i j} (h : i = j) (q : DGCat.End₀ (F.obj bandContext.ctx) i) :
      BasedEnd₀.mk (A:=F.obj bandContext.ctx) i q = BasedEnd₀.mk j (h ▸ q) := by cases h; rfl
  exact e u.S.vac _

end

section
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
variable {V S : Morita.BundledCategory} {c : SignedColor} {a : V} {b : S}
    {v : SingletonComparison F (.atom c) V.dgCategory a}
      {u : SingletonComparison F bandContext S.dgCategory b}

lemma TensorCompatible.injectR (s : VacuumCharge F bandContext)
    (m : Bifunctor V S V) (ρ : CohomologyNatIso (m.left b) V.identity)
      (q : Morita.DegreeZeroEnd S.underlying b)
    (ok : (BasedEnd₀.mk (A := S.dgCategory) b q).mapMarked u.comparisonMap = s.cell)
    (d : c.slots)
    (h : TensorCompatible v u v m.underlying.markedMap (total_merge c d)) (i : V) :
    ((m.injectR ρ q).markedEnd i).mapMarked v.comparisonMap =
      (s.slotCharge (.atom c) () true d).markedEnd (v.comparisonMap.obj i) := by
  refine (s.slotCharge (.atom c) () true d).markedEnd_eq (i := v.comparisonMap.obj i) ?_ rfl
  apply ((m.injectR_isomorphic ρ q i).mapMarked v.comparisonMap).trans
  rw [s.slotCharge_markedEnd]
  refine h.conjugate_map_totalMap (s.splitSum_ff _ _) _ (s.liftCharge (.atom c) (v.comparisonMap.obj i)) ?_
  rw [BasedEnd₀.pair_mapMarked, BasedEnd₀.mapMarked_one, ok, s.liftCharge_splitSum]
  exact .refl _

lemma TensorCompatible.injectL (s : VacuumCharge F bandContext)
    (m : Bifunctor S S S) (ρ : CohomologyNatIso (m.right b) S.identity)
      (q : Morita.DegreeZeroEnd S.underlying b)
    (ok : (BasedEnd₀.mk (A := S.dgCategory) b q).mapMarked u.comparisonMap = s.cell)
    (h : TensorCompatible u u u m.underlying.markedMap total_stack) (i : S) :
    ((m.injectL ρ q).markedEnd i).mapMarked u.comparisonMap =
      (s.slotCharge bandContext () false bandSlot).markedEnd (u.comparisonMap.obj i) := by
  refine (s.slotCharge bandContext () false bandSlot).markedEnd_eq (i := u.comparisonMap.obj i) ?_
    rfl
  apply ((m.injectL_isomorphic ρ q i).mapMarked u.comparisonMap).trans
  rw [s.slotCharge_inner]
  refine h.conjugate_map_totalMap (s.splitSum_ff _ _) _ _ ?_
  rw [BasedEnd₀.pair_mapMarked, BasedEnd₀.mapMarked_one, ok, ← BasedEnd₀.map_comp, F.swap_splitSum,
      BasedEnd₀.map_comp,
      s.liftCharge_splitSum, BasedEnd₀.pair_swap]
  exact .refl _

end

namespace IntertwinesActions

variable {p : SlotSystem} {u : GeneratingComparisons F p.toSlotCategories}
  {s : VacuumCharge F bandContext}
    (h : IntertwinesActions u p.toSlotOperations) (ok : PreservesCell (p := p) u s)

include h ok

lemma slotR (i : p.slots) :
    ((p.gradedTensor.rightActionOfUnitEnd p.t).markedEnd i).mapMarked u.S.comparisonMap =
      (s.slotCharge bandContext () true bandSlot).markedEnd (u.S.comparisonMap.obj i) :=
  TensorCompatible.injectR s p.tensor p.unitR p.t ok bandSlot h.stack i

lemma slotL (i : p.slots) :
    ((p.gradedTensor.leftActionOfUnitEnd p.t).markedEnd i).mapMarked u.S.comparisonMap =
      (s.slotCharge bandContext () false bandSlot).markedEnd (u.S.comparisonMap.obj i) :=
  TensorCompatible.injectL s p.tensor p.unitL p.t ok h.stack i

lemma vertexR {i} (d : IncidentSlots i) (a : p.vertices i) :
    (((p.action d).centralAction p.t).markedEnd a).mapMarked (u.V i).comparisonMap =
      (s.slotCharge (.atom (vertex i)) () true d).markedEnd ((u.V i).comparisonMap.obj a) :=
  TensorCompatible.injectR (v := u.V i) (u := u.S) (V := p.vertices i) (S := p.slots)
    (c := vertex i) s (p.leg d) (p.legUnit d) p.t ok d (h.placement d) a

lemma coil_vac :
    (s.slotCharge bandContext () true bandSlot).markedEnd (F.distinguishedObj _) = s.cell := by
  rw [← u.S.vac, ← slotR h ok]
  have k : (p.gradedTensor.rightActionOfUnitEnd p.t).markedEnd p.slotUnit = BasedEnd₀.mk _ p.t :=
    (BasedEnd₀.ext_mk _).mpr (p.gradedTensor.rightActionOfUnitEnd_unit _)
  rw [k]
  exact ok

lemma steady : s.TurnInvariant := by
  intro t
  obtain ⟨_, n, _⟩ := h.turn t
  let w := BasedEnd₀.mk (A := p.slots.dgCategory) _ p.t
  have k : (w.mapMarked (p.turn t).underlying.markedMap).Conjugate w :=
    p.turn_t t
  have i := BasedEnd₀.conjugate_of_comparison n w
  rw [BasedEnd₀.mapMarked_comp, BasedEnd₀.mapMarked_comp (A := p.slots.dgCategory)
      (B := p.slots.dgCategory) (p.turn t).underlying.markedMap u.S.comparisonMap] at i
  have l := i.trans (k.mapMarked u.S.comparisonMap)
  rw [show w.mapMarked u.S.comparisonMap = s.cell from ok] at l
  change (s.cell.map (F.totalMap bandContext bandContext (total_step t))).Conjugate s.cell at l
  refine Eq.trans ((s.slotCharge bandContext () true bandSlot).markedEnd_eq
      (i := F.distinguishedObj _) ?_ ?_)
    (coil_vac h ok)
  · rwa [coil_vac h ok]
  · exact F.map_distinguishedObj (bandContext.act bandContext (total_step t))

lemma thin_of_straight {i} (hi : p.gradedTensor.BalancedAt p.t i) :
    s.IndependentOfTurn bandContext (u.S.comparisonMap.obj i) := by
  have k :
      (p.gradedTensor.leftActionOfUnitEnd p.t).markedEnd i =
        (p.gradedTensor.rightActionOfUnitEnd p.t).markedEnd i :=
    (BasedEnd₀.ext_mk _).mpr hi
  have n := congrArg (BasedEnd₀.mapMarked u.S.comparisonMap) k
  rw [slotL h ok, slotR h ok] at n
  rintro ⟨⟩ r r' w
  obtain rfl : w = bandSlot := sub_band.elim _ _
  apply (BasedEnd₀.ext_mk _).mp
  cases r <;> cases r'
  · rfl
  · exact n
  · exact n.symm
  · rfl

end IntertwinesActions

def GeneratedByStraightObjects (p : SlotSystem) : Prop :=
  ∀ i, p.slots.BuiltFrom (p.gradedTensor.BalancedAt p.t) i

private lemma generated {S T : Morita.BundledCategory} (f : S.dgCategory.marked ⟶
      T.dgCategory.marked)
    (dk : MarkedDG.DKEquivalence f)
    {P : S → Prop} {Q : T → Prop}
    (gen : ∀ i, S.BuiltFrom P i)
    (map : ∀ ⦃i⦄, P i → Q (f.obj i))
    (b : T) : T.BuiltFrom Q b := by
  obtain ⟨i, _, p, _⟩ := dk.cover b
  exact ((gen i).map (T := T) ⟨f.obj, f.rep⟩ (fun _ h => Morita.BundledCategory.BuiltFrom.of
        (map h))).isomorphic ⟨p.symm⟩

lemma IntertwinesActions.spans {p : SlotSystem} {u : GeneratingComparisons F p.toSlotCategories}
    {s : VacuumCharge F bandContext}
    (h : IntertwinesActions u p.toSlotOperations) (ok : PreservesCell (p := p) u s)
    (fuel : GeneratedByStraightObjects p) :
    s.Generates bandContext :=
  generated (S := p.slots) (T := (F.obj bandContext.ctx).bundled)
    u.S.comparisonMap u.S.dk fuel (fun {_} => IntertwinesActions.thin_of_straight h ok)

namespace IntertwinesActions
variable {p : SlotSystem} {u : GeneratingComparisons F p.toSlotCategories}
  {s : VacuumCharge F bandContext}
    (h : IntertwinesActions u p.toSlotOperations) (ok : PreservesCell (p := p) u s)

include h ok

lemma slot_poly (f) (a) :
    ((p.slot f).markedEnd a).mapMarked u.S.comparisonMap =
      (s.polynomialMap bandContext () true (MvPolynomial.rename (fun _ => bandSlot) f)).markedEnd
        (u.S.comparisonMap.obj a) := by
  refine ((BasedEnd₀.algebraFamily_of_center (A := p.slots.dgCategory) p.slot a).mapMarked
      u.S.comparisonMap).ext
    ((s.polynomialMap_actionFamily bandContext () true _).rename (fun _ => bandSlot)) rfl ?_ f
  intro i
  rw [p.slot_X, MvPolynomial.rename_X, s.polynomialMap_X]
  exact slotR h ok a

lemma vertex_poly (i f a) :
    ((p.vertex i f).markedEnd a).mapMarked (u.V i).comparisonMap =
      (s.polynomialMap (.atom (vertex i)) () true f).markedEnd ((u.V i).comparisonMap.obj a) := by
  refine ((BasedEnd₀.algebraFamily_of_center (A := (p.vertices i).dgCategory)
        (p.vertex i) a).mapMarked (u.V i).comparisonMap).ext
    (s.polynomialMap_actionFamily (.atom (vertex i)) () true _) rfl ?_ f
  intro d
  rw [p.vertex_X, s.polynomialMap_X]
  exact vertexR h ok d a

end IntertwinesActions
end Geometry.ExoticSphere.SlotAction

end

end OAI
