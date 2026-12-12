import OAI.CategoryTheory.BigradedDG.CommonDenominators
import OAI.Geometry.ExoticSphere.Charge.ChargeBlocks
import OAI.Geometry.ExoticSphere.Jet.AxisExtension
import OAI.Geometry.ExoticSphere.Restoration.CableTrace
import OAI.Geometry.ExoticSphere.RestorationSquare.CentralParameters
import OAI.Geometry.ExoticSphere.RestorationSquare.SeamInvolution

/-!
Restoring the omitted factor identifies the two localization maps, the quadratic extension and its
involutions with the prescribed trace factors.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option maxHeartbeats 40000

namespace Restoration.Trace

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords Decomposition Charge.Collar Incidence
open Manifold.Gluing
open Holonomy CollarSlots
open JetBounds OmittedFactor
open OAI.Algebra.BigradedComplex.OrderedProduct MvPolynomial

variable {R : PhasedCategories} {b : CylinderOps} {D : ∀ h, AnnularModelAt R b models h}
variable {K : Skein.BallOperations} {Q : FilmEvaluation K R}
variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p} {W : SlotAtlas O}
variable {H : Morita.PerfectHulls} {h : TorusModel Q ⟨models, D⟩}
variable {i : Incidence.Seam}

section cost

variable {pin : Morita.DegreeZeroClass (vacuumEnd models R) ()}
variable {S : AnnularAction H b pin} (v : Vertex S p i)

lemma collar_eq (W : SlotAtlas O) (j : IncidentSlots i) :
    (v.lay j).rightEmbedding = W.halfCollarEmbedding j := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext ⟨z, w⟩
  obtain ⟨a, ea, x⟩ := W.placements_chamber j z w
  obtain ⟨c, ec, y⟩ := v.chart j z w
  obtain rfl : a = c := Subtype.ext (ea.trans ec.symm)
  exact (vertex p i).interiorInclusion_embedding.injective (y.trans x.symm)

/-- Before localization. -/
abbrev traceMap :
    Morita.PolynomialRing (IncidentSlots i) →ₐ[ℂ] VacuumEnd R .lifted (vertex p i) :=
  v.vertex.endEval emptyTangle

lemma traceMap_X (W : SlotAtlas O) (j : IncidentSlots i) :
    traceMap v (X j) = pushforward R .lifted torusModelCylinder (vertex p i) (W.halfCollarEmbedding j)
      pin.toEnd := by
  rw [← collar_eq v W j]
  exact v.degreeShift j

end cost

variable {d : PhaseErasure R}
variable (C : Skein.VacuumPlacement.AlgebraAction R .bare) (st : StretchInvariant W R)
  (τ : ErasureLaws Q d)
variable (P : SheetEvaluation Q D)

section cost

variable {S : AnnularAction H b h.pin} (v : Vertex S p i)
include τ

lemma erase_trace (W : SlotAtlas O) (j : IncidentSlots i) :
    erase d (vertex p i) (traceMap v (X j)) =
      (legCollars W i).legSheet Q false j * (legCollars W i).legSheet Q true j := by
  have eq : erase d torusModelCylinder h.pin.toEnd =
      sheet Q false * sheet Q true := erase_twin τ h.oppositeSheets true
  rw [traceMap_X v W, τ.pushforward, eq, map_mul]
  rfl

include C st

lemma erase_trace_product :
    erase d (vertex p i) (traceMap v (∏ j, X j)) =
      sheetProduct W Q i false * sheetProduct W Q i true := by
  have e : (∏ j, X j) =
      (word Finset.univ.toList X : Morita.PolynomialRing (IncidentSlots i)) := by
    classical
    simp [word]
  rw [e, word_map, word_map, sheetProduct, sheetProduct,
    ← word_mul _ _ _ (fun j _ => (st.compression_eq_id i).central C Q false j _)]
  exact word_congr _ (fun j _ => erase_trace τ v W j)

include P

lemma vertexTrace_square (T : VertexCharge.SeamModel p i)
    {a : VacuumCobordism K .lifted r.Y.withoutBoundary} (s : VertexSheets W i a) :
    (s.vertexTrace Q)^2 = traceMap v (∏ j, X j) := by
  apply τ.injective T.vent
  rw [sq, map_mul, s.erased C st τ, erase_trace_product C st τ,
      sheetProduct_eq C st P.sheets P.chart_decomposable T]

end cost

/-! ## Localize -/

abbrev localizeVertex {pin : Morita.DegreeZeroClass (vacuumEnd models R) ()}
    {S : AnnularAction H b pin} (v : Vertex S p i) :
    VacuumEnd R .lifted (vertex p i) →ₐ[ℂ] Morita.AlgebraCohomology v.algebra :=
  (v.vertex.endMap emptyTangle).ring

lemma pants (i : Incidence.Seam) (hi : i.val < 6) : VertexCharge.cable i = false := by
  fin_cases i <;> (first | decide | simp at hi)

abbrev floor (T : VertexCharge.SeamModel p i) (hi : i.val < 6) :=
  (PantsChart.product T (pants i hi)).floor

def ReadsAfterErasure (d : PhaseErasure R) (P : SheetEvaluation Q D) : Prop :=
  ∀ (n : ProductChart), n.Decomposable →
  ∀ (x : VacuumEnd R .lifted n.cylinder), Morita.Homogeneous 0 x.val →
  ∀ u, Reads (P.holonomyReader .bare) n (erase d n.cylinder x) u →
    Reads (P.holonomyReader .lifted) n x u

section
include C st τ

lemma reads_vertexTrace (ech : ReadsAfterErasure d P)
    (T : VertexCharge.SeamModel p i) (hi : i.val < 6)
    {a : VacuumCobordism K .lifted r.Y.withoutBoundary} (s : VertexSheets W i a) :
    Reads (P.holonomyReader .lifted) (floor T hi) (s.vertexTrace Q) pantsTrace := by
  refine ech (floor T hi) (PantsChart.chart_decomposable _) (s.vertexTrace Q) (s.vertexTrace_gr C st τ T.vent)
    pantsTrace ?_
  erw [s.erased C st τ]
  exact reads_sheetProduct C st P.sheets P.chart_decomposable T (pants i hi) true

end

/-- Comparison to the localized pants chart. -/
def TraceLifts {pin : Morita.DegreeZeroClass (vacuumEnd models R) ()} {F : CollarData H b pin p}
    {r' : SlotEstimate F.annular.algebra} {l : Morita.JetLocalizations}
    (P : SheetEvaluation Q D) (T : ∀ i, VertexCharge.SeamModel p i)
    (g : VertexCharts F r' l) : Prop :=
  ∀ i hi, ∃ x, localizeVertex (F.v i) x = (g i hi).rootAction ∧
    Reads (P.holonomyReader .lifted) (floor (T i) hi) x pantsTrace

/-! ## Compare with actual traces in Y -/

attribute [local irreducible] Morita.QuasiFunctor.compose

variable {a : Detection.TraceMovies K (s := r.positiveBoundary) emptyTangle} {w : Detection.SlotWindows models p a}
variable {F : CollarData H b h.pin p} (N : OmissionDiagram F O w.window)

lemma embed_eq (W : SlotAtlas O) (i : Incidence.Seam) :
    N.embed i = W.vertexEmb true i trivial :=
  Manifold.Collars.OrientedEmbedding.ext_fun ((N.atVertex i).trans (W.vertex_full i).symm)

lemma localization_commutes (W : SlotAtlas O) (i : Incidence.Seam)
    (x : VacuumEnd R .lifted (vertex p i)) :
    (N.full.v i trivial).ring (localizeVertex (F.v i) x) =
      N.full.localization.ring
        (pushforward R .lifted (vertex p i) r.Y.withoutBoundary (W.vertexEmb true i trivial)
            x) := by
  rw [← embed_eq N W]
  have e := (N.commutesVertex i).some.map (i := ()) (i' := ()) x.val
  rw [Morita.QuasiFunctor.compose_h, Morita.QuasiFunctor.compose_h] at e
  exact e

include st in
lemma seam (s : VertexSheets W i (a.seam i).movie) :
    ((localizedTraces N (a.traces Q)).seam i).toEnd =
      (N.full.v i trivial).ring (localizeVertex (F.v i) (s.vertexTrace Q)) := by
  rw [localization_commutes N W i, s.placed st]
  rfl

lemma slot (j : Slot) :
    ((localizedTraces N (a.traces Q)).slot j).toEnd = N.full.localizedEvaluation (X j) := by
  have v : N.full.rawEvaluation (X j) = evaluation Q (a.slot j).movie :=
    (N.full.weight j).trans (w.evaluate (D := ⟨models, D⟩) h j)
  change N.full.localization.ring (evaluation Q (a.slot j).movie) = _
  rw [← v]
  rfl

variable {r' : SlotEstimate F.annular.algebra} {l : Morita.JetLocalizations}
  {g : VertexCharts F r' l}

def traceFactorization (T : ∀ i, VertexCharge.SeamModel p i)
    (s : ∀ i, VertexSheets W i (a.seam i).movie)
    (C : Skein.VacuumPlacement.AlgebraAction R .bare) (st : StretchInvariant W R)
      (τ : ErasureLaws Q d)
    (P : SheetEvaluation Q D) (ech : ReadsAfterErasure d P) (hLifts : TraceLifts P T g) :
    TraceCompatibility g N (a.traces Q) where
  mark i :=
    ⟨(localizeVertex (F.v i) ((s i).vertexTrace Q)).val,
      ((F.v i).vertex.endMap emptyTangle).mapCohomology.map_degree ((s i).vertexTrace_gr C st τ (T i).vent)⟩
  square i := by
    change (localizeVertex (F.v i) ((s i).vertexTrace Q))^2 = _
    rw [← map_pow, vertexTrace_square C st τ P (F.v i) (T i) (s i)]
    rfl
  central i := Morita.CentralFractions.central ((F.v i).vertex.endMap_isLocalization emptyTangle)
    ((s i).vertexTrace_central C st τ (T i).vent)
  across i hi := by
    obtain ⟨x, e, w⟩ := hLifts i hi
    obtain rfl : x = (s i).vertexTrace Q :=
      Reads.unique (F := floor (T i) hi) (PantsChart.chart_decomposable _) w
      (reads_vertexTrace C st τ P ech (T i) hi (s i))
    exact e.symm
  atSeam i := seam st N (s i)
  atSlot := slot N

end Restoration.Trace

namespace Restoration.Trace

open _root_.CategoryTheory SlotAction CollarSlots Decomposition Skein.EnhancedSewing
open Incidence

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p} {W : SlotAtlas O}

section Plays
variable {S : Skein.SpatialAlgebra.PhasePair} {R : S.Reflection}
  (M : Skein.Collar.EquivariantModel R) (h : PhaseMode)
open OAI.CategoryTheory.DG

include M

open SlotAction.ContextPresentation in
lemma Pushforward.eq {a b : Color} {f : (atom a).toInputs ⟶ (atom b).toInputs}
    (hf : Inputs.Total f)
    {e e' : Manifold.Collars.OrientedEmbedding (chamberSpace O a) (chamberSpace O b)}
    (p : W.Realized (atom a) b f (fun _ => e))
    (q : W.Realized (atom a) b f (fun _ => e')) :
    pushforward R.diskAction h (chamber O a) (chamber O b) e = pushforward R.diskAction h
      (chamber O a) (chamber O b) e' :=
  let r := (M.restrictedDiagram W h).contextPoints
  let e₁ := (M.realizesUnary (h := h) hf p).denote r
  let e₂ := (M.realizesUnary (h := h) hf q).denote r
  congrArg CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.algebraMap
    (Eq.trans e₁ (Eq.symm e₂))

end Plays

open SlotAction.GluingSquare

lemma realizes_expandedVertex (W : SlotAtlas O) (i : live true) :
    W.Realized (GluingSquare.atom (SlotAction.vertex i)) (.ambient true) (vertexInclusion true i)
      (fun _ => expandedVertex W i) := by
  refine ⟨fun _ => (vertexStretch i).heightMap, ?_, ?_⟩
  · intro j r t h
    rw [slotWord_vertexInclusion] at h
    split at h
    · obtain rfl := (Prod.mk.inj (List.mem_singleton.mp h)).2
      exact W.stretch_realizesSlot (vertexStretch i) ‹Incidence.Incident i r›
    · cases h
  intro r
  rw [slotWord_vertexInclusion]; split <;> simp

lemma realizes_stretch (W : SlotAtlas O) (i : Incidence.Seam)
    (b : Reparametrization (.vertex i) (.vertex i)) :
    W.Realized (ContextPresentation.atom (.vertex i)) (.vertex i) (𝟙 _) (fun _ => W.stretch b) := by
  change W.OrderedPlacements (SlotOperation.var (fun _ : Unit => .vertex i) ()) _
  refine ⟨fun _ => b.heightMap, ?_, ?_⟩
  · intro j s t h
    have hs := (SlotOperation.var (fun _ : Unit => .vertex i) ()).dest h
    have hh := h
    rw [SlotOperation.slotWord_var, ite_eq_left hs, List.mem_singleton, Prod.mk.injEq] at hh
    obtain rfl := hh.2
    exact W.stretch_realizesSlot b hs
  intro s
  rw [SlotOperation.slotWord_var]
  split <;> simp

open OAI.CategoryTheory.DG in
theorem stretchInvariant {S : Skein.SpatialAlgebra.PhasePair} {R : S.Reflection}
    (M : Skein.Collar.EquivariantModel R) (W : SlotAtlas O)
    (C : Skein.VacuumPlacement.AlgebraAction R.diskAction .bare) :
    StretchInvariant W R.diskAction where
  compression_eq_id i j x := by
    have h :
        W.Realized (ContextPresentation.atom (.vertex i)) (.vertex i) (𝟙 _) (fun _ => .refl _) :=
      W.orderedPlacements_var (fun _ : Unit => .vertex i) () (fun _ => rfl)
    exact (DFunLike.congr_fun
      (Pushforward.eq M .bare (W := W) (a := .vertex i) (b := .vertex i) (Inputs.Total.id _)
        (e := W.stretch (Leg.clasp j)) (e' := .refl _)
        (realizes_stretch W i (Leg.clasp j)) h)
      x).trans (pushforward_refl C _)
  expansion_eq i :=
    let v : SlotAction.live true := ⟨i, trivial⟩
    Pushforward.eq M .lifted (W := W) (a := .vertex i) (b := .ambient true) (total_vertexInclusion true v)
      (e := expandedVertex W i) (e' := W.vertexEmb true i trivial)
      (realizes_expandedVertex W v) (W.realized_pier true v)

end Restoration.Trace

end

end OAI.Geometry.ExoticSphere

/-! We apply `Trace.traceFactorization` to our concrete data. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

namespace Restoration
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Incidence Decomposition Skein.EnhancedSewing AnnularWords

namespace Trace

section
variable (W : CollarSlots.SlotAtlas Seams.westComplement)

lemma slot_site (s : Slot) :
    W.slotEmb true s = Annulus.TorusCharts.site models s := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext ⟨z, w⟩
  exact W.slot_full s z w

lemma vertexSheets (i : Incidence.Seam) :
    VertexSheets W i (Excision.boundaryLabels.seam i).movie where
  captured_of_contains e h := Annulus.TorusCharts.captured (.seam i) e h
  support y t := by
    have bump (d : IncidentSlots i) (z) :
        (W.slotEmb true d).f (z, patchHeight (incidentEnd d).high) =
          Annulus.TorusCharts.sheetPoint (incidentEnd d) z := by
      rw [slot_site]
      rfl
    refine (Annulus.TorusCharts.sheet (.seam i) y t).trans ?_
    constructor
    · rintro ⟨eq, a, h, z, hz⟩
      obtain ⟨d, rfl⟩ := exists_incidentEnd (show a.seam = i from h)
      exact ⟨eq, d, z, (bump d z).trans hz⟩
    · rintro ⟨eq, d, z, hz⟩
      exact ⟨eq, incidentEnd d, incidentEnd_seam d, z, (bump d z).symm.trans hz⟩
  jet d z v := by
    rw [slot_site]
    have h := Annulus.TorusCharts.frame (.seam i) models (incidentEnd d) (incidentEnd_seam d) z v
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

end

lemma reads_after_erasure :
    ReadsAfterErasure Excision.Chamber.reflection.forgetfulTransport
      Annulus.Holonomy.sheetEvaluation := by
  intro F s x hx f h
  exact ⟨hx, fun ρ => (Annulus.Holonomy.comparisonData.compatibleReaders.erase s ρ _ hx).symm.trans
      (h.2 ρ)⟩

lemma trace_lifts :
    TraceLifts Annulus.Holonomy.sheetEvaluation Jet.Slots.legCharts.part Jet.vertexLocalization := by
  intro i hi
  have h := Jet.Slots.incidenceComparison.trace i hi
  rw [Jet.Slots.filteredComparison.classicalComparison_run, Jet.Slots.faithful.2 i hi] at h
  refine ⟨_, h, ?_⟩
  exact without_expected_type Holonomy.FilteredCharts.Realization.ReadsVacuum.read_b
    (Q := Jet.Integration.transverseComparison.realization) (r := Annulus.Holonomy.sheetEvaluation.holonomyReader .lifted) Jet.Integration.transverseComparison.reads_holonomy
    (Jet.Slots.legCharts.regularAtlas (.vertex i hi)) (Jet.Slots.legCharts.rotationAction (.vertex i hi))

end Trace

def traceFactors :
    OmittedFactor.TraceCompatibility Jet.vertexLocalization Charge.chargeSewing
      (Excision.boundaryLabels.traces Excision.cylinderAction.eval_phasedFilm) :=
  Trace.traceFactorization (a := Excision.boundaryLabels) (w := Annulus.TorusCharts.charts models)
    (h := Annulus.annularHolonomy)
    Charge.chargeSewing Jet.Slots.legCharts.part
      (Trace.vertexSheets Seams.Sewing.restrictedDecomposition)
    (Excision.Phase.algebraAction .bare)
    (Trace.stretchInvariant Excision.Chamber.enhancedModel Seams.Sewing.restrictedDecomposition
        (Excision.Phase.algebraAction .bare))
    (Trace.erasureLaws Excision.cylinderAction (d := Excision.Chamber.reflection.forgetfulTransport) (by intro s _ _ x; exact Excision.Chamber.reflection.forgetfulTransport_drop_h s x))
    Annulus.Holonomy.sheetEvaluation Trace.reads_after_erasure Trace.trace_lifts

end Restoration

end

end OAI.Geometry.ExoticSphere

/-! Reach both final localizations. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Restoration
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords

namespace Denominators

theorem compatible_localizations : RestorationSquare.JointConditions Charge.chargeSewing :=
  let winds :=
    (HorizontalDescent.horizontalComparison Jet.Slots.incidenceComparison.pair
        moduleLocalization).compatibleLegs
    Charge.Sewing.baseChange Charge.Vacuum.vacuum_blocks.bc
  { centralParameters := RestorationSquare.centralParameters_of_genericLocalization Charge.Localization.sewingAction
    east := winds.1
    west := winds.2
    inc_rawEval := Charge.Sewing.localizedSewing.sewingDiagram.edict Charge.Sewing.localizedSewing.action }

end Denominators

def finalLocalizations : OmittedFactor.RestorationSquare Charge.chargeSewing Jet.slotComparison.slotEstimate.first :=
  Denominators.compatible_localizations.restorationSquare moduleLocalization
    base_change_of_common_denominators Jet.slotComparison.slotEstimate

end Restoration

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Restoration
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords

namespace Square

def crossing :
    RestorationSquare.RestorationDiagram Charge.chargeSewing Jet.axisExtension Jet.bridgeMaps :=
  Jet.AxisExtension.horizontalInduction.restorationDiagram Charge.Sewing.baseChange
    Charge.Vacuum.vacuum_blocks.bc

def markedSquare : RestorationSquare.CompatibleMarkings finalLocalizations crossing :=
  Denominators.compatible_localizations.compatibleMarkings moduleLocalization
    base_change_of_common_denominators Jet.axisExtension Jet.bridgeMaps finalLocalizations crossing
    Jet.slotComparison.slotEstimate_mark

end Square

def restorationSquare : OmittedFactor.RestrictionSquare finalLocalizations.restore :=
  Square.markedSquare.restrictionSquare

end Restoration

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Restoration
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords

theorem restorationSquare_omitted :
    OmittedFactor.OmittedBaseChange Jet.axisExtension restorationSquare :=
  Square.markedSquare.baseChange_omitted

end Restoration

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Restoration
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords

theorem restorationSquare_full :
    OmittedFactor.FullBaseChange Jet.axisExtension Jet.bridgeMaps restorationSquare :=
  Square.markedSquare.baseChange_full

end Restoration

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Restoration
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords

def quadraticExtension :
    OmittedFactor.QuadraticBaseChange (Jet.vertexComparison.chart 3 (by decide)).parameterMap
      (Jet.vertexComparison.chart 3 (by decide)).root restorationSquare.adjoinFactor :=
  Square.markedSquare.quadraticBaseChange

end Restoration

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Restoration
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords

def positiveInvolutions :
    OmittedFactor.TraceInvolution restorationSquare quadraticExtension
      (finalLocalizations.traces (Excision.boundaryLabels.traces
          Excision.cylinderAction.eval_phasedFilm)) :=
  Square.markedSquare.compatible traceFactors

end Restoration

end

end OAI.Geometry.ExoticSphere
