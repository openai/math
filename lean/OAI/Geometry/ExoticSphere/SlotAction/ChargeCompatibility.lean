import OAI.CategoryTheory.DG.DerivedBimodule.Localization
import OAI.Geometry.ExoticSphere.SlotAction.AmbientIdentification
import OAI.Geometry.ExoticSphere.SlotAction.BaseChange
import OAI.Geometry.ExoticSphere.SlotAction.TensorComparison
import OAI.Geometry.ExoticSphere.SlotAction.VacuumCompatibility

/-!
Charge evaluation and base change through the gluing square agree after localization.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000

namespace SlotAction

open _root_.OAI.Geometry.ExoticSphere.Incidence OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG hiding HasSlots.Slot live
open _root_.CategoryTheory Category
open Skein.EnhancedSewing Sweep Decomposition Charge.Collar BigradedTrace GluingSquare
open Charge.ExteriorAction
open OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

variable {r : HeightSplitting} {P : SeamDecomposition r} {O : WestComplement P}
  {R : PhasedCategories}
  {X : SplitDiagram (TermContext Color) DGCat} {S : GluingSquare.Denominators X}

structure ChargeComparison (k : GeometricRealization X R .lifted (CollarSlots.chamber O))
    (pin : Morita.DegreeZeroClass (AnnularWords.vacuumEnd AnnularWords.models R) ())
      (p : DiagramLocalization X S) where
  vertexParameters : Morita.PolynomialRing Port →ₐ[ℂ] Morita.AlgebraCohomology ((vertexDiagram X.contextPoints.endAlgebra true).obj 0)
  slotParameters : Morita.PolynomialRing Slot →ₐ[ℂ] Morita.AlgebraCohomology ((slotDiagram X.contextPoints.endAlgebra true).obj 1)
  placement (e : Port) : ∃ a,
    (DerivedBimodule.quasiFunctorClass (ho (toVertices X.contextPoints.endAlgebra true))).algebraMap a = vertexParameters (MvPolynomial.X e) ∧
    (DerivedBimodule.quasiFunctorClass (ho (toSlots X.contextPoints.endAlgebra true))).algebraMap a = slotParameters (MvPolynomial.X e.2.val)
  pins (s : Slot) :
    (DerivedBimodule.quasiFunctorClass (k.slotLabel s)).onCohomology pin.val = (slotParameters (MvPolynomial.X s)).val
  northBC : DerivedBimodule.TwoSidedBaseChange (ArrowDiagram.comm (fromSlotDiagram true p.localizeVacuum))
  loc : RestorationSquare.Localizes (DerivedBimodule.quasiFunctorClass (ho (p.localizeVacuum.app (Vertices' true).ctx))) (vertexParameters '' denominatorsL)

private lemma algebraMap_eq_of_commSquare {α β γ δ : Morita.DGAlgebra} {f : DerivedHom α β} {g : DerivedHom α γ}
    {u : DerivedHom β δ} {v : DerivedHom γ δ} (comm : f ≫ u = g ≫ v)
    {a t} (h : (DerivedBimodule.quasiFunctorClass g).algebraMap a = t) :
    (DerivedBimodule.quasiFunctorClass u).algebraMap
      ((DerivedBimodule.quasiFunctorClass f).algebraMap a) =
      (DerivedBimodule.quasiFunctorClass v).algebraMap t := by
  rw [← comp_algebraMap, ← DerivedBimodule.quasiFunctorClass_comp, comm,
      DerivedBimodule.quasiFunctorClass_comp, comp_algebraMap, h]

variable {k : GeometricRealization X R .lifted (CollarSlots.chamber O)}
  {pin : Morita.DegreeZeroClass (AnnularWords.vacuumEnd AnnularWords.models R) ()}
  {p : DiagramLocalization X S}
  {d : BoundaryMap R r} {v : SlotEmbedding AnnularWords.models P}

attribute [local irreducible] DerivedBimodule.quasiFunctorClass Morita.AlgebraMorphismClass.comp DerivedBimodule.ArrowBaseChange

namespace VacuumCompatibility

variable (a : VacuumCompatibility k v d)

private lemma west_eq :
    hoEval 0 a.route.left.hom ≫ hoEval 0 d.map =
    ho (toVertices X.contextPoints.endAlgebra true) ≫ hoEval 0 a.route.right.hom := by
  rw [← HoAction.comp, ← a.route.comm, HoAction.comp, hoEval_ho]
  rfl

private lemma east_eq :
    hoEval 1 a.route.left.hom ≫ hoEval 1 d.map =
    ho (fromSlots X.contextPoints.endAlgebra true) ≫ hoEval 1 a.route.right.hom := by
  rw [← HoAction.comp, ← a.route.comm, HoAction.comp, hoEval_ho]
  rfl

private lemma north_eq :
    hoEval 0 a.route.left.hom ≫ ho d.north.run =
    ho (toSlots X.contextPoints.endAlgebra true) ≫ hoEval 1 a.route.left.hom :=
  (ArrowDiagram.commHo _).symm

private def vertexIsoInv (p : DiagramLocalization X S) :
    DerivedHom d.south (vertexDiagram p.V.contextPoints.endAlgebra true) :=
  a.route.right.inv ≫ ho (fromVertexDiagram true p.localizeVacuum)

private lemma vertexIsoInv_preserves (i) :
    hoEval i a.route.right.hom ≫ hoEval i (a.vertexIsoInv p) =
      ho ((fromVertexDiagram true p.localizeVacuum).app i) := by
  rw [← HoAction.comp, vertexIsoInv, Iso.hom_inv_id_assoc, hoEval_ho]

private lemma bc [DerivedBimodule.HasCofModel Morita.DGAlgebra] (t : ChargeComparison k pin p)
    (wet : DerivedBimodule.TwoSidedBaseChange (GluingSquare.square p.V.contextPoints.endAlgebra
          true)) :
    DerivedBimodule.ArrowBaseChange (d.map ≫ a.vertexIsoInv p) := by
  have e : d.map ≫ a.route.right.inv =
      a.route.left.inv ≫ ho (gluingMap X.contextPoints.endAlgebra true) := a.route.symm.comm
  rw [vertexIsoInv, ← _root_.CategoryTheory.Category.assoc, e, _root_.CategoryTheory.Category.assoc,
      ← ho_comp, fromComm, ho_comp]
  exact DerivedBimodule.ArrowBaseChange.comp (DerivedBimodule.ArrowBaseChange.iso _)
    (DerivedBimodule.ArrowBaseChange.comp ((DerivedBimodule.arrowBaseChange_ho_iff _).mpr t.northBC)
    ((DerivedBimodule.arrowBaseChange_ho_iff (gluingMap p.V.contextPoints.endAlgebra true)).mpr wet))

variable {W : SlotGeometry O}

private lemma rootAux (reg : RealizesPlacements k W) (s : Slot) :
    DerivedBimodule.quasiFunctorClass (k.slotLabel s ≫
        ho (fromSlots X.contextPoints.endAlgebra true)) =
    rawSlot R (W.site true) s ≫ₜ DerivedBimodule.quasiFunctorClass k.ambientIdentification := by
  rw [GeometricRealization.slotLabel, _root_.CategoryTheory.Category.assoc, ← ho_comp]
  have h :
      bandMap X.contextPoints.endAlgebra s ≫ fromSlots X.contextPoints.endAlgebra true =
        runBandInclusion X.contextPoints.endAlgebra true s :=
    (bandInclusion_signedColor _ _ _).symm
  rw [h]
  exact (reg.joint true s).inducedEndIso_commutes X.contextPoints

include a in
private lemma root (reg : RealizesPlacements k W) (s : Slot) :
    d.slotRaw v s ≫ₜ d.fromT = rawSlot R (W.site true) s ≫ₜ d.viaZ := by
  rw [← a.slot, ← a.ambient, BoundaryMap.fromT, ← DerivedBimodule.quasiFunctorClass_comp,
      _root_.CategoryTheory.Category.assoc, a.east_eq,
     ← _root_.CategoryTheory.Category.assoc, DerivedBimodule.quasiFunctorClass_comp, rootAux reg, Morita.AlgebraMorphismClass.assoc, ← DerivedBimodule.quasiFunctorClass_comp]

variable (t : ChargeComparison k pin p)

private abbrev vertexParameters :=
  (DerivedBimodule.quasiFunctorClass (hoEval 0 a.route.right.hom)).algebraMap.comp
    t.vertexParameters

private abbrev slotParameters :=
  (DerivedBimodule.quasiFunctorClass (hoEval 1 a.route.left.hom)).algebraMap.comp t.slotParameters

private lemma pins (s : Slot) :
    (d.slotRaw v s).onCohomology pin.val = (a.slotParameters t (MvPolynomial.X s)).val := by
  rw [slotParameters, AlgHom.comp_apply, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.algebraMap_cls, ← a.slot,
      DerivedBimodule.quasiFunctorClass_comp, comp_onCohomology, t.pins]

private lemma puddle_eq {A : Morita.DGAlgebra}
    (f : Morita.PolynomialRing Port →ₐ[ℂ] Morita.AlgebraCohomology A) :
    Morita.generatedFamilies (f '' denominatorsL) = Morita.constantFamilies
      (f '' denominatorsL) := by
  unfold Morita.generatedFamilies denominatorsL
  congr 1
  suffices ∀ D :
      Submonoid (Morita.PolynomialRing Port),
        ↑(Submonoid.closure (f '' (D : Set (Morita.PolynomialRing Port)))) =
        f '' (D : Set (Morita.PolynomialRing Port)) from this _
  intro D
  change (↑(Submonoid.closure (D.map f : Set (Morita.AlgebraCohomology A))) :
      Set (Morita.AlgebraCohomology A)) = _
  rw [Submonoid.closure_eq]
  rfl

private lemma loc (fr : Morita.FractionCalculus) :
    Morita.IsLocalization (Morita.constantFamilies (a.vertexParameters t '' denominatorsL))
      (DerivedBimodule.representative (hoEval 0 (a.vertexIsoInv p))) := by
  let e :
      DerivedBimodule.ArrowIso (ho ((fromVertexDiagram true p.localizeVacuum).app 0))
        (hoEval 0 (a.vertexIsoInv p)) := {
      left := asIso (hoEval 0 a.route.right.hom)
      right := .refl _
      comm := by rw [Iso.refl_hom,_root_.CategoryTheory.Category.comp_id]; exact (a.vertexIsoInv_preserves 0).symm }
  have l := e.localizesEnd fr t.loc
  rw [Set.image_image] at l
  rw [← puddle_eq]
  exact l.loc

variable {H : Morita.PerfectHulls} {rail : CylinderOps} {F : CollarData H rail pin P}
    {q : LocalizedAmbient F W}
    (lab : AmbientIdentification k p q)

private lemma compat :
    d.viaZ ≫ₜ DerivedBimodule.quasiFunctorClass (hoEval 1 (a.vertexIsoInv p)) =
    (q.localizeAmbient true).algebraClass ≫ₜ DerivedBimodule.quasiFunctorClass
      (lab.ambientMap true) := by
  rw [← a.ambient, ← DerivedBimodule.quasiFunctorClass_comp, _root_.CategoryTheory.Category.assoc,
      a.vertexIsoInv_preserves]
  exact lab.rinse true

def baseChangeLift [DerivedBimodule.HasCofModel Morita.DGAlgebra] (fr : Morita.FractionCalculus)
    (reg : RealizesPlacements k W)
    (wet : DerivedBimodule.TwoSidedBaseChange (GluingSquare.square p.V.contextPoints.endAlgebra
          true))
    {st : GenericLocalization F} (kiosk : LocalizedAlgebraComparison st q)
      (feed : q.TensorGenerators) :
    LocalizedSquare (kiosk.matchedSystems feed).full v d where
  seamEvaluation := a.vertexParameters t
  slotEvaluation := a.slotParameters t
  leg e := by
    obtain ⟨_, l, r⟩ := t.placement e
    exact ⟨_, algebraMap_eq_of_commSquare a.west_eq l, algebraMap_eq_of_commSquare a.north_eq r⟩
  slotCompatibility := a.pins t
  root s := congrArg onCohomology (a.root reg s)
  south := vertexDiagram p.V.contextPoints.endAlgebra true
  localization := a.vertexIsoInv p
  bc := a.bc t wet
  loc := a.loc t fr
  comparison := DerivedBimodule.quasiFunctorClass (lab.ambientMap true)
  iso := DerivedBimodule.quasiFunctorClass_iso (lab.ambientMap true)
  compat := a.compat lab

end VacuumCompatibility
end SlotAction

end

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000

namespace SlotAction

open _root_.OAI.Geometry.ExoticSphere.Incidence OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG hiding HasSlots.Slot live
open _root_.CategoryTheory Category
open Skein.EnhancedSewing Sweep Decomposition Charge.Collar BigradedTrace GluingSquare
open Charge.ExteriorAction
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

attribute [local irreducible] DerivedBimodule.quasiFunctorClass Cochain.coh

section Marker
open OAI.CategoryTheory.BigradedDG.Morita.Pointed OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra

private lemma onCohomology_mapMarked {X Y : MarkedDG}
    (f : X ⟶ Y) (i j) (h : f.obj i = j)
    (x : Morita.DegreeZeroEnd X.dg i) (y : Morita.DegreeZeroEnd Y.dg j)
    (e : BasedEnd₀.mapMarked (A := X.dgCat) (B := Y.dgCat) f ⟨i, x⟩ = BasedEnd₀.mk
        (A := Y.dgCat) j y) :
    (PointedFunctor.marked (atObject X.dg i) (atObject Y.dg j) f h).onBasepointEnd.onCohomology
      x.cls = y.cls := by
  subst j
  have l := congrArg Morita.DegreeZeroEnd.cls ((BasedEnd₀.ext_mk _).mp e)
  erw [MarkedDG.Hom.mapEnd₀_cls] at l
  rw [← l]
  clear l e y
  induction f using MarkedDG.induction with | named f F =>
  change (PointedFunctor.marked (atObject X.dg i) (atObject Y.dg (f i)) F.markedMap
      rfl).onBasepointEnd.onCohomology x.cls = F.mapCohomology x.cls
  rw [PointedFunctor.marked_arrow, PointedFunctor.onBasepointEnd_of]
  rfl

open MonoidalCategory
variable {X Y : Under (𝟙_ DGCat)}

private lemma onCohomology_endAlg_map (f : X ⟶ Y)
    (x : Morita.DegreeZeroEnd (UnderlyingDG X.right) (marker X))
    (y : Morita.DegreeZeroEnd (UnderlyingDG Y.right) (marker Y))
    (e : (BasedEnd₀.mk (A := X.right) _ x).map f.right = BasedEnd₀.mk _ y) :
    (DerivedBimodule.quasiFunctorClass (ho (endAlg.map f))).onCohomology x.cls = y.cls := by
  rw [PointedFunctor.algebraClass_endAlg, PointedFunctor.underlyingPointedMap,
      ← PointedFunctor.marked_strict]
  exact onCohomology_mapMarked _ _ _ _ _ _ e

private lemma onCohomology_endAlg_comp {E : MarkedDG}
    (k : E ⟶ X.right.marked)
    {i} (h : k.obj i = marker X)
    (rib : EndomorphismIso k i)
    (f : X ⟶ Y)
    (x : Morita.DegreeZeroEnd E.dg i)
    (y : Morita.DegreeZeroEnd (UnderlyingDG Y.right) (marker Y))
    (e : ((BasedEnd₀.mk (A := E.dgCat) _ x).mapMarked k).map f.right = BasedEnd₀.mk _ y) :
    (DerivedBimodule.quasiFunctorClass (rib.go _ h ≫ ho (endAlg.map f))).onCohomology x.cls =
      y.cls := by
  rw [DerivedBimodule.quasiFunctorClass_comp, rib.etch, PointedFunctor.algebraClass_endAlg,
      PointedFunctor.underlyingPointedMap, ← PointedFunctor.marked_strict,
    ← PointedFunctor.onBasepointEnd_compose, ← PointedFunctor.marked_comp]
  exact onCohomology_mapMarked (k ≫ MarkedDG.strict f.right) i (marker Y)
    ((congrArg f.right.obj h).trans (maps_marker f)) x y
    ((BasedEnd₀.mapMarked_comp (A := E.dgCat) k (MarkedDG.strict f.right) _).trans e)

end Marker

open OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra MvPolynomial

variable {X : SplitDiagram (TermContext Color) DGCat}
variable (s : VacuumCharge (signedColor X) bandContext)

namespace VacuumCharge

private abbrev incidenceEvaluation (a : SlotAction.Incidence true) :
    Morita.AlgebraCohomology (X.contextPoints.endAlgebra.obj (Incidences' true).ctx) :=
  (s.incidenceAction true).action (X.distinguishedObj _) (MvPolynomial.X a)

private abbrev vertexEvaluation' :
    Morita.PolynomialRing (SlotAction.Incidence true) →ₐ[ℂ] Morita.AlgebraCohomology
      (X.contextPoints.endAlgebra.obj (Vertices' true).ctx) :=
  (s.vertexAction true).action (X.distinguishedObj _)

private abbrev slotEvaluation' :
    Morita.PolynomialRing (SlotAction.Incidence true) →ₐ[ℂ] Morita.AlgebraCohomology
      (X.contextPoints.endAlgebra.obj Bands'.ctx) :=
  (s.slotAction true).action (X.distinguishedObj _)

private lemma west_charge (a) :
    (DerivedBimodule.quasiFunctorClass (ho (toVertices X.contextPoints.endAlgebra true))).algebraMap
      (s.incidenceEvaluation a) =
      s.vertexEvaluation' (MvPolynomial.X a) := by
  rw [toVertices_signedColor]
  have e :
      ((s.incidenceAction true).variableEnd (X.distinguishedObj _) a).map
          ((signedColor X).totalMap (Incidences true) (Vertices true) (total_vertexSide true)) =
      (s.vertexAction true).variableEnd (X.distinguishedObj _) a := by
    have k := (s.vertex_variableEnd_vacuum true a).symm
    rw [(vertexRoots X).distinguishedObj_eq, (vertexRoots X).distinguishedObj_eq] at k
    exact k
  exact onCohomology_endAlg_map ((vertexRoots X).pointed.totalMap (Incidences true) (Vertices true)
      (total_vertexSide true))
    ((s.incidenceAction true).eval _ (MvPolynomial.X a))
    ((s.vertexAction true).eval _ (MvPolynomial.X a)) e

private lemma north_charge (a) (h : s.TurnInvariant) :
    (DerivedBimodule.quasiFunctorClass (ho (toSlots X.contextPoints.endAlgebra true))).algebraMap
      (s.incidenceEvaluation a) =
      s.slotEvaluation' (MvPolynomial.X a) := by
  rw [toSlots_signedColor]
  have e :
      ((s.incidenceAction true).variableEnd (X.distinguishedObj _) a).map
          ((signedColor X).totalMap (Incidences true) Bands (total_slotSide true)) =
      (s.slotAction true).variableEnd (X.distinguishedObj _) a := by
    have k := (PolynomialAction.preservedBy_variableEnd ..).mp (s.preserves_north true h)
      ((signedColor X).distinguishedObj _) a
    rw [SplitDiagram.totalMap, SplitDiagram.map_distinguishedObj,
        (vertexRoots X).distinguishedObj_eq, (vertexRoots X).distinguishedObj_eq] at k
    exact k
  exact onCohomology_endAlg_map ((vertexRoots X).pointed.totalMap (Incidences true) Bands (total_slotSide true))
    ((s.incidenceAction true).eval _ (MvPolynomial.X a))
    ((s.slotAction true).eval _ (MvPolynomial.X a)) e

private lemma slotEvaluation_flip (a z : SlotAction.Incidence true) (h : a.s = z.s) :
    s.slotEvaluation' (MvPolynomial.X a) = s.slotEvaluation' (MvPolynomial.X z) := by
  have l := s.slot_variableEnd_vacuum true a
  rw [h, ← s.slot_variableEnd_vacuum, (vertexRoots X).distinguishedObj_eq] at l
  exact congrArg Morita.DegreeZeroEnd.cls ((BasedEnd₀.ext_mk _).mp l)

end VacuumCharge

open SlotActions

variable {r : HeightSplitting} {P : SeamDecomposition r} {O : WestComplement P}
  {R : PhasedCategories}
    {k : GeometricRealization X R .lifted (CollarSlots.chamber O)}
    {H : Morita.PerfectHulls} {b : CylinderOps} {pin : Morita.DegreeZeroClass
        (AnnularWords.vacuumEnd AnnularWords.models R) ()}
    {m : PlacementData AnnularWords.models P} {j : ForgetPhase R AnnularWords.models P}

private lemma LocalizedAction.slotLabel_onCohomology
    (sea : PhasedActions H b pin m j)
    {Y : VertexDiagram} {f : signedColor X ⟶ Y}
    (lamp : LocalizedAction k s f sea.lit) (a : SlotAction.Incidence true) :
    (DerivedBimodule.quasiFunctorClass (k.slotLabel a.s)).onCohomology pin.val =
      (s.slotEvaluation' (MvPolynomial.X a)).val := by
  have e := (s.slot_variableEnd_vacuum true a).symm
  rw [← lamp.cell, (vertexRoots X).distinguishedObj_eq] at e
  rw [← sea.mark_agrees]
  exact onCohomology_endAlg_comp (k.k .band) (k.vac .band) (k.endomorphismIso .band)
      ((vertexRoots X).pointed.totalMap bandContext Bands (Bands.total_inlet a.s))
      sea.lit.raw.t ((s.slotAction true).eval _ (MvPolynomial.X a)) e

/-! ## Vertex denominators -/

private abbrev asIncidence (e : Port) : SlotAction.Incidence true :=
  ⟨⟨e.1, trivial⟩, e.2.val, e.2.prop⟩

private lemma chargeL_incidence :
    MvPolynomial.rename asIncidence '' denominatorsL =
      (Incidence.vertexDenominators true : Set (Morita.PolynomialRing
            (SlotAction.Incidence true))) := by
  let generators := ⋃ i, MvPolynomial.rename (Sigma.mk i : Decomposition.IncidentSlots i → Port)
    '' seamDenominators i
  let F := MvPolynomial.rename asIncidence (R := ℂ)
  change (↑((Submonoid.closure generators).map F) : Set (Morita.PolynomialRing
        (SlotAction.Incidence true))) = _
  rw [MonoidHom.map_mclosure, Incidence.vertexDenominators, VacuumCharge.chargeDenominators]
  congr 2
  simp_rw [generators, Set.image_iUnion, Set.image_image, F, MvPolynomial.rename_rename]
  ext p
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨i, h⟩ => ⟨⟨i, trivial⟩, h⟩, fun ⟨i, h⟩ => ⟨i.val, h⟩⟩

private lemma polynomialAction_puddle {P : Type} {A : Morita.DGAlgebra} (t : PolynomialAction P A)
    (d : Submonoid (Morita.PolynomialRing P)) :
    t.denominatorImage d = Morita.generatedFamilies (t.action () ''
        (d : Set (Morita.PolynomialRing P))) := by
  change _ = Morita.constantFamilies (A := A) ↑(Submonoid.closure (d.map (t.action ()) :
        Set (Morita.AlgebraCohomology A)))
  rw [Submonoid.closure_eq]
  ext s
  constructor
  · rintro ⟨p, h, rfl⟩
    exact ⟨p, h, rfl⟩
  · rintro ⟨p, h, e⟩
    exact ⟨p, h, funext fun _ => e⟩

open Limits OAI.CategoryTheory.DG.DGLocalization

variable [HasOreLocalization] [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat]
         [CofCategory DGCat] [LeftProper DGCat] [HasDGLocalization]

namespace DiagramLocalization
variable {s} (p : DiagramLocalization X s.denominators) (power : s.LocalizationConditions)
  (fr : Morita.FractionCalculus)

include power fr

private lemma locator :
    RestorationSquare.Localizes (DerivedBimodule.quasiFunctorClass
        (ho (p.localizeVacuum.app (Vertices' true).ctx)))
      (s.vertexEvaluation' '' (Incidence.vertexDenominators true :
            Set (Morita.PolynomialRing (SlotAction.Incidence true)))) := by
  have l := p.localizeVacuum_west true power fr
  rw [polynomialAction_puddle] at l
  have h := RestorationSquare.localizes_iff.mpr l
  rw [DerivedBimodule.Represents.ho] at h
  exact h

end DiagramLocalization

def LocalizedAction.chargeComparison {s : VacuumCharge (signedColor X) bandContext}
    (sea : PhasedActions H b pin m j) (p : DiagramLocalization X s.denominators)
    (lamp : LocalizedAction k s p.localizeVertices sea.lit) (fr : Morita.FractionCalculus) :
    ChargeComparison k pin p where
  vertexParameters := s.vertexEvaluation'.comp (MvPolynomial.rename asIncidence)
  slotParameters := s.slotEvaluation'.comp (MvPolynomial.rename (Incidence.low true))
  placement e := by
    refine ⟨s.incidenceEvaluation (asIncidence e), ?_, ?_⟩
    · erw [AlgHom.comp_apply, MvPolynomial.rename_X]; exact s.west_charge _
    · erw [AlgHom.comp_apply, MvPolynomial.rename_X]
      exact (s.north_charge _ lamp.power.turnInvariant).trans (s.slotEvaluation_flip _ _ rfl)
  pins slot := by
    erw [AlgHom.comp_apply, MvPolynomial.rename_X]
    exact lamp.slotLabel_onCohomology s sea (Incidence.low true slot)
  northBC := p.localizeVacuum_north true lamp.power lamp.power.turnInvariant fr
  loc := by
    have h := p.locator lamp.power fr
    rw [← chargeL_incidence, Set.image_image] at h
    exact h

end SlotAction

end

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000

namespace SlotAction

open _root_.OAI.Geometry.ExoticSphere.Incidence OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG hiding HasSlots.Slot live
open _root_.CategoryTheory Category
open Skein.EnhancedSewing Sweep Decomposition Charge.Collar BigradedTrace GluingSquare
open Charge.ExteriorAction
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

variable {X : SplitDiagram (TermContext Color) DGCat}

open OAI.CategoryTheory.DG.DGLocalization Limits

variable [HasOreLocalization] [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat]
  [CofCategory DGCat] [LeftProper DGCat]
  [HasDGLocalization]

open SlotActions

variable {r : HeightSplitting} {P : SeamDecomposition r} {O : WestComplement P}
  {R : PhasedCategories}
    {H : Morita.PerfectHulls} {rail : CylinderOps} {pin : Morita.DegreeZeroClass
        (AnnularWords.vacuumEnd AnnularWords.models R) ()}
    {m : PlacementData AnnularWords.models P} {j : ForgetPhase R AnnularWords.models P}

structure CompatibleLocalization
    {F : CollarData H rail pin P} {st : GenericLocalization F}
    {w : Slot → TorusCollar AnnularWords.models r.positiveBoundary}
    (S : OmissionDiagram F O w) (interpreted : InterpretedAction st S)
    (k : GeometricRealization X R .lifted (CollarSlots.chamber O))
    (t : TorusLines F.annular) : Prop where
  works : S.respectsDegrees t
  bc : interpreted.algebraAction.BC
  nonempty_localizedSquare {d : BoundaryMap R r} {v : SlotEmbedding AnnularWords.models P} :
    VacuumCompatibility k v d → Nonempty (LocalizedSquare S.full v d)

variable [DerivedBimodule.HasCofModel Morita.DGAlgebra]

theorem LocalizedAction.compatibleLocalization
    {s : VacuumCharge (signedColor X) bandContext} {k : GeometricRealization X R .lifted
        (CollarSlots.chamber O)}
    (sea : PhasedActions H rail pin m j)
    (p : DiagramLocalization X s.denominators)
    (lamp : LocalizedAction k s p.localizeVertices sea.lit)
    (fr : Morita.FractionCalculus)
    {W : SlotGeometry O} {q : LocalizedAmbient sea.geometricLocalization W}
    (lab : AmbientIdentification k p q)
    (reg : RealizesPlacements k W)
    {st : GenericLocalization sea.geometricLocalization}
    (bill : CompatibleIdentification k p st)
    (d : CompatibleTensors q p.V)
    (flood : ∀ b, GluingSquare.BeckChevalley p.V b)
    (t : TorusLines sea.geometricLocalization.annular)
    (vertexBlockHyp : ∀ i, (sea.geometricLocalization.v i).BlockLaws t) :
    CompatibleLocalization ((lab.localizedAlgebraComparison reg bill).matchedSystems
        d.tensorGenerators)
      ((lab.localizedAlgebraComparison reg bill).interpretedAction d.tensorGenerators) k t := by
  refine ⟨⟨d.orthogonalBlocks _ t vertexBlockHyp (flood true), d.orthogonalBlocks _ t vertexBlockHyp (flood false)⟩, ?_, ?_⟩
  · exact fun b => d.vacuum_baseChange t vertexBlockHyp (flood b)
  · intro _ _ ci
    exact ⟨ci.baseChangeLift (lamp.chargeComparison sea p fr) lab fr reg
      (d.vacuum_baseChange t vertexBlockHyp (flood true)) (lab.localizedAlgebraComparison reg bill) d.tensorGenerators⟩

end SlotAction

end

end OAI.Geometry.ExoticSphere
