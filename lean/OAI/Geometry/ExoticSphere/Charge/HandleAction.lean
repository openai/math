import OAI.Geometry.ExoticSphere.Charge.HandleCollars
import OAI.Geometry.ExoticSphere.Charge.JointAction

/-!
The simultaneous handle action restricts to the prescribed placement at each of the three boundary
circles.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.Handle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule ExteriorAction Diagonal Collar

variable {N Y B : Morita.DGAlgebra} (r : Morita.AlgebraMorphismClass N Y.op)
  (v : Morita.AlgebraMorphismClass Y B)

def doubleMap : Morita.AlgebraMorphismClass (N ▪ Y) (Morita.envelopingAlgebra B) :=
  r.tensor (Morita.AlgebraMorphismClass.id _) ≫ₜ v.opposite.tensor v ≫ₜ braiding B.op B

attribute [local irreducible] braiding diagonalClass reverseDiagonal pointedClass
  MarkedClass.compose
lemma doubleMap_old (hv : v.IsIso) :
    (doubleMap r v).pointedClass ⋈ₘ diagonalClass B = twistedDiagonal r := by
  rw [doubleMap, pointedClass_comp, pointedClass_comp, MarkedClass.assoc, MarkedClass.assoc,
    ← reverseDiagonal_chord, ← reverseDiagonal_iso hv]
  rfl

lemma doubleMap_iso (hr : r.IsIso) (hv : v.IsIso) : (doubleMap r v).IsIso := by
  refine (hr.tensor (isIso_id _)).comp ((hv.opposite_isIso.tensor hv).comp ?_)
  exact (isIso_iff _).mpr ⟨braiding _ _, braiding_twice .., braiding_twice ..⟩

lemma doubleMap_top :
    (Morita.includeRight _ _).algebraClass ≫ₜ doubleMap r v =
      v ≫ₜ (firstFactor B).algebraClass := by
  rw [doubleMap, ← assoc, last_tensor, id_comp, ← assoc,
    last_tensor, assoc, last_braiding]
  rfl

lemma doubleMap_bottom :
    (Morita.includeLeft _ _).algebraClass ≫ₜ doubleMap r v = r ≫ₜ v.opposite ≫ₜ
      (lastFactor B).algebraClass := by
  rw [doubleMap, ← assoc, first_tensor, assoc, ← assoc (Morita.includeLeft _ _).algebraClass,
    first_tensor, assoc, first_braiding]
  rfl

end Charge.Handle

end

end OAI.Geometry.ExoticSphere

/-! ## `HandleCoefficient` at signature -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000
set_option genInjectivity false

namespace Charge.Handle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Skein.EnhancedSewing
  Skein.VacuumPlacement ExteriorAction Diagonal Collar
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass Sweep Decomposition
open MvPolynomial (X rename)

variable (R : PhasedCategories)

abbrev pageFactors := VacuumData.ofFamily R .lifted pages

abbrev PageTensor := Morita.tensorPower (vacuumAlgebra R page) Sweep.Handle

lemma PageTensor_eq : PageTensor R = handles R Bars.decomposition := by
  have h :
      pages = fun i : Sweep.Handle => (Bars.decomposition.prisms i.castSucc).page.toCollaredPiece :=
    funext fun i => congrArg _ (Bars.handle_page i).symm
  change Morita.tensorFamily (fun i => vacuumAlgebra R (pages i)) = _
  rw [h]; rfl

abbrev pageAlgebra := vacuumAlgebra R pageUnion

abbrev negativePageAlgebra := vacuumAlgebra R pageUnion.neg

variable {R} (S : AlgebraAction R .lifted)

def unionMap : Morita.AlgebraMorphismClass (PageTensor R) (pageAlgebra R) :=
  S.mapAlgebra (pageFactors R) (.one R .lifted pageUnion) unionPlacement

lemma unionMap_iso : (unionMap S).IsIso :=
  S.surjective _ _ _ unionPlacement_cover

def inverseUnion := (unionMap_iso S).inv

lemma inverseUnion_iso : (inverseUnion S).IsIso := (unionMap_iso S).inv_isIso

lemma inverseUnion_unionMap : inverseUnion S ≫ₜ unionMap S = Morita.AlgebraMorphismClass.id _ := (unionMap_iso S).right

lemma unionMap_inverseUnion : unionMap S ≫ₜ inverseUnion S = Morita.AlgebraMorphismClass.id _ := (unionMap_iso S).left

variable (R) in
def place (t : BoundaryLoop) : Morita.AlgebraMorphismClass (SlotAlgebra R) (PageTensor R) :=
  pushforward R (slotInclusion t.2) ≫ₜ (Morita.includePowerFactor _ t.1).algebraClass

lemma place_unionMap (t) : place R t ≫ₜ unionMap S = pushforward R (ribbon t) := by
  erw [place, assoc, unionMap, inlet_comp S pages unionPlacement, pushforward_seq S]
  rfl

lemma place_eq (t) : place R t = pushforward R (ribbon t) ≫ₜ inverseUnion S := by
  rw [← place_unionMap S, assoc, unionMap_inverseUnion, comp_id]

def envelopingEquiv :
    Morita.AlgebraMorphismClass (negativePageAlgebra R ▪ pageAlgebra R)
      (Morita.envelopingAlgebra (PageTensor R)) :=
  doubleMap (oppositeIdentification R pageUnion) (inverseUnion S)

lemma envelopingEquiv_iso (o : ReflectionNaturality R) : (envelopingEquiv S).IsIso :=
  doubleMap_iso _ _ (o.iso pageUnion) (inverseUnion_iso S)

variable (R) in
abbrev slotFactors := VacuumData.ofFamily R .lifted (fun _ : Fin 9 => slotCylinder)

variable (R) in
abbrev pagePair := (VacuumData.one R .lifted pageUnion.neg).pair (.one R .lifted pageUnion)

def placementMap :
    Morita.AlgebraMorphismClass (Morita.tensorPower (SlotAlgebra R) (Fin 9))
      (negativePageAlgebra R ▪ pageAlgebra R) :=
  S.mapAlgebra (slotFactors R) (pagePair R) jointPlacement

def raw := placementMap S ≫ₜ envelopingEquiv S

attribute [local irreducible] pushforward oppositeIdentification comp Morita.includeLeft
  Morita.includeRight opposite

variable {i : Fin 9}

private lemma on_jointPlacement :
    (Morita.includePowerFactor (SlotAlgebra R) i).algebraClass ≫ₜ placementMap S =
      S.mapAlgebra (.one R .lifted slotCylinder) (pagePair R) (.single (pageInclusionLeg i)) := by
  erw [placementMap, ← S.ofFamily_inclusion (fun _ : Fin 9 => slotCylinder) i, ← S.seq]; rfl

private lemma jointPlacement_top (h : i.val % 3 ≠ 1) :
    (Morita.includePowerFactor (SlotAlgebra R) i).algebraClass ≫ₜ placementMap S =
      pushforward R (ribbon (Handle.matchIndex i)) ≫ₜ (Morita.includeRight _ _).algebraClass := by
  erw [on_jointPlacement, pageInclusionLeg, ite_eq_right h, pushforward_one S,
    ← S.inr (.one R .lifted pageUnion.neg) (.one R .lifted pageUnion), ← S.seq]; rfl

private lemma jointPlacement_bottom (h : i.val % 3 = 1) :
    (Morita.includePowerFactor (SlotAlgebra R) i).algebraClass ≫ₜ placementMap S =
      pushforward R (reversePlacement (ribbon (Handle.matchIndex i))) ≫ₜ
        (Morita.includeLeft _ _).algebraClass := by
  erw [on_jointPlacement, pageInclusionLeg, ite_eq_left h, pushforward_one S,
    ← S.inl (.one R .lifted pageUnion.neg) (.one R .lifted pageUnion), ← S.seq]; rfl

attribute [local irreducible] placementMap place Morita.tensorFamily Morita.includeFactor unionMap
  inverseUnion reflectionMap

lemma raw_top (h : i.val % 3 ≠ 1) :
    (Morita.includePowerFactor (SlotAlgebra R) i).algebraClass ≫ₜ raw S =
      place R (Handle.matchIndex i) ≫ₜ (firstFactor _).algebraClass := by
  erw [raw, ← assoc, jointPlacement_top S h, assoc, envelopingEquiv, doubleMap_top,
    ← assoc, ← place_eq S]

lemma raw_bottom (o : ReflectionNaturality R) (h : i.val % 3 = 1) :
    (Morita.includePowerFactor (SlotAlgebra R) i).algebraClass ≫ₜ raw S =
      reflectionMap R ≫ₜ (place R (Handle.matchIndex i)).opposite ≫ₜ
        (lastFactor _).algebraClass := by
  erw [raw, ← assoc, jointPlacement_bottom S h, assoc, envelopingEquiv, doubleMap_bottom,
    ← assoc, pushforward_reverse S o, assoc, place_eq S, opposite_comp, assoc]

open Width.PageSeries TorusCollar Skein.CylinderMovie

variable {P : TangleCategories} {L : PhaseLift P} {A : Manifold.Collars.CollaredPiece 2}
  {E : Morita.DGAlgebra}

structure SweepData (F : SweepHypotheses L) (m : ParameterLocalization
      (SlotAlgebra L.phased) E) where
  bands : CylinderOps
  sweep : SweepSystem L.phased bands AnnularWords.models
  phase : CylinderAlgebra .lifted
  chambers : PhasedComparison L.phased phase
  compatible : Skein.SweepTrace.LiftsTorusTrace L F.bareSweep sweep
  turns : ReparamInvariant sweep
  sym : ReflectionInvariant sweep
  trace_compat : ParameterEq sweep m
  comparison : ReflectionNaturality L.phased

def pageSeries (O : DisjointPages A) : StripFamily loopPair (nil .lifted A) := O.stripFamily

def sweepMap (F : SweepHypotheses L) (O : DisjointPages A) :
    CoefficientMap (Morita.AlgebraCohomology (vacuumAlgebra L.phased A)) :=
  ((pageSeries O).signalRow F).data emptyTangle

def traceMap (F : SweepHypotheses L) (O : DisjointPages A) :
    Morita.PolynomialRing (Fin 9) →ₐ[ℂ] Morita.AlgebraCohomology (vacuumAlgebra L.phased A) :=
  (zeroTieEval (sweepMap F O)).comp (rename Handle.matchIndex)

variable (F : SweepHypotheses L) (O : DisjointPages A)

lemma traceMap_X i :
    traceMap F O (X i) = sweepMap F O (tauX (Handle.matchIndex i) 0) := by
  rw [traceMap, AlgHom.comp_apply, MvPolynomial.rename_X, zeroTieEval_X]

lemma traceMap_grade (p) : Morita.Homogeneous 0 (traceMap F O p).val :=
  Morita.CentralFractions.polynomial_degree _ (fun i => by
    rw [traceMap_X]
    exact ((pageSeries O).gradedRows F).graded emptyTangle (tau (Handle.matchIndex i) 0)) _

lemma traceMap_near (p) :
    (vacuumAlgebra L.phased A).LocallyNilpotentCommutator (traceMap F O p).val
      (traceMap F O p).val :=
  ((pageSeries O).signalRow F).locallyNilpotent (includeTies (rename Handle.matchIndex p))
    emptyTangle emptyTangle

lemma trace_denominators :
    (sweepMap F O) '' {p | Denominator p} = traceMap F O '' denominators := by
  have h : ZeroCoeffRules (sweepMap F O) :=
    (pageSeries O).zeroCoeffRules F emptyTangle (fun _ => rfl)
  have e : Sweep.capIndex ∘ Handle.matchIndex = handleMatch := by
    funext i; exact congrArg Incidence.matchCap (matchingIndex_eq_handle _)
  have w :
      Morita.NonvanishingPolynomials Sweep.capIndex = rename Handle.matchIndex '' denominators := by
    rw [Set.ext_iff]
    intro p
    constructor
    · obtain ⟨q, rfl⟩ := MvPolynomial.rename_surjective (R := ℂ) _ Handle.matchIndex.surjective p
      exact fun g => ⟨q, show q ∈ Morita.NonvanishingPolynomials handleMatch from e ▸
          (Morita.NonvanishingPolynomials.rename_iff ..).mp g, rfl⟩
    · rintro ⟨q, g, rfl⟩
      exact (Morita.NonvanishingPolynomials.rename_iff ..).mpr (by rw [e]; exact g)
  rw [h.exact]
  change _ '' Morita.NonvanishingPolynomials Sweep.capIndex = _
  rw [w, Set.image_image]
  rfl

variable {F O}

lemma SweepData.placement_trace {m : ParameterLocalization (SlotAlgebra L.phased) E}
    (t : SweepData F m) (i) (p : Embedding slotCylinder A)
    (w : FactorsThroughProduct (M := AnnularWords.models) p.f ((pageSeries O).tieEmbedding
          (Handle.matchIndex i))) :
    (pushforward L.phased p).algebraMap m.t₀ = traceMap F O (X i) := by
  rw [traceMap_X]
  change ((pushforward _ _).algebraMap m.t₀).val = _
  rw [parameterEq_place t.trace_compat]
  exact (pageSeries O).hit_coeff_eq F t.chambers t.compatible t.turns _
    _ _ (by rw [isVacuum_f]; exact w) _

private lemma pull {U V : Morita.DGAlgebra} {f : Morita.AlgebraMorphismClass U V} (ff : f.IsIso)
    (x : Morita.AlgebraCohomology U)
    (h : V.LocallyNilpotentCommutator (f.algebraMap x).val (f.algebraMap x).val) :
    U.LocallyNilpotentCommutator x.val x.val := by
  induction f using ind with
  | ofAlgebraClass F => exact Morita.LocalNilpotence.locallyNilpotentCommutator_pullback F ff.bijective.injective h

variable (C : AlgebraAction L.phased .lifted)

def tensorTrace (F : SweepHypotheses L) :=
  (inverseUnion C).algebraMap.comp (traceMap F sweepFamily)

lemma tensorTrace_unionMap p :
    (unionMap C).algebraMap (tensorTrace C F p) = traceMap F sweepFamily p := by
  rw [tensorTrace, AlgHom.comp_apply, ← comp_algebraMap, inverseUnion_unionMap, id_algebraMap]

attribute [local irreducible] traceMap tensorTrace raw

variable {m : ParameterLocalization (SlotAlgebra L.phased) E}
variable (t : SweepData F m)
include t

lemma place_tensorTrace i :
    (place L.phased (Handle.matchIndex i)).algebraMap m.t₀ = tensorTrace C F (X i) := by
  apply (unionMap_iso C).algebraMap_bijective.injective
  rw [tensorTrace_unionMap, ← comp_algebraMap, place_unionMap]
  exact t.placement_trace _ _ ⟨_root_.id, _root_.id, rfl⟩

lemma trace_compat i :
    (raw C).algebraMap ((Morita.includePowerFactor _ i).ring m.t₀) =
      insertSide i (tensorTrace C F (X i)) := by
  rw [← ofMorphism_algebraMap, ← comp_algebraMap, insertSide]
  split
  next h =>
    rw [raw_bottom C t.comparison h, comp_algebraMap]
    have k : (reflectionMap _).algebraMap m.t₀ = Morita.toEnd m.t₀.val :=
      reflectionMap_parameter t.trace_compat t.sym
    rw [k, comp_algebraMap, opposite_algebraMap, place_tensorTrace C t]; rfl
  next h => rw [raw_top C h, comp_algebraMap, place_tensorTrace C t]; rfl

def jointAction : JointAction m (PageTensor L.phased) where
  raw := raw C
  traceMap := tensorTrace C F
  grade p := by
    rw [tensorTrace, AlgHom.comp_apply, algebraMap_cls]
    exact (inverseUnion C).onCohomology.map_degree (traceMap_grade ..)
  near p := pull (unionMap_iso C) _ (by rw [tensorTrace_unionMap]; exact traceMap_near F sweepFamily p)
  trace_compat := trace_compat C t

def handleCoefficient (b : Morita.FractionCalculus) :
    HandleCoefficient m.t (handles L.phased Bars.decomposition) :=
  (PageTensor_eq _) ▸ ((jointAction C t).localizedCoefficient b)

omit t in
private lemma coeff_cast {U V E : Morita.DGAlgebra} {key : Morita.AlgebraCohomology E}
    (h : U = V) (p : HandleCoefficient key U) :
    (h ▸ p : HandleCoefficient key V).coeff = p.coeff := by
  cases h; rfl

lemma coefficient (b : Morita.FractionCalculus) :
    (handleCoefficient C t b).coeff = ((jointAction C t).localizedCoefficient b).coeff :=
  coeff_cast ..

end Charge.Handle

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000

namespace Charge.Handle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Skein.EnhancedSewing Collar
  Skein.VacuumPlacement Diagonal

variable {P : TangleCategories} {M : PhaseLift P} {F : Width.PageSeries.SweepHypotheses M}
variable {H : Morita.PerfectHulls} {r : CylinderOps}
variable {peg : Morita.DegreeZeroClass (SlotAlgebra M.phased) ()} (w : AnnularAction H r peg)
variable (C : AlgebraAction M.phased .lifted)

def transportCoefficient (s : CentralParameter w) (v : SweepData F (localization w s))
    (b : Morita.FractionCalculus) :
    HandleCoefficient w.parameter (handles M.phased Decomposition.Bars.decomposition) :=
  handleCoefficient (m := localization w s) C v b

open TorusCollar Skein.CylinderMovie Sweep AnnularWords

private lemma sweep_symmetric {K : Skein.BallOperations} {R : PhasedCategories}
    {Q : FilmEvaluation K R}
    {c : AnnularModel R r} {Y : TorusModel Q c} {T : SweepSystem R r c.models} (S : SweepLaws Y T) :
    ReflectionInvariant T :=
  S.turn

def sweepDataOfComparison (F : Width.PageSeries.SweepHypotheses M) {K : Skein.BallOperations}
    {Q : FilmEvaluation K M.phased}
    {d : ∀ h, AnnularModelAt M.phased r models h}
    (Y : TorusModel Q (⟨models, d⟩ : AnnularModel M.phased r))
    (T : SweepSystem M.phased r models) (S : SweepLaws Y T)
    (w : AnnularAction H r Y.pin) (s : CentralParameter w)
    (A : CylinderAlgebra .lifted) (h : PhasedComparison M.phased A)
    (roll : Skein.SweepTrace.LiftsTorusTrace M F.bareSweep T)
    (o : ReflectionNaturality M.phased) :
    SweepData F (localization w s) where
  bands := r
  sweep := T
  phase := A
  chambers := h
  compatible := roll
  turns := sweepLaws_reparamInvariant (H := Y) S
  sym := sweep_symmetric (Y := Y) S
  trace_compat := S.vac.trans (dry_pin w s).symm
  comparison := o

end Charge.Handle

end

end OAI.Geometry.ExoticSphere
