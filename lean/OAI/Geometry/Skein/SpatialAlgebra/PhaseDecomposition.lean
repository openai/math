import OAI.CategoryTheory.DG.GroupoidColimit
import OAI.Geometry.Skein.SpatialAlgebra.DiskResolution

/-!
Comparison of colimits along disk resolutions yields the phase decomposition of the spatial action.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra.PhaseOrbit

noncomputable section

set_option backward.isDefEq.respectTransparency false

open PhasedTangle OAI.Topology.HermitianLine OAI.CategoryTheory.DG EnhancedSewing
  _root_.CategoryTheory Category

open Functor

attribute [local instance] DGCat.relativeDK

section
open _root_.CategoryTheory.Prod

private lemma still (x : DGCat) :
    IsHocolim (𝟙 (Ho.of ((const Topology.Prismᵒᵖ).obj x))) := by
  refine UniversalArrow.of_bijective fun y => ?_
  let h : IsHolim (𝟙 (Ho.of ((const Topology.Prismᵒᵖ).obj y))) :=
    (isHolim_root_iff PrismAction.initialUnit _).mpr (by rw [HoAction.id];infer_instance)
  have : Function.Bijective (fun a : DerivedHom x y => hoConst Topology.Prismᵒᵖ a ≫ 𝟙 _) :=
    ⟨fun _ _ => h.ext, h.exists_lift⟩
  simpa using! this

variable {I : Type} [SmallCategory I]

private lemma gives_fst (Y : I ⥤ DGCat) : PreservesHocolim (fst I Topology.Prismᵒᵖ) Y :=
  let t := PrismAction.initialUnit
  PreservesHocolim.of_adjunction (v := sectL _ (.op Topology.Prism.unit))
    (Adjunction.mkOfHomEquiv {
      homEquiv := fun _ _ => {
        toFun := fun f => f.1
        invFun := fun f => f ×ₘ t.to _
        left_inv := fun _ => Prod.hom_ext rfl (t.hom_ext ..)
        right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => Prod.hom_ext rfl (t.hom_ext ..)
      homEquiv_naturality_right := fun _ _ => rfl }) Y

private lemma twin {Y : I ⥤ DGCat} {A : DGCat} {p : DerivedHom Y ((const I).obj A)}
    (t : IsHocolim p)
    (P : ObjectProperty I)
    (same : ∀ {i j : I}, (i ⟶ j) → (P i ↔ P j)) :
    IsSumHocolim (res P.ι p) (res (ObjectProperty.ι fun i => ¬ P i) p) := by
  let N : ObjectProperty I := fun i => ¬ P i
  let u := P.ι.sum' N.ι
  have eqv : u.IsEquivalence := {
    faithful := ⟨by
      rintro (i|i) (j|j) f g e
      · exact congrArg ULift.up (P.ι.map_injective e)
      · exact PEmpty.elim f
      · exact PEmpty.elim f
      · exact congrArg ULift.up (N.ι.map_injective e)⟩
    full := ⟨by
      rintro (i|i) (j|j) f
      · exact ⟨⟨⟨f⟩⟩, rfl⟩
      · exact (j.2 ((same f).mp i.2)).elim
      · exact (i.2 ((same f).mpr j.2)).elim
      · exact ⟨⟨⟨f⟩⟩, rfl⟩⟩
    essSurj := ⟨fun i => by
      by_cases h : P i
      · exact ⟨.inl ⟨i, h⟩, ⟨Iso.refl _⟩⟩
      · exact ⟨.inr ⟨i, h⟩, ⟨Iso.refl _⟩⟩⟩ }

  have g : PreservesHocolim u Y := .of_adjunction u.asEquivalence.symm.toAdjunction Y
  have m := (HocolimEquiv.test u _ t).mp g
  rw [HocolimEquiv.pull, id_comp, ← IsSumHocolim.iff_isCocone, ← res_comp, ← res_comp] at m
  exact m

end

section
open DiskResolution
variable (S : PhasePair) {h : PhaseMode} {I : Type} [SmallCategory I]

abbrev namedEvaluation (h : PhaseMode) : GlobalEnvelope h ⥤ DGCat :=
  (labelledDiagram (S.globalDiagram h)).activeCat

abbrev resolvedEvaluation (y : I ⥤ GlobalEnvelope h) := feed y ⋙ namedEvaluation S h

abbrev evaluationMap (y : I ⥤ GlobalEnvelope h) :
    resolvedEvaluation S y ⟶ out y ⋙ y ⋙ namedEvaluation S h :=
  whiskerRight (DiskResolution.eval y) _

lemma hocolimEquiv_evaluationMap (t : S.DiskGenerated) {y : I ⥤ GlobalEnvelope h} (hy : Envelope.HasPrismExtension y) :
    HocolimEquiv (out y) (ho (evaluationMap S y)) :=
  hocolimEquiv_eval (t.on_labelledDiagram h).respectsDiskTests hy

def comparisonTo {y : I ⥤ GlobalEnvelope h} {X : I ⥤ DGCat}
    (s : X ⟶ y ⋙ namedEvaluation S h) [IsIso (ho s)] :
    DerivedHom (resolvedEvaluation S y) (out y ⋙ X) :=
  ho (evaluationMap S y) ≫ inv (res (out y) (ho s))

lemma matches_comparisonTo {y : I ⥤ GlobalEnvelope h} {X : I ⥤ DGCat}
    (t : S.DiskGenerated) (hy : Envelope.HasPrismExtension y)
    (s : X ⟶ y ⋙ namedEvaluation S h) [IsIso (ho s)] :
    HocolimEquiv (out y) (comparisonTo S s) := by
  apply (HocolimEquiv.post_iff _ _ (ho s)).mp
  rw [comparisonTo, assoc, IsIso.inv_hom_id, comp_id]
  exact hocolimEquiv_evaluationMap S t hy

lemma comparisonTo_generatedLocal {y : I ⥤ GlobalEnvelope h} {X : I ⥤ DGCat}
    (s : X ⟶ y ⋙ namedEvaluation S h) [IsIso (ho s)] :
    comparisonTo S s ≫ ho (whiskerLeft (out y) s) = ho (evaluationMap S y) := by
  rw [comparisonTo, ← res_ho, assoc, IsIso.inv_hom_id, comp_id]

variable {M : Manifold.Collars.CollaredPiece 2} (b : Background h M)

open SignatureList

/-- Stationary signature prism deck. -/
abbrev singleDiagram := (single b).constantRow

def includeFiber (p : Topology.Prismᵒᵖ) :
    (S.on b).toCategory ⟶ (namedEvaluation S h).obj ((single b).row p) :=
  extendConstant (S.globalDiagram h) b p.unop ≫ enterFiber _ _

lemma we_includeFiber (p : Topology.Prismᵒᵖ) : WeakEq (includeFiber S b p) :=
  WeakEq.comp ((S.isLocal _).extendConstant b p.unop)
    (WeakEq.iso (enterFiber _ _))

@[reassoc]
lemma includeFiber_singleDiagram {p q : Topology.Prismᵒᵖ} (r : p ⟶ q) :
    includeFiber S b p ≫ (namedEvaluation S h).map ((singleDiagram b).map r) =
      includeFiber S b q := by
  unfold includeFiber
  erw [assoc, ← fiberPull_enter, extendConstant_pull_assoc]
  rfl

def ofSignatureFamily :
    (const _).obj (S.on b).toCategory ⟶ singleDiagram b ⋙ namedEvaluation S h where
  app := includeFiber S b
  naturality _ _ r := (id_comp _).trans (includeFiber_singleDiagram S b r).symm

instance : IsIso (ho (ofSignatureFamily S b)) :=
  WeakEq.isIso (fun _ => we_includeFiber ..)

/-- Bare leg. -/
abbrev plain :
    DerivedHom (resolvedEvaluation S (singleDiagram b)) ((const _).obj (S.on b).toCategory) :=
  comparisonTo S (ofSignatureFamily S b)

lemma plain_isCocone (t : S.DiskGenerated) : IsHocolim (PhaseOrbit.plain S b) := by
  have m := (HocolimEquiv.test _ _ (still _)).mp
    (matches_comparisonTo S t ((single b).hasPrismExtension) (ofSignatureFamily S b))
  rw [HocolimEquiv.pull, HoAction.id, comp_id] at m
  exact m

lemma see_plain (l : DiskResolution (singleDiagram b)) :
    hoEval l (PhaseOrbit.plain S b) ≫ ho (includeFiber S b l.index) =
      ho ((namedEvaluation S h).map l.diskMap) := by
  have m := congrArg (hoEval l).map (comparisonTo_generatedLocal S (ofSignatureFamily S b))
  erw [HoAction.comp, hoEval_ho, hoEval_ho] at m
  exact m

end

open SignatureList DiskResolution
variable (S : PhasePair) {M : Manifold.Collars.CollaredPiece 2} (b : Background .lifted M)

abbrev liftablePart := res (single b).Liftable.ι (PhaseOrbit.plain S b.forget)

abbrev nonliftablePart := res (single b).Nonliftable.ι (PhaseOrbit.plain S b.forget)

theorem isSumHocolim_liftablePart (t : S.DiskGenerated) :
    IsSumHocolim (liftablePart S b) (nonliftablePart S b) :=
  twin (plain_isCocone S b.forget t) (single b).Liftable (single b).same

/-- Position turn at slot zero. -/
abbrev shiftCategory (g : (single b).ShiftGroup) : GaugeShift M :=
  GaugeShift.representative (g (0 : Fin 1))

def shiftAction : (single b).ShiftCategory ⥤ DGCat where
  obj _ := (S.on b).toCategory
  map g := S.pushShift b (shiftCategory b g)
  map_id _ := by
    change S.pushShift b (GaugeShift.representative 0) = _
    rw [GaugeShift.representative_zero, S.pushShift_one]
  map_comp f g := by
    let i : Fin 1 := 0
    let z : Hc M.inside.X 1 := (f : (single b).ShiftGroup) i
    change S.pushShift b (GaugeShift.representative (z + _)) = _
    erw [add_comm, GaugeShift.representative_add, S.pushShift_mul]

def shiftActionCone : shiftAction S b ⟶ (const _).obj (S.on b.forget).toCategory where
  app _ := S.forgetPhaseBackground b
  naturality _ _ g := (S.pushShift_forgetPhaseBackground b (shiftCategory b g)).trans (comp_id _).symm

@[reassoc] lemma includeFiber_shiftEndomorphism (p : Topology.Prismᵒᵖ) (g : (single b).ShiftGroup) :
    includeFiber S b p ≫ (namedEvaluation S .lifted).map ((single b).shiftEndomorphism p g) =
      S.pushShift b (shiftCategory b g) ≫ includeFiber S b p := by
  let s := gaugeShiftInsertion (shiftCategory b g) b
  let m := constantFamilyOperationFamily p.unop s
  have k : (single b).coordinateShift p g = fun _ => m := funext fun i => by
    change Fin 1 at i
    have : i = 0 := Subsingleton.elim ..
    subst i
    rfl
  have e : ((single b).shiftEndomorphism p g).underlying = Unary.toArrow m :=
    congrArg (Index.unaryTuple (x := ((single b).row p).underlying)
      (v := ((single b).row p).underlying.colors)) k
  have d : (single b).shiftEndomorphism p g = ⟨_, Unary.active_toArrow m⟩ := ActiveCat.Hom.ext e
  unfold includeFiber PhasePair.pushShift
  erw [d, assoc, ← fiberUnary_enter, push_extendConstant_assoc, assoc]

open _root_.CategoryTheory.Prod

def shiftComparison :
    fst _ _ ⋙ shiftAction S b ⟶ (single b).twistedRow ⋙ namedEvaluation S .lifted where
  app z := includeFiber S b z.2
  naturality i j f := by
    change S.pushShift _ _ ≫ _ =
      includeFiber S b i.2 ≫ (namedEvaluation S .lifted).map ((singleDiagram b).map f.2 ≫ (single b).shiftEndomorphism _ _)
    erw [Functor.map_comp, includeFiber_singleDiagram_assoc, includeFiber_shiftEndomorphism]
    rfl

instance : IsIso (ho (shiftComparison S b)) :=
  WeakEq.isIso (fun _ => we_includeFiber ..)

abbrev shiftProjection : (single b).PhaseResolution ⥤ (single b).ShiftCategory :=
  out _ ⋙ fst _ _

abbrev resolutionComparison :
    DerivedHom (resolvedEvaluation S (single b).twistedRow) (shiftProjection b ⋙ shiftAction S b) :=
  comparisonTo S (shiftComparison S b)

lemma hocolimEquiv_resolutionComparison (t : S.DiskGenerated) :
    HocolimEquiv (shiftProjection b) (resolutionComparison S b) :=
  ((gives_fst _).prefix_iff _ _).mpr
    (matches_comparisonTo S t (single b).hasPrismExtension_twistedRow (shiftComparison S b))

def forgetTransformation : namedEvaluation S .lifted ⟶ forgetFunctor ⋙ namedEvaluation S .bare where
  app x := S.forgetPhase.diagramArrow x.underlying
  naturality _ _ f := S.forgetPhase.labelledDiagramArrow_natural f.active

def forgetResolved :
    resolvedEvaluation S (single b).twistedRow ⟶ (single b).drop ⋙ resolvedEvaluation S
      (singleDiagram b.forget) :=
  whiskerLeft (feed _) (forgetTransformation S)

lemma iso_slide (t : S.DiskGenerated) : IsIso (ho (forgetResolved S b)) :=
  WeakEq.isIso (fun l => dk_underlyingList t l.diskTest l.index.2)

def forgetShifted :
    (single b).twistedRow ⋙ namedEvaluation S .lifted ⟶
      snd _ _ ⋙ singleDiagram b.forget ⋙ namedEvaluation S .bare where
  app i := (forgetTransformation S).app ((single b).twistedRow.obj i)
  naturality i j f := by
    refine ((forgetTransformation S).naturality ((single b).twistedRow.map f)).trans ?_
    change _ ≫ (namedEvaluation S .bare).map (forgetFunctor.map _) = _
    rw [twistedRow_forgetFunctor]
    rfl

lemma evaluationMap_slide :
    forgetResolved S b ≫ whiskerLeft (single b).drop (evaluationMap S (singleDiagram b.forget)) =
      evaluationMap S (single b).twistedRow ≫ whiskerLeft (out _) (forgetShifted S b) :=
  NatTrans.ext <| funext fun l => ((forgetTransformation S).naturality l.diskMap).symm

lemma includeFiber_forgetTransformation (p : Topology.Prismᵒᵖ) :
    includeFiber S b p ≫ (forgetTransformation S).app _ = S.forgetPhaseBackground b ≫
      includeFiber S b.forget p := by
  change (_ ≫ enterFiber _ _) ≫ S.forgetPhase.diagramArrow _ =
    S.forgetPhase.forgetPhase b ≫ extendConstant _ _ _ ≫ _
  erw [assoc, ← ForgetPhase.fiberArrow_enter, ForgetPhase.forgetPhase_extendConstant_assoc]

  rfl

lemma horizon :
    whiskerLeft (shiftProjection b) (shiftActionCone S b) ≫
      whiskerLeft (single b).drop (whiskerLeft (out _) (ofSignatureFamily S b.forget)) =
    whiskerLeft (out _) (shiftComparison S b) ≫ whiskerLeft (out _) (forgetShifted S b) :=
  NatTrans.ext <| funext fun l => (includeFiber_forgetTransformation S b l.index.2).symm

theorem projection :
    resolutionComparison S b ≫ res (shiftProjection b) (ho (shiftActionCone S b)) =
      ho (forgetResolved S b) ≫ res (single b).drop (PhaseOrbit.plain S b.forget) := by
  rw [← cancel_mono (res (single b).drop
    (res (out _) (ho (ofSignatureFamily S b.forget))))]
  unfold resolutionComparison PhaseOrbit.plain
  erw [assoc, assoc (ho (forgetResolved S b)), ← HoAction.comp, res_ho (out _),
      comparisonTo_generatedLocal S,
    res_ho, res_ho, res_ho,
    ← ho_comp (forgetResolved S b), evaluationMap_slide,
    ← ho_comp, horizon, ho_comp, ← assoc, comparisonTo_generatedLocal S, ← ho_comp]

theorem isSumHocolim_shiftAction (t : S.DiskGenerated) (vent : NoCompactInteriorComponent M) :
    IsSumHocolim (ho (shiftActionCone S b)) (nonliftablePart S b) := by
  have := iso_slide S b t
  rw [← IsSumHocolim.pull_iff (hocolimEquiv_resolutionComparison S b t), projection, IsSumHocolim.pre_iff]
  have g := (single b).descent_gives (t.on_labelledDiagram .bare).respectsDiskTests (fun _ => vent)
  have h :=
    (IsSumHocolim.res_iff g (liftablePart S b) (nonliftablePart S b)).mpr
      (isSumHocolim_liftablePart S b t)
  unfold liftablePart at h
  erw [← res_comp] at h
  exact h

end

end OAI.Geometry.Skein.SpatialAlgebra.PhaseOrbit

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open PhasedTangle OAI.Topology.HermitianLine OAI.CategoryTheory.DG EnhancedSewing
  _root_.CategoryTheory Category

attribute [local instance] DGCat.relativeDK
open OAI.CategoryTheory.DG.DGCat PhaseOrbit.DiskResolution PhaseOrbit.SignatureList Function

variable (S : PhasePair) {M : Manifold.Collars.CollaredPiece 2} {h : PhaseMode}

open Opposite

def PhaseOrbit.originIndex {b : Background .bare M} (x : DecoratedTangle b) :
    DiskResolution (singleDiagram b) where
  index := op Topology.Prism.unit
  diskTest := rest
  diskMap := ⟨Index.event (𝟙 Topology.Prism.unit)
      (fun _ => Operation.null _ (ofObject x)) (fun _ _ _ h _ => h.elim),
    fun i => Fin.elim0 i⟩
  vertical := rfl

lemma PhaseOrbit.origin_sign (b : Background .lifted M) (x : DecoratedTangle b.forget) :
    (single b).Liftable (originIndex x) ↔ x ∈ PhasePair.lifts b :=
  (isLiftable_at (y := (single b).row (op Topology.Prism.unit))
    (constantTuple rest (op Topology.Prism.unit)) (originIndex x).diskMap Topology.Prism.unit.point).trans
      ⟨fun h => h (0 : Fin 1), fun h _ => h⟩

open OAI.CategoryTheory.DG.DGCat.InDerivedImage

lemma PhaseOrbit.origin_arrives {b : Background .bare M} (x : DecoratedTangle b) :
    InDerivedImage (hoEval (originIndex x) (PhaseOrbit.plain S b)) x := by
  have := (we_includeFiber S b (op Topology.Prism.unit)).isIso
  let v : ((resolvedEvaluation S (singleDiagram b)).obj (originIndex x)).Obj := fun i => Fin.elim0 i
  refine ⟨toIsoClass v, ?_⟩
  apply ((CategoryTheory.isIso_iff_bijective (isoClasses.map
          (ho (includeFiber S b (op Topology.Prism.unit))))).mp
    inferInstance).1
  erw [toIsoClass_ho, ← Functor.map_comp_apply, see_plain, toIsoClass_ho]
  rfl

lemma PhaseOrbit.liftable_arrives (b : Background .lifted M) (x : DecoratedTangle b.forget)
    (l : x ∈ PhasePair.lifts b) :
    InDerivedImage (hoEval (⟨originIndex x, (origin_sign b x).mpr l⟩ : (single b).LiftablePart)
        (liftablePart S b)) x := by
  unfold liftablePart
  rw [hoEval_res]
  exact origin_arrives S x

lemma PhaseOrbit.in_nonliftablePart (b : Background .lifted M) (x : DecoratedTangle b.forget)
    (l : x ∉ PhasePair.lifts b) :
    InDerivedImage (hoEval (⟨originIndex x, fun h => l ((origin_sign b x).mp h)⟩ :
      (single b).Nonliftable.FullSubcategory) (nonliftablePart S b)) x := by
  unfold nonliftablePart
  rw [hoEval_res]
  exact origin_arrives S x

section
open Limits
variable [ExtendsLeft DGCat] [HasInitial DGCat] [HasPushouts DGCat] [HasCofFactorization DGCat]
  [CofCategory DGCat] [GroupoidColimit.GrothendieckColimit]

theorem PhaseOrbit.orthogonal (t : S.DiskGenerated) (b : Background .lifted M)
    (x y : DecoratedTangle b.forget)
    (h : ¬ (x ∈ PhasePair.lifts b ↔ y ∈ PhasePair.lifts b)) :
    Subsingleton ((S.on b.forget).cohomHom x y) := by
  by_cases l : x ∈ PhasePair.lifts b
  · exact (isSumHocolim_liftablePart S b t).crossHom_zero (liftable_arrives S b x l)
      (in_nonliftablePart S b y fun k => h (iff_of_true l k))
  · exact (isSumHocolim_liftablePart S b t).symm.crossHom_zero (in_nonliftablePart S b x l)
      (liftable_arrives S b y (by_contra fun k => h (iff_of_false l k)))

theorem PhaseOrbit.pick (t : S.DiskGenerated) (vent : NoCompactInteriorComponent M)
    {b : Background .lifted M} (x y : DecoratedTangle b) :
    LinearAlgebra.DirectSumPresentation (fun g => S.component x y
        (GaugeShift.representative g)) := by
  let e : Hc M.inside.X 1 ≃ (single b).ShiftGroup :=
    { toFun := fun g _ => g
      invFun := fun f => f (0 : Fin 1)
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => by
        change Fin 1 at i
        have : i = 0 := Subsingleton.elim ..
        subst i
        rfl }
  have h : LinearAlgebra.DirectSumPresentation (fun g => S.component x y (shiftCategory b g)) :=
    (isSumHocolim_shiftAction S b t vent).directSum (i := default) (j := default) x y
  exact h.exchange e e.bijective (fun _ z => z) (fun _ => bijective_id) (fun _ _ => rfl)

end

section transport
open OAI.CategoryTheory.DG.GroupoidColimit

variable {A B C D : DGCat}

abbrev PhaseOrbit.diskMap (f : A ⟶ B) (x y : A.Obj) :=
  mapHLinear (DGCat.on f (a := x) (b := y) rfl rfl)

lemma PhaseOrbit.diskMap_bijective {f : A ⟶ B} (w : DKEquivalence f) (x y : A.Obj) :
    Bijective (diskMap f x y) :=
  (CategoryTheory.BigradedDG.quasi_iff_total _).mp (w.1 x y)

/-- Naturality square. -/
lemma PhaseOrbit.square (f : A ⟶ B) (g : B ⟶ D) (f' : A ⟶ C) (g' : C ⟶ D)
    (h : f ≫ g = f' ≫ g') (x y : A.Obj)
    (a : g'.obj (f'.obj x) = g.obj (f.obj x)) (b : g'.obj (f'.obj y) = g.obj (f.obj y)) (z) :
    diskMap g _ _ (diskMap f x y z) =
      mapHLinear (DGCat.on g' a b) (diskMap f' x y z) := by
  rw [diskMap, diskMap, diskMap, ← mapHLinear_comp, ← mapHLinear_comp, on_comp, on_comp,
    on_congr h _ _ a b]

lemma PhaseOrbit.left_square (f : A ⟶ B) (g : B ⟶ A) (h : f ≫ g = 𝟙 _) (x y : A.Obj)
    (a : g.obj (f.obj x) = x) (b : g.obj (f.obj y) = y) (z) :
    mapHLinear (DGCat.on g a b) (diskMap f x y z) = z := by
  rw [diskMap, ← mapHLinear_comp, on_comp, on_congr h _ _ rfl rfl, on_id, mapHLinear_id]

variable {P : Topology.Prism}

lemma PhaseOrbit.samples_agree {b : Background h M} (x y : DecoratedTangle b) (p q : P) (z) :
    diskMap (sample (S.globalDiagram h) (constantFamily P b) p) (constantFamilyObjectFamily P x)
      (constantFamilyObjectFamily P y) z =
    diskMap (sample (S.globalDiagram h) (constantFamily P b) q) (constantFamilyObjectFamily P x)
      (constantFamilyObjectFamily P y) z := by
  obtain ⟨w, rfl⟩ := (diskMap_bijective ((S.isLocal h).extendConstant b P) x y).2 z
  exact (left_square _ _ (extendConstant_sample _ b p) x y rfl rfl w).trans
    (left_square _ _ (extendConstant_sample _ b q) x y rfl rfl w).symm

variable {b : Background .lifted M} (x y : DecoratedTangle b) {r : P → GaugeShift M}
  (family : GaugeShiftPlot r)

abbrev PhaseOrbit.shifted (family : GaugeShiftPlot r) : ObjectFamily (constantFamily P b) :=
  ⟨fun p => gaugeShift (r p) y, family.gaugeShift (.const y)⟩

include family

lemma PhaseOrbit.component_sample (p : P) (z) :
    S.component x y (r p) (diskMap (sample (S.globalDiagram .lifted) (constantFamily P b) p)
      (constantFamilyObjectFamily P x) (shifted y family) z) =
      diskMap (sample (S.globalDiagram .bare) (constantFamily P b.forget) p)
        (constantFamilyObjectFamily P x.forget) (constantFamilyObjectFamily P y.forget)
        (diskMap (S.forgetPhase.fiberArrow (constantFamily P b)) (constantFamilyObjectFamily P x)
            (shifted y family) z) :=
  square _ _ _ _ (S.forgetPhase.forgetPhase_sample (constantFamily P b) p)
    (constantFamilyObjectFamily P x) (shifted y family) rfl rfl z

lemma PhaseOrbit.range_family (p q : P) :
    Set.range (S.component x y (r p)) = Set.range (S.component x y (r q)) := by
  suffices h : ∀ p q : P,
      Set.range (S.component x y (r p)) ⊆ Set.range (S.component x y (r q)) from
    Set.Subset.antisymm (h p q) (h q p)
  rintro p q _ ⟨z, rfl⟩
  obtain ⟨w, rfl⟩ := (diskMap_bijective ((S.isLocal _).sample (constantFamily P b) p)
    (constantFamilyObjectFamily P x) (shifted y family)).2 z
  refine ⟨diskMap (sample (S.globalDiagram _) _ q) (constantFamilyObjectFamily P x)
      (shifted y family) w, ?_⟩
  rw [component_sample, component_sample]
  exact samples_agree ..

end transport

lemma PhaseOrbit.range_position (vent : NoCompactInteriorComponent M) {b : Background .lifted M}
    (x y : DecoratedTangle b) (r s : GaugeShift M)
    (e : r.cohomologyClass = s.cohomologyClass) :
    Set.range (S.component x y r) = Set.range (S.component x y s) := by
  have :=
    Topology.Prism.interval.cell.convex.contractibleSpace Topology.Prism.interval.cell.nonempty
  have := isCompact_iff_compactSpace.mp Topology.Prism.interval.cell.compact
  have z : (s*r⁻¹).cohomologyClass = 0 := by
    rw [GaugeShift.cohomologyClass_mul, GaugeShift.cohomologyClass_inv, e, add_neg_cancel]
  have pp : GaugeShiftPlot (fun t : Topology.Prism.interval => (s*r⁻¹).interpolate z t * r) :=
    ((GaugeShiftPlot.const _).interpolate vent (fun _ => z) continuous_subtype_val).mul (.const r)
  have m := range_family S x y pp 0 1
  erw [GaugeShift.interpolate_zero, GaugeShift.interpolate_one, one_mul, inv_mul_cancel_right] at m
  exact m

open Limits
variable [ExtendsLeft DGCat] [HasInitial DGCat] [HasPushouts DGCat] [HasCofFactorization DGCat]
  [CofCategory DGCat] [GroupoidColimit.GrothendieckColimit]

theorem PhasePair.DiskGenerated.phaseDecomposition {S : PhasePair} (t : S.DiskGenerated) :
    S.PhaseDecomposition where
  orthogonal := PhaseOrbit.orthogonal S t
  orbit {M b} vent x y {I} r bij := by
    apply (PhaseOrbit.pick S t vent x y).change _ bij
    · intro i
      have faithful (a : DecoratedTangle b) : Injective (S.forgetPhaseH x a) := by
        have : Injective (S.forgetPhaseH x (gaugeShift (GaugeShift.representative 0) a)) :=
          (PhaseOrbit.pick S t vent x a).injective 0
        rwa [GaugeShift.representative_zero, gaugeShift_one] at this
      exact faithful _
    · exact fun i => PhaseOrbit.range_position S vent x y _ _ (GaugeShift.representative_cohomologyClass
          _).symm

end

end OAI.Geometry.Skein.SpatialAlgebra
