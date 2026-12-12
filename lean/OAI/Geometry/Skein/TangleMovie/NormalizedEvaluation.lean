import OAI.Geometry.Skein.SignedMovie.Naturality

/-!
Transport ball operations across a graded label equivalence. The degree-dependent normalization
intertwines evaluation with the induced map on the tensor product of the input classes.
-/

/-! Transfer true disk laws under a graded isomorphism. -/

namespace OAI.Geometry.Skein.TangleMovie

noncomputable section
open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter
open Skein DiskReading BallOperations

structure LabelTransfer (V : GradedSpaces) (H : BallOperations) where
  pieceEquiv : ∀ L j, V.Component L j ≃ₗ[ℂ] H.Label L j
  boundaryMap : ∀ {L K : FramedLink} (_ : LinkEquiv L K) j, V.Component L j →ₗ[ℂ] V.Component K j

namespace LabelTransfer
variable {V : GradedSpaces} {H : BallOperations} (p : LabelTransfer V H)

/-- Pullback of `enclose`. -/
@[simps group] def pullback : BallOperations where
  group := V
  qShift := H.qShift
  reparam := p.boundaryMap
  enclose D t :=
    (p.pieceEquiv _ _).symm.toLinearMap.compMultilinearMap
      ((H.enclose D t).compLinearMap fun _ => (p.pieceEquiv _ _).toLinearMap)

variable {L : FramedLink}

def totalEquiv (L) : V.Total L ≃ₗ[ℂ] Fiber H L := SignedMovie.DegreeEquiv.sumCongr (p.pieceEquiv L)

lemma pieceEquiv_enclose {n : ℕ} {k : Fin n → FramedLink}
    (D : BallDiagram k L) t x :
    p.pieceEquiv L _ (p.pullback.enclose D t x)
      = H.enclose D t (fun i => p.pieceEquiv _ _ (x i)) :=
  LinearEquiv.apply_symm_apply ..

def mapInput (u : Slot p.pullback) : Slot H :=
  ⟨u.port, u.link, u.deg, p.pieceEquiv _ _ u.label⟩

def mapList (u : IndexedFilling p.pullback L) : IndexedFilling H L where
  n := u.n
  link := u.link
  deg := u.deg
  ball := u.ball
  labels i := p.pieceEquiv _ _ (u.labels i)

lemma inputRegions_map (l : List (Slot p.pullback)) :
    slotInteriors (l.map p.mapInput) = slotInteriors l := by
  ext x; simp [slotInteriors, mapInput]

def mapDrawing (d : DiskReading.Filling p.pullback L) : DiskReading.Filling H L :=
  (p.mapList d.toIndexed).list

@[simp] lemma mapDrawing_of_list (u : IndexedFilling p.pullback L) :
    p.mapDrawing u.list = (p.mapList u).list := by
  simp [mapDrawing]

lemma inputs_mapDrawing (d : DiskReading.Filling p.pullback L) :
    (p.mapDrawing d).holes = d.holes.map p.mapInput := by
  conv => rhs; rw [←d.toIndexed_list, show d.toIndexed.list.holes = List.ofFn _ from rfl, List.map_ofFn]
  rfl

lemma totalEquiv_incl (j x) :
    p.totalEquiv L (includeLabel p.pullback L j x) = includeLabel H L j (p.pieceEquiv L j x) :=
  SignedMovie.DegreeEquiv.sumMap_lof _ _ _

theorem totalEquiv_evaluation (d : DiskReading.Filling p.pullback L) :
    p.totalEquiv L d.evaluation = (p.mapDrawing d).evaluation := by
  erw [←d.toIndexed_list, mapDrawing_of_list, Filling.evaluation_list, Filling.evaluation_list,
      p.totalEquiv_incl]
  exact congrArg (includeLabel ..) (p.pieceEquiv_enclose ..)

open _root_.OAI.Geometry.Skein.SeparatingCut (SignedPerm)

def CommutesWithReparam := ∀ {K L} (f : LinkEquiv K L) j x,
   p.pieceEquiv _ _ (p.boundaryMap f j x) = H.reparam f j (p.pieceEquiv _ _ x)

private lemma map_reparam {a b : DiskReading.Filling p.pullback L}
    (v : p.CommutesWithReparam) (h : a.Reparam b) :
    (p.mapDrawing a).Reparam (p.mapDrawing b) := by
  constructor
  · rw [p.inputs_mapDrawing, p.inputs_mapDrawing, List.forall₂_map_left_iff,
        List.forall₂_map_right_iff]
    exact h.1.imp fun q t ⟨i⟩ =>
      ⟨i.f,i.reparam,(congrArg p.mapInput i.label).trans <|
        congrArg (@Slot.mk H t.port _ _) (v i.f q.deg q.label)⟩
  rw [p.inputs_mapDrawing, p.inputRegions_map]; exact h.2

private def map_substitution {a b : DiskReading.Filling p.pullback L} (h : a.Substitution b) :
    (p.mapDrawing a).Substitution (p.mapDrawing b) where
  L := h.L
  u := p.mapList h.u
  t := h.t
  l := h.l.map p.mapInput
  r := h.r.map p.mapInput
  first := by
    rw [p.inputs_mapDrawing,h.first,List.map_append,List.map_cons]
    exact congrArg (fun x => (h.l.map p.mapInput) ++ Slot.mk h.t h.L h.u.degree x :: _)
      (p.pieceEquiv_enclose ..)
  second := by
    have k : List.Forall₂ Slot.Same ((h.l ++ (h.u.children h.t ++ h.r)).map p.mapInput) _ :=
      List.forall₂_map_left_iff.mpr <| List.forall₂_map_right_iff.mpr <|
        h.second.imp fun _ _ e => ⟨congrArg p.mapInput e.1, e.2⟩
    rw [List.map_append, List.map_append, IndexedFilling.children, List.map_ofFn] at k
    rw [p.inputs_mapDrawing]; exact k
  unchange := h.unchange
  within := h.within

private def map_motion {a b : DiskReading.Filling p.pullback L} (h : a.Isotopy b) :
    (p.mapDrawing a).Isotopy (p.mapDrawing b) where
  e := h.e
  positive := h.positive
  move := h.move
  fixed_off_disk := h.fixed_off_disk
  slots := by
    rw [p.inputs_mapDrawing, p.inputs_mapDrawing, List.map_map, List.forall₂_map_left_iff,
        List.forall₂_map_right_iff]
    exact (List.forall₂_map_left_iff.mp h.slots).imp
      fun _ _ t => ⟨congrArg p.mapInput t.1, t.2⟩
  transportsSheet := h.transportsSheet

theorem pullbackLaws (v : p.CommutesWithReparam) (s : EvaluationLaws H) :
    EvaluationLaws p.pullback where
  exchange := by
    intro c K f g i j
    apply (p.totalEquiv _).injective
    erw [_root_.map_smul, p.totalEquiv_evaluation, p.totalEquiv_evaluation]
    exact s.exchange (by rw [p.inputs_mapDrawing, p.inputs_mapDrawing]; exact SignedPerm.map _ _ i) j
  reparam h := (p.totalEquiv _).injective (by rw [p.totalEquiv_evaluation, p.totalEquiv_evaluation];exact s.reparam (p.map_reparam v h))
  substitute h := (p.totalEquiv _).injective (by rw [p.totalEquiv_evaluation, p.totalEquiv_evaluation];exact s.substitute (p.map_substitution h))
  isotopy h := (p.totalEquiv _).injective (by rw [p.totalEquiv_evaluation, p.totalEquiv_evaluation];exact s.isotopy (p.map_motion h))
  id t f j x e h i := (p.totalEquiv _).injective (by
    rw [p.totalEquiv_evaluation,p.totalEquiv_incl]; exact s.id _ _ _ _ e (by rw [p.inputs_mapDrawing,h];rfl) i)

end LabelTransfer

end

end OAI.Geometry.Skein.TangleMovie

namespace OAI.Geometry.Skein.TangleMovie.NormalizedEvaluation

noncomputable section

open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
open SignedMovie SignedMovie.Gauge

def degreeFactor (x : ClosedWord) (j : Khovanov.Bidegree) : ℂ := sqrtTwo ^ j.2 * objectFactor x

theorem degreeFactor_ne_zero (x j) : degreeFactor x j ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ sqrtTwo_ne_zero) (objectFactor_ne_zero _)

theorem degreeFactor_append (x y : ClosedWord) (i j) :
    degreeFactor (x.cat y) (i+j) = degreeFactor x i * degreeFactor y j := by
  simp only [degreeFactor, objectFactor_append, Prod.snd_add, zpow_add₀ sqrtTwo_ne_zero]
  ring

theorem degreeFactor_unit : degreeFactor emptyWord 0 = 1 := by
  simp [degreeFactor, objectFactor_empty]

theorem degreeFactor_shift (x y i d) :
    scalar x y d * degreeFactor x i = degreeFactor y (i+quantumShift d) := by
  rw [scalar, degreeFactor, degreeFactor, Prod.snd_add, show (quantumShift d).2 = d from rfl,
      zpow_add₀ sqrtTwo_ne_zero]
  field_simp [objectFactor_ne_zero]

variable {X Y : FilteredComplex}

def normalizePiece (X : FilteredComplex) (x : ClosedWord) (j : Khovanov.Bidegree) :
    HomologyPiece X j ≃ₗ[ℂ] HomologyPiece X j :=
  .smulOfUnit (Units.mk0 _ (degreeFactor_ne_zero x j))

def normalizeHomology (x : ClosedWord) : Homology X ≃ₗ[ℂ] Homology X :=
  DegreeEquiv.sumCongr (normalizePiece X x)

lemma normalizeHomology_incl (x j c) :
    normalizeHomology x (Homology.incl X j c) = Homology.incl X j (normalizePiece X x j c) :=
  DegreeEquiv.sumMap_lof _ _ _

lemma normalizeHomology_incl_eq_smul (x j c) :
    normalizeHomology x (Homology.incl X j c) = degreeFactor x j • Homology.incl X j c :=
  (normalizeHomology_incl _ _ _).trans (map_smul (Homology.incl X j) ..)

lemma normalizeHomology_eq_smul (x : ClosedWord) {j c} (w : Homology.Homogeneous (X := X) j c) :
    normalizeHomology x c = degreeFactor x j • c := by
  obtain ⟨b, rfl⟩ := w
  exact normalizeHomology_incl_eq_smul ..

lemma normalizeHomology_naturality (x y) (a : FilteredMap X Y) (v) :
    normalizeHomology y (a.homologyMap v) = (normalize x y a).homologyMap
      (normalizeHomology x v) := by
  induction v using DirectSum.induction_on with
  | zero => simp
  | add _ _ i j => simp [i,j]
  | of i c =>
    change normalizeHomology y (a.homologyMap (Homology.incl X i c)) = (a.scale _).homologyMap
      (normalizeHomology x (Homology.incl X i c))
    rw [normalizeHomology_incl_eq_smul, map_smul, FilteredMap.homologyMap_incl,
        normalizeHomology_incl_eq_smul,
      FilteredMap.homologyMap_scale, LinearMap.smul_apply, FilteredMap.homologyMap_incl, smul_smul, mul_comm (degreeFactor x i),
      degreeFactor_shift]

lemma normalizeHomology_pair (x y : ClosedWord) (c d) :
    normalizeHomology (x.cat y) (Homology.pair X Y c d) = Homology.pair X Y (normalizeHomology x c)
      (normalizeHomology y d) := by
  induction c using DirectSum.induction_on with
  | zero => simp
  | add _ _ u v => simp [u,v]
  | of i c =>
    change normalizeHomology _ (Homology.pair X Y (Homology.incl X i c) d)
        = Homology.pair X Y (normalizeHomology x (Homology.incl X i c)) (normalizeHomology y d)
    induction d using DirectSum.induction_on with
    | zero => simp
    | add _ _ u v => simp [u,v]
    | of j d =>
      change normalizeHomology _ (Homology.pair X Y (Homology.incl X i c) (Homology.incl Y j d))
        = Homology.pair X Y (normalizeHomology x (Homology.incl X i c)) (normalizeHomology y (Homology.incl Y j d))
      rw [normalizeHomology_eq_smul _ (Homology.homogeneous_pair (Homology.homogeneous_incl c)
            (Homology.homogeneous_incl d)),
        normalizeHomology_incl_eq_smul, normalizeHomology_incl_eq_smul, map_smul (Homology.pair X Y), LinearMap.smul_apply, map_smul, smul_smul, degreeFactor_append]

lemma normalizeHomology_unit : normalizeHomology emptyWord Homology.unit = Homology.unit := by
  rw [normalizeHomology_eq_smul _ Homology.homogeneous_unit, degreeFactor_unit, one_smul]

end

end OAI.Geometry.Skein.TangleMovie.NormalizedEvaluation

/-! ## Gauged ordered punctured-ball movies on `LabelSystem` -/

namespace OAI.Geometry.Skein.TangleMovie.NormalizedEvaluation

noncomputable section
open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles Projection Projection.BallEvaluation
open Skein MovieEvaluation BallOperations
open _root_.OAI.Geometry.Skein.DiskReading (Filling IndexedFilling includeLabel Slot EvaluationLaws)
open SignedMovie

variable {F : ComplexFamily} (C : MovieMaps F) (h : MovieLaws C)
variable {K L : FramedLink}

theorem valid_standardEnvironment : Movie.EventMaps.standard.Admissible := @Movie.EventMaps.correct

/-- Rim formula before gauge. -/
theorem unnormalized_boundary (f : LinkEquiv L K) (v : MovieEvaluation.RealizableReparam f)
    (j : Skein.Bidegree) (x : (C.ballOperations h Movie.EventMaps.standard
          valid_standardEnvironment).Label L j) :
    includeLabel (C.ballOperations h Movie.EventMaps.standard valid_standardEnvironment) K j
      ((C.ballOperations h Movie.EventMaps.standard valid_standardEnvironment).reparam f j x)
    = (FilteredMap.evaluate (C.reparam f v)).homologyMap
      (includeLabel (C.ballOperations h Movie.EventMaps.standard valid_standardEnvironment) L j
        x) := by
  refine ((FilteredMap.homologyMap_incl _ j x).trans ?_).symm
  exact Homology.congr_incl
     (congrArg (fun t => j + quantumShift t) (h.reparam_degree f v) |>.trans (add_zero _))
     (C.coe_mapReparam h Movie.EventMaps.standard valid_standardEnvironment f v j x).symm

variable {V : GradedSpaces} (v : LabelSystem V)

abbrev evaluationData := LinkPresentation.evaluationData v.presentation

abbrev unnormalized :=
  (evaluationData v).evaluation.ballOperations (evaluationData v).satisfies_laws
    Movie.EventMaps.standard valid_standardEnvironment

def transfer : LabelTransfer V (unnormalized v) where
  pieceEquiv L j := (v.pieceEquiv L j).trans (normalizePiece _ ((v.presentation L).realization.word) j).symm
  boundaryMap := v.boundaryAction.gradedReparam

def ballData : BallOperations := (transfer v).pullback

lemma normalize_transfer (L) (x) :
    normalizeHomology ((v.presentation L).realization.word) ((transfer v).totalEquiv L x)
    = v.homologyEquiv L x := by
  induction x using DirectSum.induction_on with
  | zero =>
    rw [map_zero, map_zero]
    erw [map_zero]; rfl
  | add _ _ x y =>
    rw [map_add, map_add]
    erw [map_add]
    rw [x, y]; rfl
  | of j x =>
    change _ = v.homologyEquiv L (V.includeComponent L j x)
    refine Eq.trans (congrArg (normalizeHomology (X := (v.presentation L).complex) _)
        ((transfer v).totalEquiv_incl j x)) ?_
    rw [v.homologyEquiv_incl]
    refine (normalizeHomology_incl _ j _).trans ?_
    exact congrArg _ (LinearEquiv.apply_symm_apply _ _)

theorem commutesWithReparam : (transfer v).CommutesWithReparam := by
  intro U W f j x
  change _ = (MovieMaps.mapReparam _ (evaluationData v).satisfies_laws ..) _
  by_cases z : MovieEvaluation.RealizableReparam f
  swap
  · have a : (transfer v).boundaryMap f j x = 0 := by
      apply V.include_injective
      erw[v.boundaryAction.include_gradedReparam]
      change v.boundaryMap _ _ = _
      rw[LabelSystem.boundaryMap, dite_eq_right z, map_zero]; rfl
    rw [a]
    unfold MovieMaps.mapReparam
    erw [dite_eq_right z, map_zero]
    rfl

  let k := evaluationData v
  let s := v.presentation U
  let t := v.presentation W
  let a := FilteredMap.evaluate <| k.evaluation.reparam f z
  obtain ⟨b, l, m⟩ := k.rimMap_spec f z
  have trueRim :
      s.RepresentsBoundary t f z (Gauge.normalize s.realization.word t.realization.word a) :=
    ⟨_, l, _, m, rfl⟩

  have use : v.homologyEquiv W (v.boundaryMap f (V.includeComponent _ j x)) =
      (Gauge.normalize s.realization.word t.realization.word a).homologyMap (v.homologyEquiv U (V.includeComponent _ j x)) := by
    rw [v.homologyEquiv_boundaryMap z, FilteredMap.homologyMap_eq
        ((s.represents_boundaryMap ..).homotopic trueRim)]
    rfl
  apply DFinsupp.single_injective (i := j)
  apply ((normalizeHomology (X := t.complex) t.realization.word).injective)
  have eq := normalize_transfer v W (V.includeComponent _ j (v.boundaryAction.gradedReparam f j x))
  have eq2 := normalize_transfer v U (V.includeComponent _ j x)
  conv_rhs at eq => rw [v.boundaryAction.include_gradedReparam]
  refine (congrArg (normalizeHomology (X := t.complex) _)
      ((transfer v).totalEquiv_incl j _).symm).trans (eq.trans (use.trans ?_))
  let w := includeLabel (ballData v) U j x
  have g : _ :=
    normalizeHomology_naturality s.realization.word t.realization.word a
      ((transfer v).totalEquiv U w)
  refine ((congrArg (Gauge.normalize s.realization.word t.realization.word a).homologyMap eq2.symm).trans g.symm).trans <|
    congrArg (normalizeHomology (X := t.complex) t.realization.word) ?_
  refine Eq.trans ?_ (unnormalized_boundary k.evaluation k.satisfies_laws f z j
      ((transfer v).pieceEquiv U j x)).symm
  exact congrArg a.homologyMap ((transfer v).totalEquiv_incl _ x)

lemma evaluationLaws : EvaluationLaws (ballData v) :=
  (transfer v).pullbackLaws (commutesWithReparam _) <| (evaluationData v).evaluation.evaluationLaws (evaluationData v).satisfies_laws _ valid_standardEnvironment

lemma eulerShift : EulerShift.HasEulerShift (ballData v) := fun _ => rfl

end

end OAI.Geometry.Skein.TangleMovie.NormalizedEvaluation

/-! ## Read arbitrary punctured-ball presentations at the ordered labels -/

namespace OAI.Geometry.Skein.TangleMovie.NormalizedEvaluation

noncomputable section
open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles Projection Projection.BallEvaluation
open Skein MovieEvaluation BallOperations
open OAI.Geometry.Skein.DiskReading (Filling IndexedFilling includeLabel Slot EvaluationLaws)
open SignedMovie

variable {V : GradedSpaces} (v : LabelSystem V)

inductive InputTensor :
    List (Slot (ballData v)) → List InputBall →
    {X : FilteredComplex} → ClosedTangles.RealizedComplex X → Homology X → Prop
  | nil : InputTensor [] [] .vacuum Homology.unit
  | cons (t : Slot (ballData v)) (s : LinkPresentation t.link)
      {l r X} {b : ClosedTangles.RealizedComplex X} {x}
      (y : InputTensor l r b x) :
      InputTensor (t :: l) (s.inputBall t.port :: r) (s.realization.pair b)
        (Homology.pair _ _ (v.presentationEquiv s (V.includeComponent _ _ t.label)) x)

namespace InputTensor
variable {v} {r : List InputBall} {X : FilteredComplex} {b : ClosedTangles.RealizedComplex X}
  {x : Homology X}

variable {l : List (Slot (ballData v))}

lemma matches_inputs (i : InputTensor v l r b x) :
    List.Forall₂ (fun a t => a.port = t.port ∧ a.link = t.link) r l := by
  induction i with
  | nil => exact .nil
  | cons _ _ _ ih => exact .cons ⟨rfl,rfl⟩ ih

lemma ports_eq (i : InputTensor v l r b x) : r.map InputBall.port = l.map Slot.port :=
  map_eq_of_forall₂ i.matches_inputs _ _ fun _ _ y => y.1

lemma word_eq (i : InputTensor v l r b x) : b.word = inputWord r := by
  induction i with
  | nil => rfl
  | cons t s _ ih => exact congrArg₂ (fun x y : ClosedTangles.ClosedWord => x.cat y) s.word_eq ih

lemma valid_inputs {L} {f : DiskReading.Filling (ballData v) L}
    (i : InputTensor v f.holes r b x) (z : LinkPresentation L) :
    ValidSheet z.cone r f.sheet := by
  apply ValidSheet.holds
  · intro t h
    obtain ⟨a, m, p, s⟩ := forall₂_exists_right i.matches_inputs t h
    obtain ⟨d, c⟩ := f.valid.matching a m
    refine Collar.ok ?_ ?_
    · rw [p]; exact d
    rw [p, s]; exact c
  · intro t h
    obtain ⟨a, m, p, _⟩ := forall₂_exists_right i.matches_inputs t h
    rw [p]; exact f.valid.fits a m

  · have h : (f.holes.map Slot.port).Pairwise (fun a b => Disjoint a.body b.body) :=
      List.pairwise_map.mpr f.valid.apart
    rw [←i.ports_eq] at h
    have j := List.pairwise_map.mp h; exact j
  · exact f.valid.outerCollar
  · have u :
        InputBall.interiors r = DiskReading.slotInteriors f.holes := Set.ext fun _ =>
      Iff.trans InputBall.mem_interiors <| Iff.trans
        ⟨fun ⟨t,h,e⟩=>by obtain ⟨a,m,p,_⟩:=forall₂_exists_right i.matches_inputs t h; exact ⟨a,m,p ▸ e⟩,
         fun ⟨t,h,e⟩=>by obtain ⟨a,m,p,_⟩:=forall₂_exists_left i.matches_inputs t h; exact ⟨a,m,p.symm ▸ e⟩⟩
        DiskReading.slotInteriors_mem.symm
    rw [u]; exact f.valid.compact

end InputTensor

/-- All arities, same `SignedMovie.Realizes`. -/
def RepresentsMap {L} {X : FilteredComplex} (b : ClosedTangles.RealizedComplex X)
    (r : List InputBall)
    (z : LinkPresentation L) (sh : FramedSheet)
    (a : FilteredMap X z.complex) :=
  ∃ i, BallEvaluation.RepresentsMap z.cone r sh i ∧ SignedMovie.Realizes b z.realization i a

end

end OAI.Geometry.Skein.TangleMovie.NormalizedEvaluation

/-! ## Calculation in mixed coordinates -/

namespace OAI.Geometry.Skein.TangleMovie.NormalizedEvaluation

noncomputable section
open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles Projection Projection.BallEvaluation
open Skein MovieEvaluation BallOperations
open OAI.Geometry.Skein.DiskReading (Filling IndexedFilling includeLabel Slot EvaluationLaws)
open SignedMovie

variable {F : ComplexFamily} (C : MovieMaps F) (h : MovieLaws C)
variable {l : List FramedLink} {L : FramedLink}

/-- Ordered tensor of the baseline labels (before gauge). -/
abbrev inputTensor (x : CycleList (chainFamily F) l) : Homology (tensorList (chainFamily F) l) :=
  Homology.cycleClass _ _ x.isCycle

lemma inputTensor_cons (i : CycleList (chainFamily F) l)
    (t : Slot (C.ballOperations h Movie.EventMaps.standard valid_standardEnvironment)) :
    inputTensor (.cons (C.slotCycle h Movie.EventMaps.standard valid_standardEnvironment t) i) =
    Homology.pair _ _ (DiskReading.includeLabel _ t.link t.deg t.label) (inputTensor i) := by
  have k :
      DiskReading.includeLabel (C.ballOperations h Movie.EventMaps.standard valid_standardEnvironment) t.link
        t.deg t.label =
      Homology.cycleClass _ _ (C.slotCycle h Movie.EventMaps.standard valid_standardEnvironment t).isCycle :=
    Homology.congr_incl rfl ((chainFamily F _).cycleRep_class _ _).symm
  rw [k]
  exact (Homology.pair_cycleClass ..).symm

theorem evaluation_eq_map_inputTensor {i : CycleList (chainFamily F) l}
    {s : DiskReading.Filling (C.ballOperations h Movie.EventMaps.standard valid_standardEnvironment)
      L}
    {a} (u : C.ComputesEvaluation h Movie.EventMaps.standard valid_standardEnvironment s i a) :
    s.evaluation = (FilteredMap.evaluate (C.ball a)).homologyMap (inputTensor i) := by
  obtain ⟨x, e, t⟩ := u.value
  refine e.trans ?_
  change Homology.incl (chainFamily F L) (i.grade+quantumShift (C.ball a).deg) x =
    (FilteredMap.evaluate (C.ball a)).homologyMap (Homology.cycleClass _ _ i.isCycle)
  rw [FilteredMap.homologyMap_cycleClass]
  exact Homology.congr_incl rfl t.symm

variable {V : GradedSpaces} {v : LabelSystem V}

abbrev complexes (v : LabelSystem V) := chainFamily (evaluationData v).linkHomology

abbrev normalizedInputs {l : List FramedLink} (i : CycleList (complexes v) l) :=
  normalizeHomology ((evaluationData v).inputRepresentatives l).word (inputTensor i)

lemma normalizedInputs_cons (t : Slot (ballData v)) (i : CycleList (complexes v) l) :
    normalizedInputs (v := v) (.cons ((evaluationData v).evaluation.slotCycle
          (evaluationData v).satisfies_laws Movie.EventMaps.standard valid_standardEnvironment
          ((transfer v).mapInput t)) i) =
      Homology.pair _ _ (v.homologyEquiv _ (DiskReading.includeLabel _ _ _ t.label))
        (normalizedInputs (v := v) i) := by
  let k := evaluationData v
  have j : v.homologyEquiv _ (DiskReading.includeLabel _ _ _ t.label) =
      normalizeHomology ((k.representative ((transfer v).mapInput t).link).word)
        (DiskReading.includeLabel (unnormalized v) _ _ ((transfer v).mapInput t).label) :=
    (normalize_transfer v _ (DiskReading.includeLabel _ _ _ t.label)).symm.trans
      (congrArg (normalizeHomology (X := ((v.presentation _).complex)) _) ((transfer v).totalEquiv_incl _ t.label))
  conv_rhs => rw [j]
  exact Eq.trans (congrArg (normalizeHomology (X := (tensorList (complexes v) _)) _)
    (inputTensor_cons k.evaluation k.satisfies_laws i ((transfer v).mapInput t))) (normalizeHomology_pair ..)

variable {u : List (Slot (ballData v))} {r : List InputBall} {X : FilteredComplex}
  {b : ClosedTangles.RealizedComplex X}
    {x : Homology X}

theorem exists_normalizedInputs (a : InputTensor v u r b x) :
    ∃ (l : List FramedLink) (i : CycleList (complexes v) l)
      (y : FilteredMap (tensorList (complexes v) l) X) (c : ClosedMap),
    (evaluationData v).evaluation.MatchesInput (evaluationData v).satisfies_laws
      Movie.EventMaps.standard valid_standardEnvironment (u.map (transfer v).mapInput) i ∧
    InputChanges r ((evaluationData v).inputBalls l (u.map Slot.port)) c ∧
    SignedMovie.Realizes ((evaluationData v).inputRepresentatives l) b c y ∧
    x = y.homologyMap (normalizedInputs (v := v) i) := by
  induction a with
  | nil =>
    refine ⟨[], .nil, _, _, rfl, .nil, Realizes.id _, ?_⟩
    rw [FilteredMap.homologyMap_id]; exact normalizeHomology_unit.symm
  | @cons t z _ _ X _ x _ ih =>
    obtain ⟨l, i, y, c, f, w, g, u⟩ := ih
    let s := v.presentation t.link
    obtain ⟨d, h, k⟩ := s.isComparisonMap_comparison z
    refine ⟨_, _, _, _, f.cons ((transfer v).mapInput t), .cons ⟨rfl, rfl, h⟩ w, k.tensor g, ?_⟩
    conv_rhs => rw [normalizedInputs_cons t i]
    exact (congrArg _ u).trans
      (FilteredMap.homologyMap_tensor (s.comparison z) y (v.homologyEquiv _ (includeLabel _ _ _ t.label)) _).symm

theorem evaluate_normalizedInputs
    {s : DiskReading.Filling (ballData v) L}
    {i : CycleList (complexes v) l} {a}
    (w : (evaluationData v).evaluation.ComputesEvaluation (evaluationData v).satisfies_laws
        Movie.EventMaps.standard valid_standardEnvironment ((transfer v).mapDrawing s) i a)
    {y : FilteredMap (tensorList (complexes v) l) (complexes v L)}
    (m : NormalizedEvaluation.RepresentsMap ((evaluationData v).inputRepresentatives l)
        ((evaluationData v).inputBalls l a.balls) (v.presentation L) a.surface y) :
    v.homologyEquiv L s.evaluation = y.homologyMap (normalizedInputs (v := v) i) := by
  let k := evaluationData v
  obtain ⟨_, i₁, n⟩ := k.sheetMap_spec a
  obtain ⟨_, i₂, p₂⟩ := m
  let u := FilteredMap.evaluate (k.evaluation.ball a)
  have k' : SignedMovie.Realizes _ _ _ (Gauge.normalize _ _ u) := ⟨_, n, rfl⟩
  have g := k'.homotopic p₂ (i₁.unique (k.validSheet a) i₂)
  have h : (transfer v).totalEquiv _ s.evaluation = u.homologyMap (inputTensor i) :=
    ((transfer v).totalEquiv_evaluation _).trans (evaluation_eq_map_inputTensor _ _ w)
  exact (normalize_transfer v _ _).symm.trans <| (congrArg (normalizeHomology (X:=((v.presentation _).complex)) _) h).trans <|
    (normalizeHomology_naturality ..).trans <| LinearMap.congr_fun (FilteredMap.homologyMap_eq g) _

variable {z : LinkPresentation L} {a : FilteredMap X z.complex}
  {f : DiskReading.Filling (ballData v) L}

set_option backward.isDefEq.lazyProjDelta false in

theorem InputTensor.evaluation_eq (d : InputTensor v f.holes r b x)
    (h : NormalizedEvaluation.RepresentsMap b r z f.sheet a) :
    v.presentationEquiv z f.evaluation = a.homologyMap x := by
  let s := v.presentation L
  obtain ⟨_, i, y, c, u, g, j, t⟩ := exists_normalizedInputs d
  obtain ⟨_, w, n⟩ := h
  obtain ⟨_, w', n'⟩ := z.isComparisonMap_comparison s
  obtain ⟨e, h'⟩ := g.earns (d.valid_inputs _) w
  have m : NormalizedEvaluation.RepresentsMap _ _ s _ _ :=
    ⟨_, h'.postcompose e w', (j.comp n).comp n'⟩
  erw [←(transfer v).inputs_mapDrawing] at u
  obtain ⟨q, fits⟩ := u.evaluates
  have k := evaluate_normalizedInputs (v := v) fits (y := (y.thenMap a).thenMap (z.comparison s)) ?_
  · rw [t]
    unfold LabelSystem.presentationEquiv
    erw [LinearEquiv.trans_apply, k, FilteredMap.homologyMap_thenMap (y.thenMap a) (z.comparison s),
        FilteredMap.homologyMap_thenMap y a]
    exact LinearEquiv.apply_symm_apply (s.homologyEquiv z) _
  erw [fits.balls_eq, fits.surface_eq, (transfer v).inputs_mapDrawing, List.map_map]
  exact m

end

end OAI.Geometry.Skein.TangleMovie.NormalizedEvaluation
