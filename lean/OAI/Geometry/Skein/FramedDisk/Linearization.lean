import OAI.Geometry.Skein.FramedDisk.LiftingLabels
import OAI.Geometry.Skein.FramedDisk.Placements

/-!
Shrinking and transport of derivative frames deform a placement to its linear model. Extension of
germs then compares the framed placement diagrams.
-/

namespace OAI.Geometry.Skein.FramedDisk

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory SpatialAlgebra PhasedTangle EnhancedSewing LittleDisks Set Function
  Filter _root_.Topology

universe v u

open CouponArray OAI.Topology.Prism

variable {P Q : Topology.Prism}

lemma extensionProperty : framedPlacements.Ample :=
  fun z i => FramedFamily.exists_of (op_smoothPlacementFamily z.pp i)

abbrev parameter (t : interval) : ℝ := t.val

def secondHalf (t : interval) := max 0 (parameter t * 2 - 1)

lemma piecewiseSmooth_secondHalf (t : P ⟶ interval) :
    PiecewiseSmooth (fun p => secondHalf (t p)) := by
  let r : P ⟶ interval :=
    ⟨fun p => ⟨secondHalf (t p), by
      change 0 ≤ max _ _ ∧ max _ _ ≤ _
      refine ⟨le_max_left .., max_le (by norm_num) ?_⟩
      linarith [show parameter (t p) ≤ 1 from (t p : interval).prop.2]⟩,
    (Topology.AffinePlot.isPL_const P.cell 0).max (((piecewiseLinear t).mul 2).sub (Topology.AffinePlot.isPL_const P.cell 1))⟩
  exact PiecewiseSmooth.via r

def scalePath (d : LogScales) (t : interval) : LinearFrame :=
  scaleEquiv (secondHalf t • d)

lemma scalePath_zero (d) : scalePath d 0 = 1 := by
  have k : secondHalf 0 = 0 := by change max 0 ((0:ℝ)*2-1) = _; norm_num
  rw [scalePath, k, zero_smul, scaleEquiv_zero]

lemma scalePath_one (d) : scalePath d 1 = scaleEquiv d := by
  have k : secondHalf 1 = 1 := by change max 0 ((1:ℝ)*2-1) = _; norm_num
  rw [scalePath, k, one_smul]

lemma scalePath_early (d) {t} (h : parameter t ≤ 1/2) : scalePath d t = 1 := by
  rw [scalePath, secondHalf, max_eq_left (by linarith), zero_smul, scaleEquiv_zero]

lemma scalePath_add (a b t) : scalePath (a+b) t = scalePath a t * scalePath b t := by
  simp only [scalePath, smul_add, scaleEquiv_add]

def canonicalFraming (e : BoxPlacement) : FramingPaths :=
  fun _ => scalePath (centerScales e)

lemma canonicalFraming_refl : canonicalFraming (.refl _) = 1 := by
  funext x t
  rw [canonicalFraming, scalePath, centerScales_refl, smul_zero, scaleEquiv_zero]; rfl

lemma SmoothPlacementFamily.turn {e : P → BoxPlacement} (h : SmoothPlacementFamily e)
    (t : P ⟶ interval) :
    SmoothLinearEquivs (fun x => scalePath (FramedDisk.centerScales (e x)) (t x)) :=
  ((piecewiseSmooth_secondHalf t).smul h.centerScales).scaleEquiv

lemma framedFamily_canonicalFraming {e : P → BoxPlacement} (h : Rectangular e) :
    FramedDisk.FramedFamily e (fun p => canonicalFraming (e p)) := by
  obtain ⟨h, k⟩ := smoothPlacementFamily_axisAligned h
  exact ⟨h, fun _ _ => scalePath_zero _, fun p x => (scalePath_one _).trans
      ((k p).derivEquiv x).symm,
    fun r t _ _ => (h.pull r).turn t⟩

def canonicalInclusion : DecorationMap (Rectangles .plain) framedPlacements where
  mapTag e _ := canonicalFraming e
  one _ := canonicalFraming_refl
  map_admissible h := framedFamily_canonicalFraming h.1
  mapComposition {P _ _ _ e f} _ _ h k p := by
    apply funext; intro x
    apply funext; intro t
    change scalePath (centerScales ((e p).comp (f p))) t = _
    rw [((smoothPlacementFamily_axisAligned h.1).2 p).centerScales_cat
        ((smoothPlacementFamily_axisAligned k.1).2 p)]
    exact scalePath_add ..

variable {ι : Type} (i : ι)

abbrev FrameLoops (ι : Type) := ι → FramePath

structure SupportedLoops (g : FrameLoops ι) : Prop where
  base (j : ι) : g j 0 = 1
  near (j) {t} : 1/2 ≤ parameter t → g j t = 1
  first (t) : g i t = 1
  plotSmooth (j) : SmoothLinearEquivs (g j)

def relativeLoopGroup : Subgroup (FrameLoops ι) where
  carrier := {g | SupportedLoops i g}
  one_mem' := ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => .const _⟩
  mul_mem' := by
    intro a b (ha : SupportedLoops i a) (hb : SupportedLoops i b)
    refine ⟨?_, ?_, ?_, fun j => (ha.plotSmooth j).mul (hb.plotSmooth j)⟩
    · intro j; simp [ha.base, hb.base]
    · intro j t p; simp [ha.near _ p, hb.near _ p]
    · intro t; simp [ha.first,hb.first]
  inv_mem' := by
    intro a (ha : SupportedLoops i a)
    refine ⟨?_, ?_, ?_, fun j => (ha.plotSmooth j).inv⟩
    · intro j; simp [ha.base]
    · intro j t p; simp [ha.near _ p]
    · intro t; simp [ha.first]

lemma supportedLoops (g : relativeLoopGroup i) : SupportedLoops i g.val := g.prop

def loopsDiagram : Decoration where
  Carrier := relativeLoopGroup i
  plots P := {
    carrier := {f | ∀ (Q : Topology.Prism) (r : Q ⟶ P) (t : Q ⟶ interval) (j : ι),
      SmoothLinearEquivs (fun q => (f (r q)).val j (t q))}
    one_mem' := fun _ _ _ _ => .const _
    mul_mem' a b Q r t j := (a Q r t j).mul (b Q r t j)
    inv_mem' a Q r t j := (a Q r t j).inv }
  const _ g _ _ t j := ((supportedLoops i g).plotSmooth j).pull t
  pull r _ a Q s := a Q (s ≫ r)

abbrev MultipleFrames (ι : Type) := framedPlacements.power ι

abbrev FramingTuple (ι : Type) := ι → FramingPaths

def frameLoops (e : BoxPlacement) (g : relativeLoopGroup i) : FramingTuple ι :=
  fun j _ t => scalePath (centerScales e) t * g.val j t

lemma frameLoops_first (e : BoxPlacement) (g : relativeLoopGroup i) (x t) :
    frameLoops i e g i x t = scalePath (centerScales e) t := by
  rw [frameLoops,(supportedLoops i g).first,mul_one]

lemma frameLoops_late (e : BoxPlacement) (g : relativeLoopGroup i) (j x) {t}
    (p : 1/2 ≤ parameter t) :
    frameLoops i e g j x t = scalePath (centerScales e) t := by
  rw [frameLoops, (supportedLoops i g).near j p, mul_one]

lemma frameLoops_one (e : BoxPlacement) : frameLoops i e 1 = fun _ => canonicalFraming e :=
  funext fun _ => funext fun _ => funext fun _ => mul_one _

lemma frameLoops_mul {e f : BoxPlacement} (h : AxisAligned e) (k : AxisAligned f)
    (a b : relativeLoopGroup i) (j) :
    frameLoops i (e.comp f) (b*a) j = composeFramings e (frameLoops i e a j)
      (frameLoops i f b j) := by
  funext x t
  rw [composeFramings]
  rcases le_total (1/2) (parameter t) with p|p
  · rw [frameLoops_late _ _ _ _ _ p, frameLoops_late _ _ _ _ _ p, frameLoops_late _ _ _ _ _ p,
        h.centerScales_cat k,
      scalePath_add]
  · simp only [frameLoops, scalePath_early _ p, one_mul]; rfl

def loopAction : DecorationMap (Rectangles (loopsDiagram i)) (MultipleFrames ι) where
  mapTag := frameLoops i
  one _ := (frameLoops_one i _).trans (funext fun _ => canonicalFraming_refl)
  map_admissible {P _ _ e g} h j := by
    change P → relativeLoopGroup i at g
    obtain ⟨a, b⟩ := smoothPlacementFamily_axisAligned h.1
    refine FramedFamily.mk a ?_ ?_ ?_
    · intro p x; change frameLoops i (e p) (g p) j x _ = _; rw [frameLoops, scalePath_zero, (supportedLoops i _).base, mul_one]
    · intro p x; change frameLoops i (e p) (g p) j x _ = _; rw [frameLoops_late, scalePath_one, (b p).derivEquiv]
      change (1 : ℝ)/2 ≤ 1; norm_num
    · intro Q r t _ _
      exact ((a.pull r).turn t).mul (h.2 _ r t j)
  mapComposition h k p := funext (frameLoops_mul i ((smoothPlacementFamily_axisAligned h.1).2 p)
    ((smoothPlacementFamily_axisAligned k.1).2 p) _ _)

private lemma same {R T : PlacementLabels} {d d' : DecorationMap R T}
    (h : @DecorationMap.mapTag _ _ _ _ d = @DecorationMap.mapTag _ _ _ _ d') : d = d' := by
  cases d; cases d'; cases h; rfl

lemma canonicalInclusion_eq :
    (loopsDiagram i).trivialDecoration.seq (loopAction i) = canonicalInclusion.seq
      (framedPlacements.replicate ι) := by
  apply same
  funext _ _ e _
  exact frameLoops_one i e

lemma loopAction_labelInjective : LabelInjective (loopAction i) := by
  intro e a b h
  change relativeLoopGroup i at a b
  change frameLoops i e a = frameLoops i e b at h
  have k : a = b := by
    apply Subtype.ext; funext j t
    exact mul_left_cancel (a := scalePath (centerScales e) t)
      (congrFun (congrFun (congrFun h j) center) t)
  exact k

/-- Distinguished path is canonical at center. -/
def StandardAtCenter (e : BoxPlacement) (a : FramingTuple ι) :=
  ∀ t, a i center t = scalePath (centerScales e) t

structure NormalizedAffine (e : BoxPlacement) (a : FramingTuple ι) : Prop where
  axisAligned : AxisAligned e
  spot : StandardAtCenter i e a

structure SpatiallyConstant (e : BoxPlacement) (a : FramingTuple ι) :
    Prop extends NormalizedAffine i e a where
  flat (j x) : a j x = a j center

structure StandardAtEnd (e : BoxPlacement) (a : FramingTuple ι) :
    Prop extends SpatiallyConstant i e a where
  frame_on_secondHalf (j) {t} : 1/2 ≤ parameter t → a j center t = scalePath (centerScales e) t

variable {i} {e : P → BoxPlacement} {a : P → FramingTuple ι}

lemma inImage_standardAtEnd (h : InImage (loopAction i) e a) (p) : StandardAtEnd i (e p) (a p) := by
  obtain ⟨g, h, rfl⟩ := h
  exact ⟨⟨⟨(smoothPlacementFamily_axisAligned h.1).2 p, frameLoops_first i (e p) (g p) center⟩,
    fun _ _ => rfl⟩, fun j _ m => frameLoops_late i (e p) (g p) j center m⟩

/-- Residual paths. -/
def relativeFraming (e : BoxPlacement) (a : FramingTuple ι) : FrameLoops ι :=
  fun j t => (scalePath (centerScales e) t)⁻¹ * a j center t

lemma relativeFraming_back (e : BoxPlacement) (a : FramingTuple ι) (j t) :
    scalePath (centerScales e) t * relativeFraming e a j t = a j center t :=
  mul_inv_cancel_left ..

abbrev AdmissibleFrames (e : P → BoxPlacement) (a : P → FramingTuple ι) :=
  ∀ j, FramedDisk.FramedFamily e (fun p => a p j)

lemma relativeFraming_view (h : AdmissibleFrames e a) (r : Q ⟶ P) (t : Q ⟶ interval) (j) :
    SmoothLinearEquivs (fun q => relativeFraming (e (r q)) (a (r q)) j (t q)) :=
  (((h j).smoothPlacementFamily.pull r).turn t).inv.mul ((h j).view r t (.const center))

lemma standardAtEnd_inImage (h : AdmissibleFrames e a) (s : ∀ p, StandardAtEnd i (e p) (a p)) :
    InImage (loopAction i) e a := by
  have k (p) : SupportedLoops i (relativeFraming (e p) (a p)) := by
    constructor
    · intro j; rw [relativeFraming, scalePath_zero, (h j).start, inv_one, mul_one]
    · intro j t m; rw [relativeFraming, (s p).frame_on_secondHalf j m, inv_mul_cancel]
    · intro t; rw [relativeFraming, (s p).spot t, inv_mul_cancel]
    · intro j; exact relativeFraming_view h (const _ p) (𝟙 _) j
  let g p : relativeLoopGroup i := ⟨_, k p⟩
  refine ⟨g, ⟨(h i).smoothPlacementFamily.rect (fun p => (s p).axisAligned),
        fun _ => relativeFraming_view h⟩, ?_⟩
  funext p
  exact funext fun j => funext fun x => funext fun t =>
    (relativeFraming_back (e p) (a p) j t).trans (congrFun ((s p).flat j x).symm t)

lemma tick_mem (t) : 0 ≤ parameter t ∧ parameter t ≤ 1 := t.prop

def reparam (s t : interval) : interval :=
  ⟨min (min (parameter t * 2) (parameter t + parameter s)) 1,
    le_min (le_min (by linarith [tick_mem t]) (by linarith [tick_mem t, tick_mem s]))
      (by norm_num),
    min_le_right _ _⟩

def reparamMap (s t : P ⟶ interval) : P ⟶ interval :=
  ⟨fun p => reparam (s p) (t p),
    (((piecewiseLinear t).mul 2).min ((piecewiseLinear t).add (piecewiseLinear s))).min (Topology.AffinePlot.isPL_const P.cell 1)⟩

lemma reparam_ge (s t) : parameter t ≤ parameter (reparam s t) :=
  le_min (le_min (by linarith [tick_mem t]) (by linarith [tick_mem s])) (tick_mem t).2

lemma reparam_begin (t) : reparam 0 t = t :=
  Subtype.ext (le_antisymm
    ((min_le_left ..).trans ((min_le_right ..).trans (add_zero _).le)) (reparam_ge ..))

lemma reparam_zero (s) : reparam s 0 = 0 :=
  Subtype.ext (le_antisymm
    ((min_le_left ..).trans ((min_le_left ..).trans (zero_mul _).le)) (reparam_ge ..))

lemma reparam_one (s) : reparam s 1 = 1 :=
  Subtype.ext (le_antisymm (tick_mem _).2 (reparam_ge s 1))

lemma reparam_end {t} (m : 1/2 ≤ parameter t) : reparam 1 t = 1 := by
  apply Subtype.ext
  change min (min _ (parameter t + 1)) 1 = 1
  exact min_eq_right (le_min (by linarith) (by linarith))

def reverseTime : interval ⟶ interval :=
  interpolationMap (const interval 1) (const interval 0) (𝟙 _)

lemma reverseTime_zero : reverseTime 0 = 1 := interpolation_zero ..

lemma reverseTime_one : reverseTime 1 = 0 := interpolation_one ..

lemma radialScale_center (s) : radialScale center s = center :=
  embedded.injective (by rw [coords_radialScale, center_zero, smul_zero])

def normalizeFraming (e : BoxPlacement) (a : FramingTuple ι) (s : interval) : FramingTuple ι :=
  fun j x t => scalePath (centerScales e) t * (scalePath (centerScales e) (reparam s t))⁻¹ *
    a j (radialScale x (reverseTime s)) (reparam s t)

lemma normalizeFraming_begin (e : BoxPlacement) (a : FramingTuple ι) :
    normalizeFraming e a 0 = a := by
  funext j x t
  rw [normalizeFraming, reparam_begin, reverseTime_zero, radialScale_one, mul_inv_cancel, one_mul]

lemma NormalizedAffine.normalizeFraming {e : BoxPlacement} {a} (h : NormalizedAffine i e a) (s) :
    NormalizedAffine i e (normalizeFraming e a s) := by
  refine ⟨h.axisAligned, fun t => ?_⟩
  rw [FramedDisk.normalizeFraming, radialScale_center, h.spot _, inv_mul_cancel_right]

lemma StandardAtEnd.normalizeFraming {e : BoxPlacement} {a} (h : StandardAtEnd i e a) (s) :
    StandardAtEnd i e (FramedDisk.normalizeFraming e a s) := by
  refine ⟨⟨h.toNormalizedAffine.normalizeFraming s, fun j x => ?_⟩, ?_⟩
  · funext t; rw [FramedDisk.normalizeFraming, FramedDisk.normalizeFraming, radialScale_center, h.flat]
  · intro j t m; rw [FramedDisk.normalizeFraming, radialScale_center, h.frame_on_secondHalf j (m.trans (reparam_ge s t)),
      inv_mul_cancel_right]

lemma AdmissibleFrames.normalizeFraming (h : AdmissibleFrames e a) (k : ∀ p, AxisAligned (e p))
    (s : P ⟶ interval) :
    AdmissibleFrames e (fun p => FramedDisk.normalizeFraming (e p) (a p) (s p)) := by
  intro j
  refine ⟨(h j).smoothPlacementFamily, fun p x => ?_, fun p x => ?_, ?_⟩
  · change FramedDisk.normalizeFraming _ _ _ _ _ _ = _
    rw [FramedDisk.normalizeFraming, reparam_zero, (h j).start, mul_inv_cancel, mul_one]
  · change FramedDisk.normalizeFraming _ _ _ _ _ _ = _
    rw [FramedDisk.normalizeFraming, reparam_one, (h j).finish, mul_inv_cancel, one_mul, (k p).derivEquiv,
        (k p).derivEquiv]
  · intro Q r t x hx
    let t' := reparamMap (r ≫ s) t
    have d := (h j).smoothPlacementFamily.pull r
    exact ((d.turn t).mul (d.turn t').inv).mul ((h j).view r t'
        (hx.radialScale (r ≫ s ≫ reverseTime)))

lemma normalizeFraming_end (h : AdmissibleFrames e a) {p} (k : NormalizedAffine i (e p) (a p)) :
    StandardAtEnd i (e p) (normalizeFraming (e p) (a p) 1) := by
  refine ⟨⟨k.normalizeFraming 1, fun j x => ?_⟩, ?_⟩
  · funext t; rw [normalizeFraming, normalizeFraming, reverseTime_one, radialScale_zero, radialScale_zero]
  · intro j t m
    rw [normalizeFraming, reparam_end m, scalePath_one, (h j).finish, k.axisAligned.derivEquiv,
        inv_mul_cancel_right]

lemma AdmissibleFrames.pull (h : AdmissibleFrames e a) (r : Q ⟶ P) :
    AdmissibleFrames (fun q => e (r q)) (fun q => a (r q)) :=
  fun j => (h j).pull r

def PointwiseNormalized (i : ι) : LabelCondition (MultipleFrames ι) :=
  fun e a => ∀ p, NormalizedAffine i (e p) (a p)

lemma pointwiseNormalized (i : ι) : HasLiftingProperty (loopAction i) (PointwiseNormalized i) := by
  apply (HasLiftingProperty.inImage _).of_homotopy normalizeFraming
  intro P e a h k
  change AdmissibleFrames e a at h
  have d (p) := (k p).axisAligned
  have g := (h.pull (fst _ interval)).normalizeFraming (fun _ => d _) (snd _ _)
  exact ⟨fun _ => normalizeFraming_begin .., g,
    fun r => standardAtEnd_inImage g (fun z => (inImage_standardAtEnd r _).normalizeFraming _),
    standardAtEnd_inImage (h.normalizeFraming d (const P 1)) (fun p => normalizeFraming_end h (k p))⟩

def actOnFrames (e : BoxPlacement) (g : FramingPaths) (a : FramingTuple ι) : FramingTuple ι :=
  fun j => composeFramings e g (a j)

lemma AdmissibleFrames.actOnFrames (h : AdmissibleFrames e a) {f : P → BoxPlacement}
    {g : P → FramingPaths}
    (k : FramedDisk.FramedFamily f g) :
    AdmissibleFrames (fun p => (f p).comp (e p)) (fun p => actOnFrames (f p) (g p) (a p)) :=
  fun j => k.cat (h j)

lemma actOnFrames_idle (a : FramingTuple ι) : actOnFrames (.refl _) 1 a = a :=
  funext fun _ => funext fun _ => funext fun _ => mul_one _

lemma actOnFrames_inImage (h : InImage (loopAction i) e a)
    {f : P → BoxPlacement} (k : Rectangular f) :
    InImage (loopAction i) (fun p => (f p).comp (e p))
      (fun p => actOnFrames (f p) (canonicalFraming (f p)) (a p)) := by
  obtain ⟨g, ⟨s, t⟩, rfl⟩ := h
  change P → relativeLoopGroup i at g
  refine ⟨g, ⟨k.seq s, t⟩, funext fun p => ?_⟩
  funext j
  have m :=
    frameLoops_mul i ((smoothPlacementFamily_axisAligned k).2 p)
      ((smoothPlacementFamily_axisAligned s).2 p) 1 (g p) j
  rw [mul_one, frameLoops_one] at m
  exact m

open CylinderMovie

def Compress (ι : Type) (n : ℕ) : LabelDeformation (MultipleFrames ι) where
  unary C _ _ t := iterateUnary (C.op t) n
  label C _ a t :=
    let f := (iterateUnary (C.op t) n).placements ()
    actOnFrames f (canonicalFraming f) a

def LocallyNormalized (i : ι) : LabelCondition (MultipleFrames ι) :=
  fun e a =>
    (∀ p, StandardAtCenter i (e p) (a p)) ∧ (∀ᶠ z in 𝓝 0, ∀ p, AgreesAffineAt (e p)
        (centerScales (e p)) z)

variable {b : P → Signature}

lemma ShrinkFamily.rect_iterateUnary (C : ShrinkFamily b) (n : ℕ) :
    Rectangular (fun z : P.prod interval =>
      (iterateUnary ((C.get (left z)).op (right z)) n).placements ()) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    simp only [iterateUnary, nest_e]
    exact ih.seq C.rect

lemma compress_ok (C : ShrinkFamily b) (n : ℕ) (ha : AdmissibleFrames e a)
    (h : ∀ p, StandardAtCenter i (e p) (a p))
    (k : ∀ p z, AgreesAffineAt (e p) (centerScales (e p))
        (coordMap (((C.get p).pow n).placements ()) z)) :
    (Compress ι n).Deforms C e a (loopAction i) (PointwiseNormalized i) := by
  have m := C.rect_iterateUnary n
  refine ⟨?_, iterateUnary_plotSmooth C.plotSmooth n, (ha.pull (fst _ interval)).actOnFrames
      (framedFamily_canonicalFraming m),
    fun r => actOnFrames_inImage (r.pull (fst _ interval)) m, ?_⟩
  · intro p
    change iterateUnary ((C.get p).op 0) n = _ ∧
      actOnFrames ((iterateUnary ((C.get p).op 0) n).placements ()) (canonicalFraming ((iterateUnary ((C.get p).op 0) n).placements ())) (a p) = a p
    rw [ShrinkHomotopy.start, iterateUnary_id]
    refine ⟨rfl, ?_⟩
    change actOnFrames (.refl _) (canonicalFraming (.refl _)) _ = _
    rw [canonicalFraming_refl, actOnFrames_idle]

  · intro p
    let f := ((C.get p).pow n).placements ()
    have j : AxisAligned f := (smoothPlacementFamily_axisAligned m).2 (pair p 1)
    have fix : f.f center = center := embedded.injective (by
      rw [show f = _ from rfl, ShrinkHomotopy.pow_coords, center_zero, smul_zero])
    have g := labelInjective_cat j (f := e p) (fun z _ => k p z)
    refine ⟨g.1, fun t => ?_⟩
    change a p i (f.f center) t * scalePath (centerScales f) t =
      scalePath (centerScales (f.comp (e p))) t
    rw [fix, h p t, g.2, scalePath_add]

lemma locallyNormalized (i : ι) : HasLiftingProperty (loopAction i) (LocallyNormalized i) := by
  apply (pointwiseNormalized i).of_eventual_deformation atTop (Compress ι)
  rintro P b C e a h ⟨s, k⟩
  have l : Tendsto coords (𝓝 center) (𝓝 0) := center_zero ▸ embedded.continuous.tendsto center
  filter_upwards [ShrinkHomotopy.eventually_radius_subset _ (l k)] with n m
  exact compress_ok C n h s (fun p z =>
    m ((C.get p).pow_small n (mem_range_self (fromCoords z))) p)

abbrev LocalMap := Axis → Axis

abbrev GermPath := interval → LocalMap

structure RegularGermFamily (f : P → LocalMap) : Prop where
  smoothFamilyOn : SmoothFamilyOn {0} f
  zero (p) : f p 0 = 0
  diff (p) : Bijective (fderiv ℝ (f p) 0)

abbrev overTime {X : Type} (f : P → interval → X) (z : P.prod interval) :=
  f (left z) (right z)

abbrev GermExtender := (c : Signature) → GermPath → interval → Unary c c

structure ExtendsGerms (f : P → GermPath)
    (g : ∀ p, interval → Unary (b p) (b p)) : Prop where
  plotSmooth : InsertionPlot (fun z : P.prod interval => g (left z) (right z))
  start (p) : g p 0 = selfOp (b p)
  const : (∀ p t, f p t = f p 0) → ∀ p t, g p t = selfOp (b p)
  fix (p t) : ((g p t).placements ()).f center = center
  extendsGerms : ∀ᶠ z in 𝓝 0, ∀ p t,
    f p 0 (coordMap ((g p t).placements ()) z) = f p t z

/-- Uniform extension of paths of pointed germs (at 0) to unary ops. -/
def HasGermExtension : Prop :=
  ∃ (K : Type) (l : Filter K) (_ : l.NeBot) (R : K → GermExtender),
    ∀ {P : Topology.Prism} (f : P → GermPath) (b : P → Signature),
      RegularGermFamily (overTime f) → BackgroundPlot b →
      ∀ᶠ k in l, ExtendsGerms f (fun p => R k (b p) (f p))

def linearPart (e : BoxPlacement) (g : FramingPaths) (t : interval) :=
  derivEquiv e center * ((g center t)⁻¹ * scalePath (centerScales e) t)

def nonlinearPart (e : BoxPlacement) (z : Axis) :=
  coordMap e z - coordMap e 0 - derivEquiv e center (coords (fromCoords z))

def linearize (e : BoxPlacement) (g : FramingPaths) (t : interval) (z : Axis) : Axis :=
  linearPart e g t z + (1 - parameter t) • nonlinearPart e z

section
variable {e : BoxPlacement} {g : FramingPaths}

lemma linearize_zero (t) : linearize e g t 0 = 0 := by
  simp [linearize, nonlinearPart, coords_fromCoords zero_in]

lemma linearize_base (h : g center 0 = 1) {z} (m : z ∈ unitBall) :
    linearize e g 0 z = coordMap e z - coordMap e 0 := by
  rw [linearize, linearPart, h, inv_one, scalePath_zero, mul_one, mul_one, show parameter 0 =
      0 from rfl,
    sub_zero, one_smul, nonlinearPart, coords_fromCoords m, add_sub_cancel]

lemma linearize_final (h : g center 1 = derivEquiv e center) (z) :
    linearize e g 1 z = scaleEquiv (centerScales e) z := by
  rw [linearize, linearPart, h, mul_inv_cancel_left, scalePath_one, show parameter 1 = 1 from rfl,
    sub_self, zero_smul, add_zero]

lemma nonlinearPart_axisAligned (h : AxisAligned e) (z) : nonlinearPart e z = 0 := by
  have k := h _ (coords_mem (fromCoords z))
  rw [AgreesAffineAt, coordMap_coords] at k
  change coordMap e z = _ at k
  rw [nonlinearPart, h.derivEquiv, k, add_sub_cancel_left, sub_self]

lemma linearize_axisAligned (h : AxisAligned e) (k : ∀ t, g center t = scalePath (centerScales e) t)
    (t) :
    linearize e g t = linearize e g 0 := by
  funext z
  simp only [linearize, linearPart, k, inv_mul_cancel, mul_one, nonlinearPart_axisAligned h,
      smul_zero]

lemma nonlinearPart_diff (e : BoxPlacement) :
    HasFDerivAt (nonlinearPart e) (0 : MatrixEnd) 0 := by
  have d := derivEquiv_diff e center
  rw [center_zero] at d
  have k := (d.sub_const (coordMap e 0)).sub (cl (derivEquiv e center)).hasFDerivAt
  rw [sub_self] at k
  refine k.congr_of_eventuallyEq ?_
  filter_upwards [unitBall_open.mem_nhds zero_in] with z mz
  rw [nonlinearPart, coords_fromCoords mz]; rfl

lemma linearize_diff (e : BoxPlacement) (g : FramingPaths) (t : interval) :
    HasFDerivAt (linearize e g t) (cl (linearPart e g t)) 0 := by
  have h := (cl (linearPart e g t)).hasFDerivAt.add
    ((nonlinearPart_diff e).const_smul (1 - parameter t))
  rw [smul_zero, add_zero] at h
  exact h

end

lemma nonlinearPart_smoothFamilyOn (h : SmoothPlacementFamily e) :
    SmoothFamilyOn unitBall (fun p => nonlinearPart (e p)) := by
  have k := ((h.smoothFamilyOn.sub (.base (h.smoothFamilyOn.eval_const zero_in))).sub
    ((SmoothFamilyOn.base (h.jets (.const center)).clm).apply SmoothFamilyOn.space))
  exact k.cong_open unitBall_open (fun p z m => by rw [nonlinearPart, coords_fromCoords m]; rfl)

lemma FramedFamily.linearPart {g : P → FramingPaths} (h : FramedDisk.FramedFamily e g)
    (t : P ⟶ interval) :
    SmoothLinearEquivs (fun p => linearPart (e p) (g p) (t p)) :=
  (h.smoothPlacementFamily.jets (.const center)).mul
    ((h.view (𝟙 _) t (.const center)).inv.mul (h.smoothPlacementFamily.turn t))

lemma FramedFamily.cut {g : P → FramingPaths} (h : FramedDisk.FramedFamily e g) (t : P ⟶ interval) :
    RegularGermFamily (fun p => linearize (e p) (g p) (t p)) := by
  refine ⟨?_, fun _ => linearize_zero _, ?_⟩
  · have l : PiecewiseSmooth (fun p => 1 - parameter (t p)) :=
      (PiecewiseSmooth.via t).post (fun x : ℝ => 1 - x) (contDiff_const.sub contDiff_id)
    exact (((SmoothFamilyOn.base (h.linearPart t).clm).apply SmoothFamilyOn.space).add
      ((SmoothFamilyOn.base l).smul (nonlinearPart_smoothFamilyOn h.smoothPlacementFamily))).mono (singleton_subset_iff.mpr zero_in)
  · intro p
    rw [(linearize_diff ..).fderiv]
    exact (FramedDisk.linearPart ..).bijective

def minTime (s t : interval) : interval :=
  ⟨min (parameter s) (parameter t), le_min (tick_mem s).1 (tick_mem t).1,
    (min_le_left ..).trans (tick_mem s).2⟩

def accelerate (s t : P ⟶ interval) : P ⟶ interval :=
  ⟨fun p => minTime (s p) (t p), (piecewiseLinear s).min (piecewiseLinear t)⟩

lemma minTime_zero (s) : minTime s 0 = 0 := Subtype.ext (min_eq_right (tick_mem s).1)

lemma minTime_one (s) : minTime s 1 = s := Subtype.ext (min_eq_left (tick_mem s).2)

lemma zero_minTime (s) : minTime 0 s = 0 := Subtype.ext (min_eq_left (tick_mem s).1)

lemma one_minTime (s) : minTime 1 s = s := Subtype.ext (min_eq_right (tick_mem s).2)

abbrev UnaryPath (c : Signature) := interval → Unary c c

def derivativePath {c : Signature} (g : UnaryPath c) (s : interval) : FramingPaths :=
  fun x t => derivEquiv ((g (minTime s t)).placements ()) x

def transportFrames {c : Signature} (g : UnaryPath c) (s : interval) (a : FramingTuple ι) :=
  actOnFrames ((g s).placements ()) (derivativePath g s) a

lemma transportFrames_idle {c : Signature} (g : UnaryPath c) (s) (a : FramingTuple ι)
    (h : ∀ t, g (minTime s t) = selfOp c) :
    transportFrames g s a = a := by
  have k := h 1; rw [minTime_one] at k
  have j : derivativePath g s = 1 := by
    funext x t
    rw [derivativePath, h]
    exact derivEquiv_refl x
  rw [transportFrames, j, k]
  exact actOnFrames_idle _

lemma ExtendsGerms.derivativePath {f : P → GermPath} {g : ∀ p, UnaryPath (b p)}
    (h : ExtendsGerms f g) :
    FramedDisk.FramedFamily (fun z : P.prod interval => (g (left z) (right z)).placements ())
      (fun z => derivativePath (g (left z)) (right z)) := by
  have d := op_smoothPlacementFamily h.plotSmooth ()
  refine ⟨d, ?_, ?_, ?_⟩
  · intro p x; rw [_root_.OAI.Geometry.Skein.FramedDisk.derivativePath, minTime_zero, h.start]; exact derivEquiv_refl _
  · intro p x; rw [_root_.OAI.Geometry.Skein.FramedDisk.derivativePath, minTime_one]
  · intro Q r t x hx
    exact (d.pull (liftProd (r ≫ fst _ _) (accelerate (r ≫ snd _ _) t))).jets hx

lemma transportFrames_finished {g : ∀ p, UnaryPath (b p)} (h : AdmissibleFrames e a)
    (k : ExtendsGerms (fun p => linearize (e p) (a p i)) g) :
    LocallyNormalized i (fun p => ((g p 1).placements ()).comp (e p))
      (fun p => transportFrames (g p) 1 (a p)) := by
  let f p t := ((g p t).placements ()).comp (e p)
  have z (p t) : coordMap (f p t) 0 = coordMap (e p) 0 := by
    rw [← center_zero]
    unfold f
    rw [coordMap_cat, comp_apply, coordMap_coords, k.fix]
  have H : ∀ᶠ z in 𝓝 0, ∀ p t,
      coordMap (f p t) z = linearize (e p) (a p i) t z + coordMap (e p) 0 := by
    filter_upwards [k.extendsGerms] with z m p t
    rw [← m p t, linearize_base ((h i).start p center) (coordMap_mem ..), sub_add_cancel]
    rw [show f p t = _ from rfl, coordMap_cat, comp_apply]

  have L : ∀ᶠ x in 𝓝 0, ∀ p, AgreesAffineAt (f p 1) (centerScales (e p)) x := by
    filter_upwards [H] with x m p
    rw [AgreesAffineAt, z, m p 1, linearize_final ((h i).finish p center), add_comm]
  have l p : centerScales (f p 1) = centerScales (e p) :=
    agreesAffineAt_centerScales (L.mono (fun _ k => k p))
  refine ⟨?_, L.mono fun x m p => ?_⟩
  · intro p t
    have K : derivEquiv (f p t) center = linearPart (e p) (a p i) t := by
      apply linearFrame_ext
      rw [derivEquiv_eq, center_zero]
      exact (((linearize_diff ..).add_const _).congr_of_eventuallyEq
        (H.mono fun _ m => m p t)).fderiv
    unfold f at K
    rw [derivEquiv_cat, k.fix, linearPart] at K
    change a p i (((g p 1).placements ()).f center) t * derivativePath (g p) 1 center t =
      scalePath (centerScales (f p 1)) t
    rw [k.fix, derivativePath, one_minTime, mul_left_cancel K, mul_inv_cancel_left, l]
  · change AgreesAffineAt (f p 1) (centerScales (f p 1)) x
    rw [l]; exact m p

def linearizationDeformation (i : ι) (R : GermExtender) : LabelDeformation (MultipleFrames ι) where
  unary _ e a := R _ (linearize e (a i))
  label {b} _ e a t := transportFrames (R b (linearize e (a i))) t a

lemma linearizationDeformation_ok (C : ShrinkFamily b) (R : GermExtender) (h : AdmissibleFrames e a)
    (k : ExtendsGerms (fun p => linearize (e p) (a p i)) (fun p => R (b p)
          (linearize (e p) (a p i)))) :
    (linearizationDeformation i R).Deforms C e a (loopAction i) (LocallyNormalized i) := by
  let g (p) := R (b p) (linearize (e p) (a p i))
  refine ⟨fun p => ⟨k.start p, transportFrames_idle (g p) 0 _ (fun t => ?_)⟩,
    k.plotSmooth, (h.pull (fst _ interval)).actOnFrames k.derivativePath, ?_, transportFrames_finished h k⟩
  · rw [zero_minTime]; exact k.start p
  · intro r
    have idle (p t) : g p t = selfOp _ :=
      k.const (fun p => linearize_axisAligned (inImage_standardAtEnd r p).axisAligned (inImage_standardAtEnd r p).spot)
        p t
    have e₁ : (linearizationDeformation i R).slot C e a = (fun z => e (left z)) := by
      funext z
      change ((g (left z) (right z)).placements ()).comp (e (left z)) = _
      rw [idle]; rfl
    have e₂ : (linearizationDeformation i R).labelFamily C e a = (fun z => a (left z)) :=
      funext fun z => transportFrames_idle (g _) _ _ (fun _ => idle _ _)
    rw [e₁, e₂]
    exact r.pull (fst _ interval)

lemma reach (m : HasGermExtension) (i : ι) :
    HasLiftingProperty (loopAction i) (AdmissibleFramesTag (MultipleFrames ι)) := by
  obtain ⟨_, l, _, R, m⟩ := m
  apply (locallyNormalized i).of_eventual_deformation l (fun k => linearizationDeformation i (R k))
  intro P b C e a h _
  change AdmissibleFrames e a at h
  exact (m _ _ (((h i).pull (fst P interval)).cut (snd _ _)) C.sig).mono
    (fun k => linearizationDeformation_ok C (R k) h)

/-- Framings via germ extension. -/
def HasGermExtension.framingComparison (m : HasGermExtension) (k : HasShrinkFamilies) :
    FramingComparison where
  T := framedPlacements
  extensionProperty := extensionProperty
  canonicalFraming := canonicalInclusion
  compares _ h :=
    ⟨loopsDiagram h.some, loopAction h.some, canonicalInclusion_eq h.some, (reach m h.some).weightFullyFaithful k (loopAction_labelInjective _)⟩

end

end OAI.Geometry.Skein.FramedDisk
