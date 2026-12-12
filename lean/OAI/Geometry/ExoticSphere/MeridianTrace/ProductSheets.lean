import OAI.Geometry.Skein.Cylinder.DisjointUnion
import OAI.Geometry.Skein.SeamNormalization.MeridianCoordinates
import OAI.Geometry.Skein.SewingOperations

/-!
Pulling a surface configuration back to its product with the circle gives the meridian strands and
product tangles.
-/

/-! ## Product sheets -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MeridianTrace

open Manifold.Gluing Manifold.Cutting Set Function
open Skein Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily

abbrev meridianObject (Y : Manifold.Collars.OrientedManifold 2) : PhasedSite .bare :=
  closedSite .bare (SeamNormalization.circleProduct Y)

variable {X Y Z : Manifold.Collars.OrientedManifold 2}

def rescaleHeight (t : OpenUnit) : Band :=
  ⟨2*t.val-1, by constructor <;> linarith [t.2.1, t.2.2]⟩

abbrev meridianCylinder (Y : Manifold.Collars.OrientedManifold 2) :=
  (meridianObject Y).movieDomain.toOpenManifold

def meridianProjection (Y : Manifold.Collars.OrientedManifold 2)
    (z : (SeamNormalization.circleProduct Y).X × OpenUnit) :
    Y.X × Band :=
  (z.1.1, rescaleHeight z.2)

theorem rescaleHeight_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
      Manifold.Orientation.bandOrientation rescaleHeight :=
  Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_pos_val.comp
    (Manifold.Orientation.positive_real (f := fun x => 2*x - 1) (by fun_prop)
      (fun _ => by rw [deriv_sub_const, deriv_const_mul_field, deriv_id'']; norm_num)))

abbrev meridianSmooth (Y : Manifold.Collars.OrientedManifold 2) :=
  (SeamNormalization.circleProduct Y).toOpenManifold

private theorem rescaleHeight_here (t) : LocalDiffeoAt openUnitInterval openBand rescaleHeight t :=
  rescaleHeight_pos.regular t

theorem smooth_meridianProjection (Y : Manifold.Collars.OrientedManifold 2) (z) :
    SmoothAt (meridianCylinder Y) (cylinder Y) (meridianProjection Y) z :=
  (smoothAt_fst (A := meridianSmooth Y)).fst.pair ((rescaleHeight_here _).smoothAt.comp
      smoothAt_snd)

private theorem smooth_projection (Y : Manifold.Collars.OrientedManifold 2) (z) :
    SmoothAt (meridianCylinder Y) (Y.toOpenManifold.prod openUnitInterval)
      (Prod.map Prod.fst id) z :=
  (smoothAt_fst (A := meridianSmooth Y)).fst.pair smoothAt_snd

private theorem drop_surj (Y : Manifold.Collars.OrientedManifold 2) (z) :
    Surjective (derivAt (meridianCylinder Y) (Y.toOpenManifold.prod openUnitInterval)
        (Prod.map Prod.fst id) z) := by
  let i : Y.X × OpenUnit → (meridianCylinder Y).X := fun x => ((x.1, z.1.2), x.2)
  have h : SmoothAt (Y.toOpenManifold.prod openUnitInterval) (meridianCylinder Y) i (z.1.1, z.2) :=
    (smoothAt_fst.pair (smoothAt_const _)).pair smoothAt_snd
  intro x
  exact ⟨_, DFunLike.congr_fun
    (((smooth_projection Y z).d_comp h).symm.trans d_id) x⟩

theorem meridianProjection_surj (Y : Manifold.Collars.OrientedManifold 2) (z) :
    Surjective (derivAt (meridianCylinder Y) (cylinder Y) (meridianProjection Y) z) := by
  have h :
      LocalDiffeoAt (Y.toOpenManifold.prod openUnitInterval) (cylinder Y)
        (Prod.map id rescaleHeight) (Prod.map Prod.fst id z) :=
    localDiffeoAt_id.prod (rescaleHeight_here _)
  rw [show meridianProjection Y = (Prod.map id rescaleHeight) ∘ Prod.map Prod.fst id from rfl,
    h.smoothAt.d_comp (smooth_projection Y z)]
  exact h.bij.2.comp (drop_surj Y z)

private theorem bare_phase_one {n} {A : OpenManifold n} {w : Frame A} {s} :
    CompatiblePhase .bare w s 1 :=
  ⟨fun _ => rfl, fun _ _ _ => continuousWithinAt_const, by simp⟩

private def pullFraming (p : Configuration Y) : (meridianObject Y).site.obj :=
  ofRegularFrameAt (w := pullFrame (meridianSmooth Y) Prod.fst p.w)
    (fun z => (regularFrameAt_spot p _).pull_submersion smoothAt_fst (by
      change Surjective (derivAt (Y.toOpenManifold.prod Manifold.Surface.smoothCircle)
          Y.toOpenManifold Prod.fst z)
      rw [d_fst]
      exact fun x => ⟨(x, 0), rfl⟩))
    ⟨⟨1/2, by norm_num⟩, fun z => isEmptyElim (show (OpenManifold.empty 2).X from z.1)⟩
    ⟨_, (spot_compact p).prod isCompact_univ, by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨fun h => hz (pullFrame_mono (b' := 0) h), trivial⟩⟩

def meridianWire (p : Configuration Y) : EnhancedSewing.PhasedTangle (meridianObject Y) where
  tangle := pullFraming p
  phase := 1
  compatiblePhase := bare_phase_one
  collar := ⟨⟨1/2, by norm_num⟩, by intros; rfl⟩
  compactSupport := by simp

lemma meridianWire_w (p : Configuration Y) :
    (meridianWire p).tangle.w = pullFrame (meridianSmooth Y) Prod.fst p.w := rfl

variable {p q : Configuration Y}

/-- Pulled-back frame of a tangle. -/
def Layer (a : CylinderTangle p q) : Frame (meridianCylinder Y) :=
  pullFrame (meridianCylinder Y) (B := cylinder Y) (meridianProjection Y) a.w

theorem regular_layer (a : CylinderTangle p q) (z) :
    RegularFrameAt (meridianCylinder Y) (Layer a) z :=
  (regularFrameAt_tangle a _).pull_submersion (smooth_meridianProjection Y z)
    (meridianProjection_surj Y z)

/-- If the shadow hits a point with straight frame, the sheet's frame at this point is the
pullback from the corresponding thread. -/
theorem fromMeridianWire (a : CylinderTangle p q) (r : Configuration Y) (z)
    (h : a.w (meridianProjection Y z) = pullFrame (cylinder Y) Prod.fst r.w
        (meridianProjection Y z)) :
    Layer a z = ((meridianWire r).tangle.w z.1).comp (.fst ..) := by
  refine (pullFrame_mono (A := meridianCylinder Y) (B := cylinder Y) (x := z)
      (f := meridianProjection Y)
    (b := a.w) (b' := pullFrame (cylinder Y) Prod.fst r.w) h).trans (((smooth_meridianProjection Y z).pullFrame_comp smoothAt_fst _).trans ?_)
  exact ((smoothAt_fst (A := meridianSmooth Y) (B := openUnitInterval) (z := z)).pullFrame_comp
      smoothAt_fst r.w).symm.trans
    (pullFrame_fst _ _)

open Skein.Cylinder Skein.PhasedTangle in
theorem exists_boundary_collar (a : CylinderTangle p q) :
    ∃ d : OpenUnit,
      (∀ x (t : OpenUnit), t < d → a.w (x, ClosedBand.innerLeft t) =
        pullFrame (cylinder Y) Prod.fst p.w (x, ClosedBand.innerLeft t)) ∧
      (∀ x (t : OpenUnit), t < d → a.w (x, ClosedBand.innerRight t) =
        pullFrame (cylinder Y) Prod.fst q.w (x, ClosedBand.innerRight t)) := by
  obtain ⟨d, hd⟩ := a.collar
  let u := disjointUnion (unphasedBoundary p) (unphasedBoundary q)
  have h (z) (hz : z.2 < d) :
      MatchesBoundary Y.cylinder u.field (makeField a.w 1) z :=
    MatchesBoundary.sep.mpr ⟨hd z hz, (congrFun u.u_one z.1).symm⟩
  exact ⟨d, fun x t ht =>
      congrArg Fiber.frame ((fromBoundary_inl (unphasedBoundary p) (unphasedBoundary q) _ x t).mp (h _ ht)),
    fun x t ht =>
      congrArg Fiber.frame ((fromBoundary_inr (unphasedBoundary p) (unphasedBoundary q) _ x t).mp (h _ ht))⟩

theorem boundary_layer (a : CylinderTangle p q) :
    HasBoundary (meridianObject Y).piece (meridianWire p).tangle (meridianWire q).tangle
      (Layer a) := by
  obtain ⟨d, l, r⟩ := exists_boundary_collar a
  have d0 := d.2.1
  have d1 := d.2.2
  refine ⟨⟨d.val/2, by constructor <;> linarith⟩, ?_, ?_, fun x => isEmptyElim (show (OpenManifold.empty 2).X from x)⟩
  · intro z t ht
    change t.val < d.val/2 at ht
    let u : OpenUnit := ⟨2*t.val, by constructor <;> linarith [t.2.1]⟩
    exact fromMeridianWire a p (z, t) (l z.1 u (by change 2*t.val < d.val; linarith))
  · intro z t ht
    change 1-t.val < d.val/2 at ht
    let u : OpenUnit := ⟨2*(1-t.val), by constructor <;> linarith [t.2.2]⟩
    apply fromMeridianWire
    rw [show meridianProjection Y (z, t) = (z.1, ClosedBand.innerRight u) from Prod.ext rfl
        (Subtype.ext (by
      change 2*t.val-1 = -(2*(1-t.val)-1); ring))]
    exact r z.1 u (by change 2*(1-t.val) < d.val; linarith)

private theorem compact (a : CylinderTangle p q) :
    IsCompact (closure (Prod.map (meridianObject Y).piece.interiorInclusion (Subtype.val :
            OpenUnit → ℝ) ''
      TangleCategory.support (Layer a))) := by
  let K := closure (Y.cylinder.interiorInclusion '' TangleCategory.support a.w)
  have c : IsCompact (((Prod.fst '' K) ×ˢ (univ : Set Circle)) ×ˢ Icc (0 : ℝ) 1) :=
    ((a.relCompact.2.image continuous_fst).prod isCompact_univ).prod isCompact_Icc
  refine c.of_isClosed_subset isClosed_closure (closure_minimal ?_ c.isClosed)
  rintro _ ⟨z, hz, rfl⟩
  have s : meridianProjection Y z ∈ TangleCategory.support a.w := fun h => hz (pullFrame_mono (b' := 0) h)
  exact ⟨⟨⟨_, subset_closure ⟨meridianProjection Y z, s, rfl⟩, rfl⟩, trivial⟩, z.2.2.1.le,
      z.2.2.2.le⟩

variable (K : BallOperations)

def sheet (a : CylinderTangle p q) : PhasedFilm K (meridianWire p) (meridianWire q) where
  diagram := Filling.plain _ (Layer a) (neat_of_regularFrameAt (regular_layer a))
  phase := 1
  compatiblePhase := bare_phase_one
  strip := by
    refine ⟨boundary_layer a, ?_⟩
    simp only [Filling.exteriorSurface, Filling.exterior, Filling.plain, List.not_mem_nil,
        iUnion_of_empty,
      iUnion_empty, compl_empty, univ_inter]
    exact ⟨closed_of_regularFrameAt (regular_layer a), compact a⟩
  small := by simp
  collar := ⟨⟨1/2, by norm_num⟩, by intros; rfl, by intros; rfl, by intros; rfl⟩

variable {K} {R : PhasedCategories}

/-- H-entry of a product sheet. -/
def sheetValue (r : FilmEvaluation K R) (a : CylinderTangle p q) :=
  r.eval (sheet K a)

lemma sheetValue_id (r : FilmEvaluation K R) (a : CylinderTangle p p) (h : Straight a) :
    sheetValue r a = (R.C (meridianObject Y)).one (meridianWire p) :=
  r.eval_id _ ⟨⟨rfl, funext fun z => (fromMeridianWire a p z (congrFun h _)).trans
    (pullFrame_fst _ _).symm⟩, rfl⟩

/-- Compatibility of sheet pullback along a commutative square. -/
lemma layer_change {p' q' : Configuration Z} {a : CylinderTangle p q} {b : CylinderTangle p' q'}
    {f : (meridianCylinder Y).X → (meridianCylinder Z).X} (hf : ∀ x, SmoothAt (meridianCylinder Y)
        (meridianCylinder Z) f x)
    {g : (cylinder Y).X → (cylinder Z).X} (hg : ∀ x, SmoothAt (cylinder Y) (cylinder Z) g x)
    (commute : meridianProjection Z ∘ f = g ∘ meridianProjection Y)
    (h : pullFrame (cylinder Y) g b.w = a.w) :
    pullFrame (meridianCylinder Y) f (Layer b) = Layer a := by
  funext x
  unfold Layer
  rw [(hf x).pullFrame_comp (smooth_meridianProjection Z _), ← h,
      (smooth_meridianProjection Y x).pullFrame_comp (hg _), commute]

private theorem lower_here (t) : LocalDiffeoAt openUnitInterval openUnitInterval lower t := by
  have h :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
        Manifold.Orientation.openIntervalOrientation lower :=
    Manifold.Orientation.positive_pos_val.of_comp_left Subtype.val_injective (Manifold.Orientation.positive_pos_val.comp
      (Manifold.Orientation.positive_real (f := fun x => x/2) (by fun_prop)
        (fun _ => by rw [deriv_div_const, deriv_id'']; norm_num)))
  exact h.regular t

private theorem upper_here (t) : LocalDiffeoAt openUnitInterval openUnitInterval upper t := by
  have h :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
        Manifold.Orientation.openIntervalOrientation upper :=
    Manifold.Orientation.positive_pos_val.of_comp_left Subtype.val_injective (Manifold.Orientation.positive_pos_val.comp
      (Manifold.Orientation.positive_real (f := fun x => (1+x)/2) (by fun_prop)
        (fun _ => by rw [deriv_div_const, deriv_const_add, deriv_id'']; norm_num)))
  exact h.regular t

theorem sheetValue_stack (r : FilmEvaluation K R) (T : TangleOperations) {v : Configuration Y}
    (a : CylinderTangle p q) (b : CylinderTangle q v) :
    sheetValue r ((T.stack p q v).obj a b) = sheetValue r b ⋄ sheetValue r a := by
  obtain ⟨L, U, h⟩ := T.stack_eq p q v
  obtain ⟨l, u, m⟩ := h a b
  apply r.comp
  refine ⟨⟨?_, ?_, ?_, [], [], List.Forall₂.nil, List.Forall₂.nil, rfl⟩, rfl, rfl⟩
  · refine layer_change (fun z => (localDiffeoAt_id.prod (lower_here _)).smoothAt) ?_ ?_ l
    · rw [← L]
      intro x
      exact LocalDiffeoAt.smoothAt ((T.stack p q v).l.preservesOrientation.regular x)
    · exact funext fun z => Prod.ext rfl (Subtype.ext (by
        change 2*(z.2.val/2)-1 = (2*z.2.val-1-1)/2; ring))
  · refine layer_change (fun z => (localDiffeoAt_id.prod (upper_here _)).smoothAt) ?_ ?_ u
    · rw [← U]
      intro x
      exact LocalDiffeoAt.smoothAt ((T.stack p q v).r.preservesOrientation.regular x)
    · exact funext fun z => Prod.ext rfl (Subtype.ext (by
        change 2*((1+z.2.val)/2)-1 = (2*z.2.val-1+1)/2; ring))
  · intro z
    apply fromMeridianWire _ q
    rw [show meridianProjection Y (z, ⟨1/2, by norm_num⟩) = (z.1, 0) from Prod.ext rfl (Subtype.ext
      (show (2:ℝ)*(1/2)-1 = 0 from by norm_num))]
    exact m _

open Manifold.TangentOrientation

/-- Extend a placement to the meridian. -/
def meridianPlacement (f : Manifold.Collars.OrientedEmbedding X Z) :
    Manifold.Collars.OrientedEmbedding (SeamNormalization.circleProduct X)
      (SeamNormalization.circleProduct Z) where
  f := Prod.map f.f id
  preservesOrientation := f.preservesOrientation.prod (Manifold.Orientation.PreservesOrientation.identity _)
  inj := f.inj.prodMap injective_id

def meridianPair (e : SplitPlace X Y Z) :
    SplitPlace (SeamNormalization.circleProduct X) (SeamNormalization.circleProduct Y)
      (SeamNormalization.circleProduct Z) where
  l := meridianPlacement e.l
  r := meridianPlacement e.r
  disjointRanges := disjoint_left.mpr fun _ hl hr => by
    obtain ⟨x, rfl⟩ := hl
    obtain ⟨y, h⟩ := hr
    exact disjoint_left.mp e.disjointRanges ⟨x.1, rfl⟩ ⟨y.1, congrArg Prod.fst h⟩

lemma range_meridianPlacement (f : Manifold.Collars.OrientedEmbedding X Z)
    (x : (SeamNormalization.circleProduct Z).X) :
    x ∈ range (meridianPlacement f).f ↔ x.1 ∈ range f.f :=
  ⟨fun ⟨y, h⟩ => ⟨y.1, congrArg Prod.fst h⟩,
    fun ⟨y, h⟩ => ⟨(y, x.2), Prod.ext h rfl⟩⟩

abbrev meridianPairAction (D : EmptyBoundaryOps) (e : SplitPlace X Y Z) :
    BinaryOp (meridianObject X) (meridianObject Y) (meridianObject Z) :=
  D.binaryOp _ (meridianObject X).piece (meridianObject Y).piece (meridianObject Z).piece
    (meridianPair e)

private lemma send_zero (T : TangleOperations) (f : Manifold.Collars.OrientedEmbedding X Z)
    (v : Configuration X) {z : Z.X}
    (hz : z ∉ range f.f) : (T.send f v).w z = 0 :=
  by_contradiction fun h => hz ((T.sends f v).2 h)

private lemma mix_zero (T : TangleOperations) (e : SplitPlace X Y Z) (v : Configuration X)
    (w : Configuration Y) {z}
    (hz : z ∉ range (meridianPair e).l.f ∪ range (meridianPair e).r.f) :
    (meridianWire (T.union e v w)).tangle.w z = 0 := by
  rw [meridianWire_w, pullFrame_eq, T.union_eq, Pi.add_apply,
    send_zero T e.l v (fun h => hz (.inl ((range_meridianPlacement _ z).mpr h))),
    send_zero T e.r w (fun h => hz (.inr ((range_meridianPlacement _ z).mpr h))), zero_add]
  rfl

private lemma on_leg (T : TangleOperations) (f : Manifold.Collars.OrientedEmbedding X Z)
    (v : Configuration X) (w : Configuration Z)
    (sw : ∀ x, w.w (f.f x) = (T.send f v).w (f.f x))
    (b : Frame (meridianSmooth Z))
    (h : pullFrame (meridianSmooth X) (meridianPlacement f).f b = (meridianWire v).tangle.w)
    {z} (hz : z ∈ range (meridianPlacement f).f) :
    b z = (meridianWire w).tangle.w z := by
  have sb : pullFrame X.toOpenManifold f.f w.w = v.w :=
    Eq.trans (funext fun x => pullFrame_mono (sw x)) (T.sends f v).1
  obtain ⟨x, rfl⟩ := hz
  have g : LocalDiffeoAt (meridianSmooth X) (meridianSmooth Z) (meridianPlacement f).f x :=
    (meridianPlacement f).preservesOrientation.regular x
  apply g.cancel.mp
  rw [h, meridianWire_w, meridianWire_w, g.smoothAt.pullFrame_comp smoothAt_fst, ← sb]
  exact smoothAt_fst.pullFrame_comp (LocalDiffeoAt.smoothAt (f.preservesOrientation.regular _)) _

private lemma meridianPairActionDry (D : EmptyBoundaryOps) (e : SplitPlace X Y Z) :
    (meridianPairAction D e).underlying.l = (meridianPair e).l ∧
      (meridianPairAction D e).underlying.r = (meridianPair e).r ∧
      (meridianPairAction D e).underlying.bare :=
  let h :=
    D.binary_supported .bare (meridianObject X).piece (meridianObject Y).piece
      (meridianObject Z).piece (meridianPair e)
  ⟨h.1, h.2.1, h.2.2.1⟩

lemma meridianWire_mix (D : EmptyBoundaryOps) (T : TangleOperations) (e : SplitPlace X Y Z)
    (v : Configuration X) (w : Configuration Y) :
    (meridianPairAction D e).obj (meridianWire v) (meridianWire w) = meridianWire
      (T.union e v w) := by
  obtain ⟨l, r, dry⟩ := meridianPairActionDry D e
  refine PhasedTangle.ext (funext fun z => ?_) (((meridianPairAction D e).obj (meridianWire v)
        (meridianWire w)).compatiblePhase.bare_eq_one rfl)
  by_cases hz : z ∈ range (meridianPair e).l.f ∪ range (meridianPair e).r.f
  · rcases hz with hl | hr
    · refine on_leg T e.l v _ (fun x => ?_) _ ?_ hl
      · rw [T.union_eq, Pi.add_apply, send_zero T e.r w
          (disjoint_left.mp e.disjointRanges ⟨x, rfl⟩), add_zero]
      · have h :=
          (meridianPairAction D e).underlying.innerL (meridianWire v).tangle (meridianWire w).tangle
        rw [l] at h
        exact h
    · refine on_leg T e.r w _ (fun x => ?_) _ ?_ hr
      · rw [T.union_eq, Pi.add_apply, send_zero T e.l v
          (disjoint_right.mp e.disjointRanges ⟨x, rfl⟩), zero_add]
      · have h :=
          (meridianPairAction D e).underlying.innerR (meridianWire v).tangle (meridianWire w).tangle
        rw [r] at h
        exact h
  · rw [mix_zero T e v w hz]
    rw [← l, ← r] at hz
    exact by_contradiction fun h => hz (dry (meridianWire v).tangle (meridianWire w).tangle h)

private lemma reads2 {I J N : PhasedSite .bare} (r : FilmEvaluation K R) (F : BinaryOp I J N)
    {i i' j j' n n'}
    (e : F.obj i j = n) (e' : F.obj i' j' = n')
    (a : PhasedFilm K i i') (b : PhasedFilm K j j') (c : PhasedFilm K n n')
    (hc : c.diagram.list = [])
    (hl : a.IsPart F.leftEmbedding c []) (hr : b.IsPart F.rightEmbedding c [])
    (hs : c.FixedOn (range F.leftEmbedding.f ∪ range F.rightEmbedding.f)ᶜ) :
    HEq ((R.binaryOp F).mapCohomology₂ (r.eval a) (r.eval b)) (r.eval c) := by
  subst n n'
  exact heq_of_eq (r.eval_binary F a b c ⟨⟨[], [], hc, hl, hr⟩, hs⟩).symm

private lemma adjacent_pair_map (K : BallOperations) {p q : Configuration X}
    {p' q' : Configuration Z}
    (f : Manifold.Collars.OrientedEmbedding X Z) (a : CylinderTangle p q) (b : CylinderTangle p' q')
    (h : pullFrame (cylinder X) (B := cylinder Z) (Prod.map f.f id) b.w = a.w) :
    (sheet K a).IsPart (t := meridianObject Z) (meridianPlacement f) (sheet K b) [] :=
  ⟨⟨List.Forall₂.nil, layer_change
      (fun _ => ((LocalDiffeoAt.prod ((meridianPlacement f).preservesOrientation.regular _)
              localDiffeoAt_id)).smoothAt)
      (fun _ => ((LocalDiffeoAt.prod (f.preservesOrientation.regular _) localDiffeoAt_id)).smoothAt) rfl h⟩, rfl⟩

theorem sheetValue_beside (r : FilmEvaluation K R) (T : TangleOperations) (e : SplitPlace X Y Z)
    {v v' : Configuration X} {w w' : Configuration Y} (a : CylinderTangle v v')
      (b : CylinderTangle w w') :
    HEq ((R.binaryOp (meridianPairAction R.emptyBoundaryOps e)).mapCohomology₂ (sheetValue r a)
        (sheetValue r b))
      (sheetValue r ((T.beside e v v' w w').obj a b)) := by
  obtain ⟨l, u, -⟩ := meridianPairActionDry R.emptyBoundaryOps e
  let c := (T.beside e v v' w w').obj a b
  obtain ⟨L, U, dry⟩ := T.beside_eq e v v' w w'
  refine reads2 r _ (meridianWire_mix ..) (meridianWire_mix ..) (sheet K a) (sheet K b)
    (sheet K c) rfl ?_ ?_ ?_
  · rw [BinaryOp.leftEmbedding, l]
    refine adjacent_pair_map _ _ a c ?_
    rw [← L]
    exact (T.beside ..).innerL a b
  · rw [BinaryOp.rightEmbedding, u]
    refine adjacent_pair_map _ _ b c ?_
    rw [← U]
    exact (T.beside ..).innerR a b
  · rw [BinaryOp.leftEmbedding, BinaryOp.rightEmbedding, l, u]
    refine ⟨?_, fun _ _ => rfl⟩
    intro z hz
    change z.1 ∉ _ at hz
    have cz : c.w (meridianProjection Z z) = 0 := by
      by_contra h
      apply hz
      have h := dry a b h
      rw [L, U] at h
      rcases h with (⟨x,hx⟩|⟨x,hx⟩)
      · exact .inl ((range_meridianPlacement ..).mpr ⟨x.1, congrArg Prod.fst hx⟩)
      · exact .inr ((range_meridianPlacement ..).mpr ⟨x.1, congrArg Prod.fst hx⟩)
    change Layer c z = pullFrame (meridianCylinder Z) Prod.fst
      (meridianWire (T.union e v w)).tangle.w z
    rw [Layer, pullFrame_eq, cz, pullFrame_eq, mix_zero T e v w hz]; rfl

end MeridianTrace

end

end OAI.Geometry.ExoticSphere
