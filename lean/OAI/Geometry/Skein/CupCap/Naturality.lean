import OAI.Geometry.Skein.CupCap.Duality

/-!
Clamping the interval parameter compares a cup with its horizontal pushforward and proves naturality
of the cup morphism.
-/

/-! Suppose a unary places a full-width band horizontally, taking one through to another and
also taking `x|x'` to `y|y'`. -/

namespace OAI.Geometry.Skein.CupCap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open LittleDisks CylinderReparam
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y Z : Manifold.Collars.OrientedManifold 2}
  {e : Cylinder.Boundary h Y} {d : Cylinder.Boundary h Z}

structure ClampingMap (d : ℝ) where
  f : ℝ → Band
  smooth : ContDiff ℝ ∞ (Subtype.val ∘ f)
  mono : Monotone (Subtype.val ∘ f)
  fixes (x : ℝ) : x ∈ Icc (-d) d → (f x).val = x

lemma clampingMap_available {d : ℝ} (hd : d < 1) : Nonempty (ClampingMap d) := by
  obtain ⟨r, h, r1⟩ := exists_between (max_lt hd zero_lt_one)
  obtain ⟨hr, r0⟩ := max_lt_iff.mp h
  obtain ⟨s, w⟩ := SmoothCutoff.available ((div_lt_one r0).mpr hr)
  have mem (x) : r * s (x/r) ∈ Ioo (-1) 1 := by
    have a := mul_le_mul_of_nonneg_left (s.mem (x/r)).1 r0.le
    have b := mul_le_mul_of_nonneg_left (s.mem (x/r)).2 r0.le
    constructor <;> linarith
  refine ⟨fun x => ⟨_, mem x⟩, contDiff_const.mul (s.smooth.comp (contDiff_id.div_const r)),
    fun _ _ h => mul_le_mul_of_nonneg_left (s.mono
      (div_le_div_of_nonneg_right h r0.le)) r0.le, fun x hx => ?_⟩
  change r * s (x/r) = x
  rw [w]
  · exact mul_div_cancel₀ x r0.ne'
  · exact ⟨(neg_div r d).symm.trans_le (div_le_div_of_nonneg_right hx.1 r0.le),
      div_le_div_of_nonneg_right hx.2 r0.le⟩

lemma ClampingMap.pullProfile_eq {d} (s : ClampingMap d) (hd : 0 ≤ d)
    {a : ExtendedDecoration e} (ha : ConstantEnds e a.field d) :
    pullProfile a (Subtype.val ∘ s.f) = a.field := by
  funext ⟨y, x⟩
  rcases le_or_gt x (-d) with hx|hx
  · have l := s.mono hx
    rw [comp_apply, comp_apply, s.fixes _ ⟨le_rfl, by linarith⟩] at l
    rw [ha.west _ hx]
    exact pullParam_constantDecoration (smooth_line s.smooth) (fun _ => ha.west _ l)
  rcases le_or_gt d x with hy|hy
  · have l := s.mono hy
    rw [comp_apply, s.fixes _ ⟨by linarith, le_rfl⟩] at l
    rw [ha.east _ hy]
    exact pullParam_constantDecoration (smooth_line s.smooth) (fun _ => ha.east _ l)
  have h : (Subtype.val ∘ s.f) =ᶠ[𝓝 x] id := by
    filter_upwards [Icc_mem_nhds hx hy] with x hx using s.fixes x hx
  exact (pullParam_germ (z := (y, x)) a.field h).trans (congrFun (pullParam_id a.field) _)

def projectToBand (b : ℝ × ℝ → Band) (z : (CylinderMovie.cylinder Y.cylinder).X) :
    (TangleCategory.cylinder Y).X :=
  (z.1.1, b (field z).2)

def PulledBack (b : ℝ × ℝ → Band) (a : DecoratedTangle e.signature)
    (p : Field (Ambient Y.cylinder)) :=
  p = gaugePull (Ambient Y.cylinder) (B := TangleCategory.cylinder Y) (projectToBand b) 1 a.field

lemma smooth_projectToBand {b : ℝ × ℝ → Band} (hb : ContDiff ℝ ∞ (Subtype.val ∘ b))
    (z : (CylinderMovie.cylinder Y.cylinder).X) :
    SmoothAt (Ambient Y.cylinder) (TangleCategory.cylinder Y) (projectToBand b) z := by
  have h : SmoothAt (Ambient Y.cylinder) (infiniteCylinder Y) (bandIncl ∘ projectToBand b) z :=
    (smoothAt_prodMap_id (smooth_pair hb)).comp (here_field z).smoothAt
  have p := bandIncl_here (Y := Y) (projectToBand b z)
  refine (p.localDiffeoAt_inv.smoothAt.comp (f := bandIncl ∘ projectToBand b) h).congr ?_
  filter_upwards [h.continuous p.right] with _ hy
  exact Prod.ext (without_expected_type congrArg Prod.fst hy) (Subtype.ext (congrArg Prod.snd hy))

lemma pulledBack_pullFlow (x : DecoratedTangle e.signature) {b : ℝ × ℝ → Band}
    (hb : ContDiff ℝ ∞ (Subtype.val ∘ b)) :
    PulledBack b x (restrictDomain (pullFlow x.flat (Subtype.val ∘ b))) := by
  unfold PulledBack
  rw [← congrArg DecoratedTangle.field x.flat_decoratedTangle]
  exact funext fun _ =>
    (pullField_comp (here_field _).smoothAt (smoothAt_prodMap_id (smooth_pair hb)) x.flat.field).trans
      (pullField_comp (smooth_projectToBand hb _) (bandIncl_here _).smoothAt x.flat.field).symm

lemma ClampingMap.pulledBack {d} (s : ClampingMap d) (hd : 0 ≤ d) {x : DecoratedTangle e.signature}
    (hx : ConstantEnds e x.flat.field d) {b : ℝ × ℝ → ℝ} (hb : ContDiff ℝ ∞ b) :
    PulledBack (s.f ∘ b) x (restrictDomain (pullFlow x.flat b)) := by
  have h := pulledBack_pullFlow x (b := s.f ∘ b) (s.smooth.comp hb)
  rw [← comp_assoc, ← pullProfile_pullParam x.flat s.smooth hb,
    s.pullProfile_eq hd hx] at h
  exact h

lemma constantDecoration_field (p : PhasedTangle.Boundary h Y.toOpenManifold) :
    (constantDecoration p).field = gaugePull (TangleCategory.cylinder Y) Prod.fst 1 p.field :=
  ExtendedDecoration.act_through p

lemma pulledBack_constantDecoration {b : ℝ × ℝ → Band}
    (hb : ContDiff ℝ ∞ (Subtype.val ∘ b))
    (p : PhasedTangle.Boundary h Y.toOpenManifold) :
    PulledBack b (constantDecoration p) (still (constantDecoration p)) := by
  unfold PulledBack still
  rw [constantDecoration_field]
  exact funext fun _ =>
    (pullField_comp smoothAt_fst smoothAt_fst p.field).trans
      (pullField_comp (smooth_projectToBand hb _) smoothAt_fst p.field).symm

section Hoist
variable [IntervalOperations] {e' : Cylinder.Boundary h Y} {x : DecoratedTangle e.signature}
  {y : DecoratedTangle e'.signature}
  {p : Field (Ambient Y.cylinder)} {b : ℝ × ℝ → Band}

lemma PulledBack.concat_left (hp : PulledBack b x p) (hb : ContDiff ℝ ∞ (Subtype.val ∘ b))
    (y : DecoratedTangle e'.signature) (ee : e.tgt = e'.src) (f : OrderedPair) :
    PulledBack (f.l.bandMap ∘ b) (CylinderReparam.concat x y ee f) p := by
  have j := joinSpec ee f
  have h :
      gaugePull (TangleCategory.cylinder Y) (B := TangleCategory.cylinder Y)
        ((joinOp ee f).placements false).f
      1 (CylinderReparam.concat x y ee f).field = x.field := by
    have r := (joinOp ee f).pull_insert (pair x y) false
    rw [j.gauge] at r
    exact r
  unfold PulledBack at *
  rw [hp, ← h]
  funext z
  rw [pullField_comp (smooth_projectToBand hb z) (place_here ((joinOp ee f).placements false)
        _).smoothAt, j.placeL]
  rfl

end Hoist

section Plant

variable {p : PhasedTangle.Boundary h Y.toOpenManifold}
  {q : PhasedTangle.Boundary h Z.toOpenManifold}
  {x : DecoratedTangle (Boundary.unit p).signature} {y : DecoratedTangle
      (Boundary.unit q).signature}
  {b : ℝ × ℝ → Band} {m : Picture K Y.cylinder} {n : Picture K Z.cylinder}
  {F : Unary (Boundary.unit p).signature (Boundary.unit q).signature} {f : Y.X → Z.X}

lemma gauge_level (hf : (F.placements ()).f = Prod.map f id)
    (hq : applyUnary F (constantDecoration p) = constantDecoration q) (u : Y.X) (t t' : Band) :
    F.gauges () (u, t) = F.gauges () (u, t') := by
  have h : gaugePull (TangleCategory.cylinder Y) (B := TangleCategory.cylinder Z) _ _
      (applyUnary F (constantDecoration p)).field = (constantDecoration p).field :=
    F.pull_insert (fun _ => constantDecoration p) ()
  rw [hf, hq, constantDecoration_field, constantDecoration_field] at h
  have e (r : Band) :
      (q.field.phase (f u) / 1) / F.gauges () (u, r) = p.field.phase u / 1 :=
    without_expected_type congrArg Fiber.phase (congrFun h (u, r))
  exact div_right_inj.mp ((e t).trans (e t').symm)

lemma placed_projectToBand (hf : (F.placements ()).f = Prod.map f id)
    (hq : applyUnary F (constantDecoration p) = constantDecoration q)
    (hy : applyUnary F x = y)
    (hb : ContDiff ℝ ∞ (Subtype.val ∘ b))
    (xml : PulledBack b x m.field) (ynr : PulledBack b y n.field)
    (mp : m.labeledGerms = []) (np : n.labeledGerms = []) :
    UnaryPlaced F m n := by
  have sf (z : (TangleCategory.cylinder Y).X) :
      SmoothAt (TangleCategory.cylinder Y) (TangleCategory.cylinder Z) (F.placements ()).f z :=
    (place_here (F.placements ()) z).smoothAt
  have srf (z) :
      SmoothAt (Ambient Y.cylinder) (Ambient Z.cylinder) (Prod.map (F.placements ()).f id) z :=
    ((sf _).comp smoothAt_fst).pair smoothAt_snd
  refine ⟨?_, by rw [mp, np]; rfl, ?_⟩
  · have ey :
        gaugePull (TangleCategory.cylinder Y) (B := TangleCategory.cylinder Z) (F.placements ()).f
          (F.gauges ()) y.field = x.field := by
      rw [← hy]; exact F.pull_insert (fun _ => x) ()
    funext z
    rw [ynr, xml, ← ey, gaugePull_comp (srf z) (smooth_projectToBand hb _),
      gaugePull_comp (smooth_projectToBand hb z) (sf _)]
    rw [hf]
    apply gaugePull_germ _ (.refl ..)
    change 1 * F.gauges () z.1 = F.gauges () (projectToBand b z) * 1
    rw [one_mul, mul_one]
    exact gauge_level hf hq _ _ _
  · intro t z hz
    have hn : z.1.1 ∉ range f := by
      rw [hf] at hz
      rintro ⟨u, hu⟩
      exact hz ⟨(u, z.1.2), Prod.ext hu rfl⟩
    have exterior (r : Band) (w : DecoratedTangle (Boundary.unit p).signature) :
        (applyUnary F w).field (z.1.1, r) = (constantDecoration q).field (z.1.1, r) := by
      rw [← hq]
      apply F.insert_eq_off
      intro h
      obtain ⟨⟨⟩, u, hu⟩ := mem_iUnion.mp h
      rw [hf] at hu
      exact hn ⟨_, congrArg Prod.fst hu⟩
    refine Eq.trans (b := still (constantDecoration q) z) ?_ (gaugePull_mono (exterior _ t).symm)
    rw [ynr, pulledBack_constantDecoration hb q]
    apply gaugePull_mono
    rw [← hy]
    exact exterior _ x

end Plant

variable [IntervalOperations] {x : DecoratedTangle e.signature} {y : DecoratedTangle d.signature}
  {s : SmoothCutoff}

omit [IntervalOperations] in
lemma common_stop (x : DecoratedTangle e.signature) (y : DecoratedTangle d.signature) :
    ∃ t, 0 < t ∧ t < 1 ∧ ConstantEnds e x.flat.field t ∧ ConstantEnds d y.flat.field t :=
  let ⟨_, h, k, hx⟩ := x.flat.constantEnds
  let ⟨_, _, l, hy⟩ := y.flat.constantEnds
  ⟨_, lt_max_of_lt_left h, max_lt k l, hx.mono (le_max_left ..), hy.mono (le_max_right ..)⟩

omit [IntervalOperations] in
lemma common_covers (x : DecoratedTangle e.signature) (y : DecoratedTangle d.signature) :
    ∃ s, Covers s x.flat ∧ Covers s y.flat :=
  let ⟨_, ht, t1, hx, hy⟩ := common_stop x y
  let ⟨_, hs⟩ := SmoothCutoff.available t1
  ⟨_, ⟨_, ht, hx, hs⟩, ⟨_, ht, hy, hs⟩⟩

variable [HasMovieOperations]

lemma horizontal_cup (sx : Covers s x.flat) (sy : Covers s y.flat) (p : OrderedPair)
    {F : Unary (Boundary.unit e.src).signature (Boundary.unit d.src).signature} {foot : Y.X → Z.X}
    (hf : (F.placements ()).f = Prod.map foot id)
    (hx : applyUnary F (constantDecoration e.src) = constantDecoration d.src)
    (hy : applyUnary F (cupTarget x p) = cupTarget y p) :
    castEndpoints (placeUnary F (cupSmoothCutoff K x p sx)) hx hy = cupSmoothCutoff K y p sy := by
  apply Subtype.ext
  symm
  refine without_expected_type congrArg Subtype.val (eq_placeUnary F (cupSmoothCutoff K x p sx)
    (castEndpoints (cupSmoothCutoff K y p sy) hx.symm hy.symm) ?_)
  obtain ⟨_, ht, t1, ex, ey⟩ := common_stop x y
  obtain ⟨c⟩ := clampingMap_available t1
  have sm := (s.cupFlow_regular p).smooth
  have hb : ContDiff ℝ ∞ (Subtype.val ∘ (c.f ∘ s.cupFlow p)) :=
    c.smooth.comp sm
  refine placed_projectToBand (b := p.l.bandMap ∘ (c.f ∘ s.cupFlow p)) hf hx hy
    ((scale_smooth _).comp hb) ?_ ?_ rfl rfl
  · exact (c.pulledBack ht.le ex sm).concat_left hb x.mirror rfl p
  · exact (c.pulledBack ht.le ey sm).concat_left hb y.mirror rfl p

namespace MovieRepresentation

variable {A : CylinderAlgebra h} (c : MovieRepresentation K A)

lemma horizontal_cupMap (p : OrderedPair)
    {F : Unary (Boundary.unit e.src).signature (Boundary.unit d.src).signature} {foot : Y.X → Z.X}
    (hf : (F.placements ()).f = Prod.map foot id)
    (hx : applyUnary F (constantDecoration e.src) = constantDecoration d.src)
    (hy : applyUnary F (cupTarget x p) = cupTarget y p) :
    castHom hx hy (A.send F (c.cupMap x p)) = c.cupMap y p := by
  obtain ⟨s, sx, sy⟩ := common_covers x y
  rw [← c.realize_cupSmoothCutoff x p sx, ← realize_pushforward, ← realize_castEndpoints,
    horizontal_cup sx sy p hf hx hy, realize_cupSmoothCutoff]

end MovieRepresentation

end

end OAI.Geometry.Skein.CupCap
