import OAI.Geometry.ExoticSphere.Excision.CylinderReparametrization
import OAI.Geometry.Skein.BallReparametrization

/-!
Interpolating collar coordinates aligns piece and cylinder diagrams and their label order.
-/

/-! `Manifold.Collars.CompactPiece` window and collar re-adjustment. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.BoundaryComparison
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Manifold.Gluing Manifold.Cutting Skein Skein.SeparatingCut
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily

variable {S : Ambient} {a b : Boundary S} {α : PhasedBoundary a} {β : PhasedBoundary b}
  {W : OrientedAmbient}
  {c : Boundary S} {γ : PhasedBoundary c}
  {M : Manifold.Collars.CompactPiece 3} {y : BoundaryChart S M.toCollaredPiece.orientedBoundary}
    {p : SeparatingCut.PhasedFilling α β}

structure PieceChart (y : BoundaryChart S M.toCollaredPiece.orientedBoundary)
    (p : SeparatingCut.PhasedFilling α β) (γ : PhasedBoundary c) where
  chart : SlabChart a b (fillingDomain M)
  height : ℝ → ℝ
  continuous : Continuous height
  rise (x : M.bd.X) (t : OpenUnit) : height t.val ∈ collarInterval →
    chart.f (M.body.innerCollar (x, t)) = S.collar (height t.val, y.page x)
  start : height 0 ∈ collarInterval ∧ height 0 ∈ Icc a.time b.time
  agreesOnSlice : ∀ᶠ r in 𝓝 (height 0), AgreesOnSlice p γ r

lemma localDiffeo_rise (x) :
    LocalDiffeoAt (M.bd.prod openUnitInterval) (fillingDomain M).toOpenManifold M.body.innerCollar
      x :=
  M.body.innerCollar_local x

namespace PieceChart
variable (A : PieceChart y p γ)

lemma when (x) {t : OpenUnit} (ht : A.height t.val ∈ collarInterval) :
    S.height (A.chart.f (M.body.innerCollar (x, t))) = A.height t.val := by
  rw [A.rise _ _ ht, BoundaryComparison.height ht]

lemma slab {t : ℝ} (ht : t ∈ Ico 0 1) (h : A.height t ∈ collarInterval) :
    A.height t ∈ Icc a.time b.time := by
  rcases ht.1.eq_or_lt with rfl|lt
  · exact A.start.2
  obtain ⟨x⟩ := y.ne
  exact (A.when x (t := ⟨t, lt, ht.2⟩) h) ▸ S.gap_subset_slab (A.chart.gap _)

def AgreesAtHeight (t : ℝ) : Prop := A.height t ∈ collarInterval ∧ AgreesOnSlice p γ (A.height t)

lemma eventually_agreesOnSlice : ∀ᶠ t in 𝓝 0, A.AgreesAtHeight t :=
  A.continuous.continuousAt.eventually ((isOpen_Ioo.eventually_mem A.start.1).and A.agreesOnSlice)

lemma agreesAt (x) {t : OpenUnit} (h : A.AgreesAtHeight t.val) :
    AgreesAt p γ (A.chart.f (M.body.innerCollar (x, t))) :=
  h.2 _ (A.when x h.1)

lemma page (x) {t : OpenUnit} (h : A.height t.val ∈ collarInterval) :
    proj S ∘ (A.chart.f ∘ M.body.innerCollar) =ᶠ[𝓝 (x, t)] y.page ∘ Prod.fst := by
  filter_upwards [((A.continuous.comp continuous_subtype_val).comp
        continuous_snd).continuousAt.eventually
    (isOpen_Ioo.eventually_mem h)] with z hz using
    (congrArg (proj S) (A.rise z.1 z.2 hz)).trans (proj_collar hz _)

lemma boundary {z : M.bd.X × OpenUnit} (h : A.AgreesAtHeight z.2.val) :
    (∀ i ∈ (A.chart.framedDiagram p).diagram.list, M.body.innerCollar z ∉ i.body) ∧
    pullFrame (M.bd.prod openUnitInterval) M.body.innerCollar (A.chart.framedDiagram p).diagram.w
      z =
      pullFrame (M.bd.prod openUnitInterval) Prod.fst (y.wire γ).tangle.w z ∧
    (A.chart.framedDiagram p).phase (M.body.innerCollar z) = (y.wire γ).phase z.1 :=
  ⟨no_body A.chart (A.agreesAt z.1 h),
    read_boundary y γ A.chart (localDiffeo_rise _).smoothAt (A.agreesAt z.1 h) smoothAt_fst (A.page z.1 h.1)⟩

def pieceMovie : EnhancedSewing.PhasedFilling S.ballData M (y.wire γ) where
  toPhasedDiagram := A.chart.framedDiagram p
  tight := ⟨A.chart.closed p.rep, (isClosed_closure (X := M.X)).isCompact⟩
  collar := by
    obtain ⟨d, _, k⟩ := exists_shortCollar A.eventually_agreesOnSlice
    exact ⟨d, fun z h => (A.boundary (k _ ⟨z.2.prop.1.le, le_of_lt h⟩)).2.1⟩
  ends := by
    obtain ⟨d, _, k⟩ := exists_shortCollar A.eventually_agreesOnSlice
    exact ⟨d, fun z h => (A.boundary (k _ ⟨z.2.prop.1.le, le_of_lt h⟩)).2.2⟩

structure Adjustment (A B : PieceChart y p γ) (r : CollarDiffeo) : Prop where
  moved : B.pieceMovie.toPhasedDiagram.AmbientIsotopic A.pieceMovie.toPhasedDiagram
  time : B.height = A.height ∘ r
  inside (x : M.bd.X) (t : OpenUnit) : B.chart.f (M.body.innerCollar (x, t)) =
    A.chart.f (M.body.innerCollar (x, r.toDiffeo t))
  off : EqOn B.chart.f A.chart.f (range M.body.innerCollar)ᶜ

lemma adjust (r : CollarDiffeo) : ∃ B, Adjustment A B r := by
  have inj := M.toCollaredPiece.innerCollar_embedding.injective
  have : T2Space (fillingDomain M).X := M.toCollaredPiece.inside.hausdorff
  obtain ⟨m, moves⟩ := r.compactIsotopy (W := fillingDomain M) (A := M.bd)
    M.body.innerCollar M.body.innerCollar_local inj

  have eqn (x t) : (A.chart.adjust m).f (M.body.innerCollar (x, t)) =
      A.chart.f (M.body.innerCollar (x, r.toDiffeo t)) :=
    congrArg _ ((congrFun moves _).trans (Manifold.Collars.ExtendByIdentity.inside inj _ (x, t)))
  refine ⟨{
    chart := A.chart.adjust m
    height := A.height ∘ r
    continuous := A.continuous.comp r.continuous
    rise x t ht := (eqn x t).trans (A.rise _ _ ht)
    start := by rw [comp_apply,r.zero]; exact A.start
    agreesOnSlice := by rw [comp_apply,r.zero]; exact A.agreesOnSlice
  }, A.chart.adjust_moved m p, rfl, eqn, fun x hx => congrArg A.chart.f
    ((congrFun moves x).trans (Manifold.Collars.ExtendByIdentity.outside _ hx))⟩

end PieceChart
end Excision.BoundaryComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.BoundaryComparison
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Manifold.Gluing Manifold.Cutting Skein Skein.SeparatingCut
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily

variable {S : Ambient} {a b : Boundary S} {α : PhasedBoundary a} {β : PhasedBoundary b}
  {W : OrientedAmbient}
  {c : Boundary S} {γ : PhasedBoundary c}
  {M : Manifold.Collars.CompactPiece 3} {y : BoundaryChart S M.toCollaredPiece.orientedBoundary}
    {p : SeparatingCut.PhasedFilling α β}

def depth (d u : OpenUnit) : OpenUnit :=
  ⟨d.val * (1-u.val),
    mul_pos d.prop.1 (sub_pos.mpr u.prop.2),
    by nlinarith [d.prop.1,d.prop.2,u.prop.1]⟩

lemma wall_depth (d u : OpenUnit) (x) :
    reversedCollar M d (x, u) = M.body.innerCollar (x, depth d u) := rfl

lemma depth_lt (d u : OpenUnit) : depth d u < d :=
  mul_lt_of_lt_one_right d.prop.1 (sub_lt_self _ u.prop.1)

lemma mem_collarImage {d t : OpenUnit} (ht : t < d) (x) :
    M.body.innerCollar (x, t) ∈ range (reversedCollar M d) := by
  have dt : t.val / d.val ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos t.prop.1 d.prop.1, (div_lt_one d.prop.1).mpr ht⟩
  let u : OpenUnit := ⟨1-t.val/d.val, sub_pos.mpr dt.2, sub_lt_self _ dt.1⟩
  refine ⟨(x, u), ?_⟩
  rw [wall_depth]
  have h : depth d u = t := Subtype.ext (by
    dsimp only [depth, u]
    field_simp [d.prop.1.ne']
    ring)
  rw [h]

lemma smoothAt_wall (M : Manifold.Collars.CompactPiece 3) (d : OpenUnit) (x) :
    SmoothAt (interval M.toCollaredPiece.orientedBoundary).toOpenManifold
      (fillingDomain M).toOpenManifold (reversedCollar M d) x := by

  have s :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
        Manifold.Orientation.openIntervalOrientation.neg (depth d) := by
    apply Manifold.Orientation.positive_pos_val.neg.of_comp_left Subtype.val_injective
    exact Manifold.Orientation.positive_pos_val.comp (Manifold.Orientation.negative_real
        (f := fun x => d.val * (1-x))
      (by fun_prop) (by simpa using d.prop.1))
  exact ((localDiffeo_rise _).comp
    ((localDiffeoAt_id (A := M.bd)).prod (show LocalDiffeoAt openUnitInterval openUnitInterval (depth d) _ from s.regular _))).smoothAt

structure CollarShift extends Manifold.Collars.IncreasingDiffeo where
  pos : 0 < fn 0
  tail : fn =ᶠ[𝓝 1] id

instance : CoeFun BoundaryComparison.CollarShift (fun _ => ℝ → ℝ) := ⟨fun r => r.fn⟩

def CollarShift.send (r : BoundaryComparison.CollarShift) (t : OpenUnit) : OpenUnit :=
  ⟨r t.val, r.pos.trans (r.strict t.prop.1), (r.strict t.prop.2).trans_eq r.tail.eq_of_nhds⟩

/-- Splice to match shifted depth away from insertion and linear rescaling (on the insertion
band). -/
lemma CollarShift.splice (r : BoundaryComparison.CollarShift) {d e : OpenUnit} (de : d < e)
    (z : OpenUnit) :
    ∃ s : CollarDiffeo,
      (∀ t, e.val ≤ t → s t = r t) ∧
      ∀ t ∈ Icc z.val 1, s (d.val*t) = r 0 * t := by
  let b := Manifold.Collars.IncreasingDiffeo.affine (r 0 / d.val) 0 (div_pos r.pos d.prop.1)
  have eqn (t : ℝ) : b (d.val*t) = r 0 * t := by
    change (_ / _ * _) + 0 = _
    field_simp [d.prop.1.ne']
    ring

  have jump : b d.val < r e.val := by
    rw [show b d.val = r 0 by simpa using eqn 1]
    exact r.strict e.prop.1
  obtain ⟨s, k, m⟩ := CollarDiffeo.exists_matching_germs b _ (mul_pos d.prop.1 z.prop.1)
    (mul_le_of_le_one_right d.prop.1.le z.prop.2.le)
    de e.prop.2.le (by simpa using eqn 0) jump r.tail
  exact ⟨s, fun _ h => (m _ h).eq_of_nhds,
    fun _ h => (k _ ⟨mul_le_mul_of_nonneg_left h.1 d.prop.1.le,
      mul_le_of_le_one_right d.prop.1.le h.2⟩).eq_of_nhds.trans (eqn _)⟩

variable {a' b' a'' b'' c' : Boundary S} {α' : PhasedBoundary a'} {β' : PhasedBoundary b'}
  {α'' : PhasedBoundary a''} {β'' : PhasedBoundary b''}
  {p' : SeparatingCut.PhasedFilling α' β'} {q : SeparatingCut.PhasedFilling α'' β''}
    {δ : PhasedBoundary c'}

structure Aligned (A : PieceChart y p γ) (B : PieceChart y p' δ)
    (g : CylinderChart y q γ δ) (r : BoundaryComparison.CollarShift) : Prop where
  collar_eq (x : M.bd.X) (t : OpenUnit) : A.chart.f (M.body.innerCollar (x, t)) =
    B.chart.f (M.body.innerCollar (x, r.send t))
  off : EqOn A.chart.f B.chart.f (range M.body.innerCollar)ᶜ
  sync : ∀ᶠ t in 𝓝 0, B.height (r t) = A.height t
  mono : Monotone B.height ∨ Antitone B.height
  span (u : ℝ) : B.height (r 0 * (1-u)) = g.height u

structure CollarInterpolation (A : PieceChart y p γ) (B : PieceChart y p' δ)
    (g : CylinderChart y q γ δ) (r : BoundaryComparison.CollarShift) where
  align : Aligned A B g r
  innerWidth : OpenUnit
  outerWidth : OpenUnit
  lt : innerWidth < outerWidth
  agreesAt (t) : t ∈ Icc 0 outerWidth.val → A.AgreesAtHeight t
  sync (t) : t ∈ Icc 0 outerWidth.val → B.height (r t) = A.height t
  collarDiffeo : CollarDiffeo
  high (t) : outerWidth.val ≤ t → collarDiffeo t = r t
  linear (t) : t ∈ Icc g.collarWidth.val 1 → collarDiffeo (innerWidth.val*t) = r 0 * t
  adjustedChart : PieceChart y p' δ
  exists_interpolation : B.Adjustment adjustedChart collarDiffeo

variable {A : PieceChart y p γ} {B : PieceChart y p' δ} {g : CylinderChart y q γ δ}
  {r : BoundaryComparison.CollarShift}

theorem Aligned.collarInterpolation (h : Aligned A B g r) :
    Nonempty (CollarInterpolation A B g r) := by
  obtain ⟨e, _, k⟩ := exists_shortCollar (A.eventually_agreesOnSlice.and h.sync)
  obtain ⟨d, lt⟩ := Manifold.Collars.exists_smaller e.prop.1
  obtain ⟨s, i, j⟩ := r.splice (show d < e from lt) g.collarWidth
  obtain ⟨C, l⟩ := B.adjust s
  exact ⟨⟨h, d, e, lt, fun _ h => (k _ h).1, fun _ h => (k _ h).2, s, i, j, C, l⟩⟩

end Excision.BoundaryComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.BoundaryComparison
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Manifold.Gluing Manifold.Cutting Skein Skein.SeparatingCut
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily

variable {S : Ambient} {a b : Boundary S} {α : PhasedBoundary a} {β : PhasedBoundary b}
  {W : OrientedAmbient}
  {c : Boundary S} {γ : PhasedBoundary c}
  {M : Manifold.Collars.CompactPiece 3} {y : BoundaryChart S M.toCollaredPiece.orientedBoundary}
    {p : SeparatingCut.PhasedFilling α β}

variable {a' b' a'' b'' c' : Boundary S} {α' : PhasedBoundary a'} {β' : PhasedBoundary b'}
  {α'' : PhasedBoundary a''} {β'' : PhasedBoundary b''}
  {p' : SeparatingCut.PhasedFilling α' β'} {q : SeparatingCut.PhasedFilling α'' β''}
    {δ : PhasedBoundary c'}

variable {A : PieceChart y p γ} {B : PieceChart y p' δ} {g : CylinderChart y q γ δ}
  {r : BoundaryComparison.CollarShift}

namespace CollarInterpolation
variable (T : CollarInterpolation A B g r)

lemma cylinder :
    CompatibleCharts q g.chart T.adjustedChart.chart (reversedCollar M T.innerWidth) := by
  let stamp (u : ℝ) := T.adjustedChart.height (T.innerWidth.val * (1-u))
  have core (u) (hu : u ∈ Icc (0 : ℝ) (1-g.collarWidth.val)) : stamp u = g.height u := by
    obtain ⟨lo, hi⟩ := hu
    unfold stamp
    rw [T.exists_interpolation.time, comp_apply, T.linear _ ⟨by linarith, by linarith⟩,
        T.align.span]
  have low : stamp 0 = g.height 0 := core _ ⟨le_rfl, sub_nonneg.mpr g.collarWidth.prop.2.le⟩
  have high : stamp 1 = g.height 1 := by
    unfold stamp
    rw [T.exists_interpolation.time, comp_apply, ← T.align.span, sub_self, mul_zero, mul_zero,
        T.collarDiffeo.zero]
  have mono : Monotone stamp ∨ Antitone stamp := by
    have k : Antitone (fun u : ℝ => T.collarDiffeo (T.innerWidth.val * (1-u))) :=
      fun _ _ h => T.collarDiffeo.mono (mul_le_mul_of_nonneg_left (by linarith) T.innerWidth.prop.1.le)
    unfold stamp
    rw [T.exists_interpolation.time]
    exact T.align.mono.elim (fun m => .inr (m.comp_antitone k)) (fun m => .inl (m.comp k))

  have narrow (u : OpenUnit) : stamp u.val ∈ collarInterval := by
    have mid : stamp u.val ∈ uIcc (g.height 0) (g.height 1) := by
      rw [← low, ← high]
      exact (mono.elim Monotone.mapsTo_uIcc Antitone.mapsTo_uIcc)
        (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self u.prop)
    exact ordConnected_Ioo.uIcc_subset
      (g.narrow _ (left_mem_Icc.mpr zero_le_one)).1
      (g.narrow _ (right_mem_Icc.mpr zero_le_one)).1 mid
  exact g.fits (smoothAt_wall M T.innerWidth)
    (funext fun z => (T.adjustedChart.page z.1 (t := depth T.innerWidth z.2) (narrow z.2)).eq_of_nhds)
    stamp (fun z => T.adjustedChart.when z.1 (t := depth T.innerWidth z.2) (narrow z.2))
    mono low high (fun u h => core u ⟨g.collarWidth.prop.1.le.trans h.1, h.2⟩)

lemma eq_off_collar {x : M.toCollaredPiece.inside.X} (hx : T.outerWidth.val ≤
      M.toCollaredPiece.interiorDepth x) :
    A.chart.f x = T.adjustedChart.chart.f x := by
  by_cases h : x ∈ range M.body.innerCollar
  · obtain ⟨⟨x, t⟩, rfl⟩ := h
    erw [M.toCollaredPiece.interiorDepth_innerCollar] at hx
    have eqn : T.collarDiffeo.toDiffeo t = r.send t := Subtype.ext (T.high _ hx)
    rw [T.align.collar_eq, T.exists_interpolation.inside, eqn]
  · exact (T.align.off h).trans (T.exists_interpolation.off h).symm

lemma compatible_pieceChart :
    CompatibleCharts p A.chart T.adjustedChart.chart id
      (range (reversedCollar M T.innerWidth))ᶜ := by
  refine ⟨fun _ => smoothAt_id, ?_, fun x hx => ?_⟩
  · rintro _ hb ⟨⟨x, t⟩, rfl⟩
    have lt : depth T.innerWidth t < T.outerWidth := (depth_lt _ _).trans T.lt
    exact (A.agreesAt x (T.agreesAt _ ⟨(depth T.innerWidth t).prop.1.le, le_of_lt lt⟩)).avoidsSlots
      hb
  rcases lt_or_ge T.outerWidth.val (M.toCollaredPiece.interiorDepth x) with xt|xt
  · left
    filter_upwards [M.toCollaredPiece.interiorDepth_continuous.continuousAt.eventually
        (lt_mem_nhds xt)]
      with _ h using T.eq_off_collar h.le
  obtain ⟨x, t, rfl⟩ := M.toCollaredPiece.interiorDepth_low (xt.trans_lt T.outerWidth.prop.2)
  rw [M.toCollaredPiece.interiorDepth_innerCollar] at xt
  have dt : T.innerWidth ≤ t := le_of_not_gt (fun h => hx (mem_collarImage h x))
  obtain ⟨u, hu, eqn⟩ : T.adjustedChart.height t.val ∈ A.height '' Icc 0 T.outerWidth.val := by
    have h : T.collarDiffeo t.val ∈ Icc (r 0) (r T.outerWidth.val) := by
      have eqn : T.collarDiffeo T.innerWidth.val = r 0 := by simpa using T.linear 1 ⟨g.collarWidth.prop.2.le,le_rfl⟩
      rw [← eqn, ← T.high _ le_rfl]
      exact ⟨T.collarDiffeo.mono dt, T.collarDiffeo.mono xt⟩
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc T.outerWidth.prop.1.le r.continuous.continuousOn h
    exact ⟨u, hu, by rw [← T.sync _ hu, T.exists_interpolation.time, e]; rfl⟩

  have ht := T.agreesAt t.val ⟨t.prop.1.le, xt⟩
  have k := T.agreesAt u hu
  have narrow := eqn ▸ k.1
  have eq := (T.adjustedChart.when x (t := t) narrow).trans eqn.symm
  have slab := A.slab ⟨hu.1, hu.2.trans_lt T.outerWidth.prop.2⟩ k.1
  right
  rw [← eq] at slab
  refine ⟨slab, ?_, _, γ, A.agreesAt x ht, k.2 _ eq⟩
  rw [← M.toCollaredPiece.innerCollar_embedding.map_nhds_eq]
  exact eventually_map.mpr ((A.page x ht.1).trans (T.adjustedChart.page x narrow).symm)

end CollarInterpolation
end Excision.BoundaryComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.BoundaryComparison
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Manifold.Gluing Manifold.Cutting Skein Skein.SeparatingCut
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily

variable {S : Ambient} {a b : Boundary S} {α : PhasedBoundary a} {β : PhasedBoundary b}
  {W : OrientedAmbient}
  {c : Boundary S} {γ : PhasedBoundary c}
  {M : Manifold.Collars.CompactPiece 3} {y : BoundaryChart S M.toCollaredPiece.orientedBoundary}
    {p : SeparatingCut.PhasedFilling α β}

variable {a' b' a'' b'' c' : Boundary S} {α' : PhasedBoundary a'} {β' : PhasedBoundary b'}
  {α'' : PhasedBoundary a''} {β'' : PhasedBoundary b''}
  {p' : SeparatingCut.PhasedFilling α' β'} {q : SeparatingCut.PhasedFilling α'' β''}
    {δ : PhasedBoundary c'}

variable {A : PieceChart y p γ} {B : PieceChart y p' δ} {g : CylinderChart y q γ δ}
  {r : BoundaryComparison.CollarShift}

open Skein.BallReparametrization

lemma Extends.weight_eq (h : Extends p p') (w : SlabChart a' b' W) :
    weight parity (w.items p.rep.slots) = (BoundaryComparison.degree p).1 := by
  have aux (l : List (Slot S)) (hl : l ⊆ p.rep.slots) :
      weight parity (w.items l) = (l.map Slot.deg).sum.1 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have hi : i.Fits a'.time b'.time :=
        fun _ hx => h.1 (p.rep.valid.fits _ (hl (.head ..)) hx)
      rw [w.items_cons hi, weight, List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons, Prod.fst_add, ← ih (fun _ hx => hl (.tail _ hx))]
      rfl
  simpa [BoundaryComparison.degree] using aux _ (List.Subset.refl _)

def SignedLabelOrder (p : SeparatingCut.PhasedFilling α β) (q : SeparatingCut.PhasedFilling α'' β'')
    (p' : SeparatingCut.PhasedFilling α' β') (s : ℂ) :
    Prop :=
  (s = 1 ∧ p'.rep.slots = q.rep.slots ++ p.rep.slots) ∨
  (s = koszulSign (BoundaryComparison.degree p).1 (BoundaryComparison.degree q).1 ∧ p'.rep.slots =
      p.rep.slots ++ q.rep.slots)

theorem apply_pieceEvaluation (h : Aligned A B g r)
    (ep : Extends p p') (eq : Extends q p') {s} (ho : SignedLabelOrder p q p' s) :
    ∃ z, Applied g.cylinderMovie A.pieceMovie z ∧
      ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
        (v : EnhancedSewing.PhasedFilling S.ballData M (y.wire δ) → V),
      RespectsRelations PhasedFilling.toPhasedDiagram v → v B.pieceMovie = s • v z := by
  obtain ⟨T⟩ := h.collarInterpolation
  let w := T.adjustedChart.chart
  let l := w.items q.rep.slots
  have path :
      SignedEquivalence T.adjustedChart.pieceMovie.diagram.list (l ++ A.pieceMovie.diagram.list)
        s := by
    have start :
        SignedEquivalence T.adjustedChart.pieceMovie.diagram.list (l ++ w.items p.rep.slots) s := by
      change SignedEquivalence (w.items p'.rep.slots) _ _
      rcases ho with ⟨rfl,form⟩|⟨rfl,form⟩
      · rw [form, w.items_append]; exact .refl _
      · rw [form, w.items_append, ← ep.weight_eq w, ← eq.weight_eq w]
        exact .block ..
    rw [← mul_one s]; exact
      start.trans ((SignedEquivalence.germ (T.compatible_pieceChart.sends ep)).symm.prefixWith l)
  refine ⟨filling T.adjustedChart.pieceMovie path.equivalent,
    ⟨T.innerWidth, T.outerWidth, T.lt, fun z hz => A.boundary (T.agreesAt _ ⟨z.2.prop.1.le, le_of_lt hz⟩),
      ?_, fun _ hx => (T.compatible_pieceChart.read ep hx).2.symm, l, rfl,
      T.cylinder.sends eq, T.cylinder.frame eq, T.cylinder.phase eq⟩, ?_⟩

  · intro x hx
    have e := (T.compatible_pieceChart.read ep hx).1.symm
    rw [pullFrame_id] at e
    exact e
  · intro _ _ _ v hv
    rw [← hv.isotopy T.adjustedChart.pieceMovie B.pieceMovie T.exists_interpolation.moved]
    exact evalEqSmul_filling hv path rfl (fun _ _ => rfl)

end Excision.BoundaryComparison

end

end OAI.Geometry.ExoticSphere
