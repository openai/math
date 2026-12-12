import OAI.Geometry.Manifold.Collars.OrientedCuts
import OAI.Geometry.Skein.WeightedTangle.ArcSubdivision.Partitions

/-!
Doubling the chamber across its boundary extends collar charts and their transverse orientations.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)

namespace ArcSubdivision

def DoubledChamber (M : Manifold.Collars.CollaredPiece 2)
    (X : Manifold.Collars.OrientedManifold 3) :=
  Manifold.Collars.OrientedCut X M.cell.neg M.cell

namespace DoubledChamber
variable {P : Topology.Prism} {X : Manifold.Collars.OrientedManifold 3}
  {M : Manifold.Collars.CollaredPiece 2} (B : DoubledChamber M X)

abbrev split : Manifold.Collars.OrientedCut X M.cell.neg M.cell := B

abbrev e : Manifold.Collars.OrientedEmbedding M.inside X := B.split.right

theorem j_emb : IsClosedEmbedding B.split.j := B.split.pushout.closed_right

theorem e_f (x) : B.e.f x = B.split.j (M.interiorInclusion x) :=
  congrFun B.split.viaRight x

def edge (x : M.bd.X) := B.split.j (M.body.collar.boundary x)

theorem edge_away (x) : B.edge x ∉ range B.e.f := by
  rintro ⟨y, h⟩
  rw [e_f, edge] at h
  exact M.body.inner_not_boundary y ⟨x, B.j_emb.injective h.symm⟩

def clip (t : ℝ) : Band :=
  if h : t ∈ Band then ⟨t, h⟩ else ⟨0, by constructor <;> norm_num⟩

def turn (b : Bool) (t : ℝ) : ℝ := if b then -t else t

def depth (b : Bool) (t : ℝ) : Band := clip (turn b t)

theorem depth_zero (b) : depth b 0 = Band.pos 0 := by
  have h : (0:ℝ) ∈ Band := by constructor <;> norm_num
  simp [depth, turn, clip, h]; rfl

def collarChart (u : Port M) : PortCoordinates → X.X :=
  B.split.tube ∘ Prod.map u.chart (depth u.out)

theorem collarChart_zero (u : Port M) :
    B.collarChart u 0 = B.edge u.center := by
  change B.split.tube (u.center, depth u.out 0) = _
  rw [depth_zero, B.split.toCollarGluing.tube_pos]
  rfl

theorem turn_band (b) {t : ℝ} (ht : t ∈ Band) : turn b t ∈ Band := by
  cases b
  · exact ht
  · exact ⟨neg_lt_neg ht.2, neg_lt.mp ht.1⟩

theorem depth_val (b) {t : ℝ} (ht : t ∈ Band) :
    (depth b t).val = turn b t := by
  simp [depth, clip, turn_band b ht]

theorem clip_pos :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.realOrientation
      Manifold.Orientation.bandOrientation clip 0 := by
  apply (Manifold.Orientation.positive_band_val.pointwise _).of_comp_left Subtype.val_injective
  apply ((Manifold.Orientation.PreservesOrientation.identity
        Manifold.Orientation.realOrientation).pointwise 0).germ
  filter_upwards [isOpen_Ioo.mem_nhds
    (show (0:ℝ) ∈ Band by constructor <;> norm_num)] with t ht
  exact (depth_val false ht).symm

theorem depth_pos (b) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.realOrientation
      (if b then Manifold.Orientation.bandOrientation.neg else Manifold.Orientation.bandOrientation)
      (depth b) 0 := by
  cases b
  · exact clip_pos
  · exact ((Manifold.Orientation.negative_real (f := fun t => -t) (by fun_prop)
          (fun _ => by simp)).pointwise 0).comp
      (show Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.realOrientation.neg Manifold.Orientation.bandOrientation.neg clip (-(0 : ℝ)) from by rw [neg_zero]; exact clip_pos.neg)

theorem pos_collarChart (u : Port M) :
    Manifold.Orientation.PreservesOrientationAt ambientOrientation X.orientation (B.collarChart u)
      (0 : PortCoordinates) := by
  have j := u.pos.prod (depth_pos u.out)
  have r := B.split.pos_run
  rw [Manifold.Orientation.withBand_eq] at r
  have m :
      Manifold.Cutting.Orientation.boundary M.cell.neg.toRegionOver M.cell.neg.orientation =
        M.orientedBoundary.orientation.neg := by
    rw [show M.orientedBoundary.orientation = _ from B.split.rims]
    rw [Manifold.TangentOrientation.AtlasOrientation.neg_neg]
  erw [m] at r
  by_cases h : u.out = true
  · rw [ite_eq_left h, ite_eq_left h, Manifold.Orientation.rightFirst_neg_right,
        ← Manifold.Orientation.rightFirst_neg_left] at j
    exact j.comp (r.pointwise _)
  rw [ite_eq_right h, ite_eq_right h] at j
  exact j.comp (r.pointwise _)

theorem orientedChart {u : P → Port M} (h : PortPlot u) (p : P) :
    OrientedChart X (fun q => B.collarChart (u q)) p (0 : PortCoordinates) := by
  have dp : PlotAt PortSpace openBand (fun q z => depth (u q).out z.2) p (0 : PortCoordinates) := by
    apply (PlotAt.const (SmoothAt.comp (A := PortSpace) (B := LineM) (C := openBand)
      (x := (0 : PortCoordinates)) (f := Prod.snd) (g := depth (u p).out)
      (LocalDiffeoAt.smoothAt (depth_pos (u p).out).regular) smoothAt_snd)).congr
    exact .of_forall fun z => congrArg (fun b => depth b z.2.2) (h.1 p z.1).2
  have ch : PlotAt PortSpace M.bd (fun q z => (u q).chart z.1) p (0 : PortCoordinates) :=
    (h.2 p).comp (A := PortSpace) (B := ArcSubdivision.disk) (f := fun _ z => z.1) (.const smoothAt_fst)
  exact ⟨(ch.pair dp).then_smoothGerm (B := M.bd.prod openBand)
    (LocalDiffeoAt.smoothAt (B.split.pos_run.regular _)), B.pos_collarChart _⟩

lemma seam (x : Plane) (u : Port M) : B.collarChart u (x, 0) = B.edge (u.chart x) := by
  rw [collarChart, comp_apply, Prod.map_apply, depth_zero, B.split.toCollarGluing.tube_pos]
  rfl

lemma inc_val (b : Bool) (z : HalfCollar) : depth b (inc b z).2 = Band.pos (toHalf z.2) := by
  have tz : z.2.val ∈ Band :=
    ⟨lt_trans (by norm_num) z.2.property.1, z.2.property.2⟩
  apply Subtype.ext
  erw [depth_val b (turn_band b tz)]
  cases b
  · rfl
  · exact neg_neg _

lemma collarChart_inc (u : Port M) (z : HalfCollar) :
    B.collarChart u (inc u.out z) = B.e.f (u.half z) := by
  change B.split.tube (u.chart z.1, depth u.out (inc u.out z).2) =
    B.e.f (M.body.innerCollar _)
  rw [inc_val, B.split.toCollarGluing.tube_pos, e_f]
  exact congrArg _ (M.body.map_innerCollar (u.chart z.1, z.2)).symm

lemma collarChart_wrong (u : Port M) {b} (h : b ≠ u.out) (z : HalfCollar) :
    B.collarChart u (inc b z) ∉ range B.split.j := by
  rw [collarChart, comp_apply, Prod.map_apply, B.split.run_j, not_le]
  have tz : z.2.val ∈ Band :=
    ⟨lt_trans (by norm_num) z.2.property.1, z.2.property.2⟩
  erw [depth_val u.out (turn_band b tz)]
  generalize u.out = d at *
  cases b <;> cases d
  · contradiction
  · exact neg_neg_of_pos z.2.property.1
  · exact neg_neg_of_pos z.2.property.1
  contradiction

theorem edge_emb : IsEmbedding B.edge :=
  B.j_emb.isEmbedding.comp M.body.collar.isClosedEmbedding_boundary.isEmbedding

end DoubledChamber

variable {P : Topology.Prism} {p : P} {X : Manifold.Collars.OrientedManifold 3}
  {M : Manifold.Collars.CollaredPiece 2}

abbrev halfTransverseOrientation (b : Bool) :=
  Manifold.Orientation.rightFirst transverseOrientation
    (if b then Manifold.Orientation.openIntervalOrientation.neg else
      Manifold.Orientation.openIntervalOrientation)

theorem inc_positive (b : Bool) :
    Manifold.Orientation.PreservesOrientation (halfTransverseOrientation b) ambientOrientation
      (inc b) := by
  cases b
  · exact (Manifold.Orientation.PreservesOrientation.identity transverseOrientation).prod
      Manifold.Orientation.positive_pos_val
  exact (Manifold.Orientation.PreservesOrientation.identity transverseOrientation).prod
    ((Manifold.Orientation.positive_pos_val.comp
    (Manifold.Orientation.negative_real (f:=fun t => -t) (by fun_prop) (fun _ => by simp))).negL)

theorem port_positive (v : Port M) (t : OpenUnit) :
    Manifold.Orientation.PreservesOrientationAt (halfTransverseOrientation v.out)
      M.inside.orientation v.half ((0 : Plane), t) := by
  have r :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
          M.orientedBoundary.orientation Manifold.Orientation.openIntervalOrientation).neg
        M.inside.orientation M.body.innerCollar := by
    rw [← Manifold.Orientation.withOpenInterval_eq]
    exact Manifold.Orientation.positive_innerCollar M.cell.toRegionOver _
  have k :=
    v.pos.prod ((Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.openIntervalOrientation).pointwise t)
  unfold halfTransverseOrientation
  split
  · rw [ite_eq_left (by assumption)] at k
    rw [Manifold.Orientation.rightFirst_neg_right]
    exact k.neg.comp (r.pointwise _)
  rw [ite_eq_right (by assumption), Manifold.Orientation.rightFirst_neg_left] at k
  exact k.comp (r.pointwise _)

abbrev depthFilter := comap (Subtype.val : OpenUnit → ℝ) (𝓝 0)

lemma depthFilter_ne : depthFilter.NeBot := by
  rw [depthFilter, comap_neBot_iff]

  intro s hs
  obtain ⟨t, ht, th⟩ := (mem_closure_iff_nhds.mp
    (show (0 : ℝ) ∈ closure (Ioo 0 1) by rw [closure_Ioo (by norm_num)]; norm_num)
    s hs)
  exact ⟨⟨t, th⟩, ht⟩

lemma depthFilter_halfGerm (p : P) :
    Tendsto (fun t => (p, (0 : Plane), t)) depthFilter (halfGerm p) :=
  tendsto_const_nhds.prodMk (tendsto_const_nhds.prodMk tendsto_id)

variable {I : Type} {L : I → Manifold.Collars.CollaredPiece 2} {s : P → WeightedTangle.Site M}
  {t : P → ∀ i, WeightedTangle.Site (L i)}
  {A : ∀ q, ColoredOp (t q) (s q)}

theorem atInput_orientedChart {f c b i u} (h : Seam A p f c) (a : AtInput A p f c b i u) :
    OrientedChart M.inside f p 0 := by
  refine ⟨h.plot, ?_⟩
  have st :=
    Manifold.Orientation.stable_positiveAt (P := PortSpace) ambientOrientation M.inside.orientation
      (fun _ => f p) id
    (p := (0 : PortCoordinates)) ((LocalDiffeoAt.smoothAt h.localDiffeoAt).comp smoothAt_snd).atPoint
    smoothAt_id.atPoint h.localDiffeoAt
  have n := (halfGerm_inc p b).comp (depthFilter_halfGerm p)
  have := depthFilter_ne
  obtain ⟨t, r, k⟩ := ((n.snd_nhds.eventually st).and
    ((depthFilter_halfGerm p).eventually (halfGerm_around a.2.2))).exists
  have d := (port_positive (u p) t).comp (((A p).placements i).preservesOrientation.pointwise _)
  rw [a.2.1] at d
  have g :=
    ((inc_positive b).pointwise _).of_comp_right (g := f p) (w := M.inside.orientation)
      (d.germ (f' := f p ∘ inc b) k)
  exact (r g.regular).mp g

variable {Y : Manifold.Collars.OrientedManifold 3}

private def framePlacement (f : Manifold.Collars.OrientedEmbedding X Y) :
    GaugedPlacements (fun _ : Unit => X) Y :=
  ⟨fun _ => f, fun _ _ n => (n rfl).elim, fun _ => 1⟩

def pushFrame (f : Manifold.Collars.OrientedEmbedding X Y) (w : Frame X.toOpenManifold) :
    Frame Y.toOpenManifold :=
  ((framePlacement f).glueFields (fun _ => makeField w 1) 0).frame

lemma pushFrame_back (f : Manifold.Collars.OrientedEmbedding X Y) (w : Frame X.toOpenManifold) :
    pullFrame X.toOpenManifold (B := Y.toOpenManifold) f.f (pushFrame f w) = w :=
  congrArg Field.frame (((framePlacement f).extendsFields (fun _ => makeField w 1) 0).read ())

lemma OrientedChart.push {g : ChartFamily P X} {z} (h : OrientedChart X g p z)
    (f : Manifold.Collars.OrientedEmbedding X Y) :
    OrientedChart Y (fun q => f.f ∘ g q) p z :=
  ⟨h.plot.then_smoothGerm (place_here f _).smoothAt, h.pos.comp
      (f.preservesOrientation.pointwise _)⟩

lemma OrientedChart.matchesAxis_push {g : ChartFamily P X} {z c} (h : OrientedChart X g p z)
    (f : Manifold.Collars.OrientedEmbedding X Y)
    {W : P → ℝ → Frame X.toOpenManifold} :
    MatchesAxis (fun q d => pushFrame f (W q d)) c (fun q => f.f ∘ g q) (p, z) ↔
      MatchesAxis W c g (p, z) := by
  unfold MatchesAxis
  apply forall_congr'
  intro d
  dsimp only
  erw [← h.localDiffeoAt.smoothAt.pullFrame_comp (place_here f _).smoothAt, pushFrame_back]

lemma DoubledChamber.collarChart_matchesAxis (B : DoubledChamber M X) {u} (r : IsPortSection s u)
    (h : SitePlot s)
    {x : ∀ q, ColoredTangle (s q)} (hx : ColoredTanglePlot x) (p : P) :
    ∀ᶠ y in halfGerm p, MatchesAxis (fun q d => pushFrame B.e ((x q).profile d))
      (u p).weight (fun q => B.collarChart (u q)) (y.1, inc (u p).out y.2) := by
  have filled : ∀ᶠ y in halfGerm p, ∀ d,
      pullFrame HalfSpace (u y.1).half ((x y.1).profile d) y.2 =
        pullFrame HalfSpace (B := PortSpace) (inc (u p).out) (weightedAxis (u p).weight d) y.2 := by
    refine eventually_forall_of_cofinite ?_ fun d => r.half_fill h d (hx.1 d) _ _
    filter_upwards [hx.2.zero, weightedAxis_zero (u p).weight] with d e g y
    rw [e, g, pullFrame_zero, pullFrame_zero]
  filter_upwards [filled, (halfGerm_inc p (u p).out).eventually
      (B.orientedChart (r.plot h) p).plot.smoothGerm,
    (halfGerm_port p).eventually ((r.plot h).2 p).smoothGerm] with ⟨q, z⟩ fi bs us d
  have uc : SmoothAt HalfSpace (Inner M) (u q).half z :=
    PlotAt.post ((PlotAt.post smoothAt_fst us).pair smoothAt_snd)
      (LocalDiffeoAt.smoothAt (M.body.innerCollar_local _))
  have eq : B.collarChart (u q) ∘ inc (u p).out = B.e.f ∘ (u q).half := by
    rw [((r.plot h).1 p q).2]
    exact funext (B.collarChart_inc _)
  apply (inc_here (u p).out z).cancel.mp
  erw [(inc_here (u p).out z).smoothAt.pullFrame_comp bs, eq,
    ← uc.pullFrame_comp (place_here B.e _).smoothAt, pushFrame_back]
  exact fi d

end ArcSubdivision

end

end OAI.Geometry.Skein.WeightedTangle
