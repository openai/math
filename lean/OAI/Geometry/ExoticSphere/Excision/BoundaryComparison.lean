import OAI.Geometry.ExoticSphere.Decomposition.HeightCuts
import OAI.Geometry.ExoticSphere.Detection.MovieRealization
import OAI.Geometry.ExoticSphere.Excision.PieceCharts
import OAI.Geometry.ExoticSphere.SurfaceDegree

/-!
Stacking cylinder movies compares the product evaluations on the two sides and identifies their
boundary labels.
-/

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

private lemma exists_midpointReparam {a b c : ℝ} (ab : a < b) (bc : b < c)
    (h k : OpenUnit) (hk : k.val < 1/2) :
    ∃ p : CollarDiffeo, let t := linearProfile _ _ (ab.trans bc) ∘ p
      t (1/2) = b ∧
      (∀ r ∈ Icc h.val (1-h.val), t (r/2) = linearProfile a b ab r) ∧
      (∀ r ∈ Icc k.val (1-k.val), t ((1+r)/2) = linearProfile b c bc r) := by
  let lower :=
    (Manifold.Collars.IncreasingDiffeo.affine 2 0 (by norm_num)).trans (linearProfile a b ab)
  let upper :=
    (Manifold.Collars.IncreasingDiffeo.affine 2 (-1) (by norm_num)).trans (linearProfile b c bc)
  have lo r : lower (r/2) = linearProfile a b ab r :=
    congrArg (linearProfile _ _ ab) (show 2 * (r/2) + 0 = r by ring)
  have hi r : upper ((1+r)/2) = linearProfile b c bc r :=
    congrArg (linearProfile _ _ bc) (show 2 * ((1+r)/2) + (-1) = r by ring)
  have l0 : lower 0 = a := by simpa using (lo 0).trans linearProfile_zero
  have lm := (lo 1).trans linearProfile_one
  have um : upper (1/2) = b := by simpa using (hi 0).trans linearProfile_zero
  have u1 : upper 1 = c := by convert (hi 1).trans linearProfile_one using 2; norm_num
  let base := linearProfile _ _ (ab.trans bc)
  let l := lower.trans base.symm
  let u := upper.trans base.symm

  have bl r : base (l r) = lower r := base.right _
  have bu r : base (u r) = upper r := base.right _
  have start : l 0 = 0 := base.inj (((bl 0).trans l0).trans linearProfile_zero.symm)
  have stop : u 1 = 1 := base.inj (((bu 1).trans u1).trans linearProfile_one.symm)
  have across : l (1/2) = u (1/2) :=
    congrArg base.symm (lm.trans um.symm)
  have s := h.prop.1
  have v := h.prop.2
  have d := k.prop.1
  have z : 1-k.val/2 < 1 := by linarith
  obtain ⟨u', left, right⟩ := splice u .refl z ((u.strict z).trans_eq stop)
  have knot : l (1/2) < u' ((1+k.val)/2) := by
    rw [(left ((1+k.val)/2) (by linarith)).eq_of_nhds, across]
    exact u.strict (by linarith)
  obtain ⟨p, L, U⟩ := CollarDiffeo.exists_matching_germs l u' (x := h.val/2)
    (by linarith) (by linarith) (by linarith) (by linarith) start knot (right _ le_rfl)
  refine ⟨p, ((congrArg base (L (1/2) ⟨by linarith, le_rfl⟩).eq_of_nhds).trans
    (bl _)).trans lm, ?_, ?_⟩
  · rintro r ⟨s', v'⟩
    exact ((congrArg base (L (r/2) ⟨by linarith, by linarith⟩).eq_of_nhds).trans
      (bl _)).trans (lo _)
  · rintro r ⟨s', v'⟩
    exact ((congrArg base ((U ((1+r)/2) (by linarith)).trans
      (left _ (by linarith))).eq_of_nhds).trans (bu _)).trans (hi _)

variable {c : Boundary S} {γ : PhasedBoundary c}

private lemma seam (q : PhasedFilling β γ) (p : PhasedFilling α β) {x : S.X}
    (hx : S.height x = b.time) : AgreesAt (q.glue p) β x := by
  have hi := (near_floor q).self_of_nhds x hx
  refine ⟨hi.mem_collar, (q.rep.glue_left p.rep hx.ge).trans hi.frame,
    (q.glue_left p hx.ge).trans hi.phase, ?_⟩
  change x ∉ bodies (q.rep.slots ++ p.rep.slots)
  rw [bodies_append]
  exact not_or.mpr ⟨hi.avoidsSlots, ((near_ceiling p).self_of_nhds x hx).avoidsSlots⟩

lemma exists_stackedMovie {N : Manifold.Collars.OrientedManifold 3} {y : BoundaryChart S N}
    (hy : y.positive)
    (ha : a.time ∈ collarInterval) (hb : b.time ∈ collarInterval) (hc : c.time ∈ collarInterval)
    (q : PhasedFilling β γ) (p : PhasedFilling α β) :
    ∃ r, (cylinderChartOfSlice hy hb hc q).cylinderMovie.Stacks
      (cylinderChartOfSlice hy ha hb p).cylinderMovie r ∧
      r.toPhasedDiagram.AmbientIsotopic (cylinderChartOfSlice hy ha hc
          (q.glue p)).cylinderMovie.toPhasedDiagram := by
  let j := cylinderChartOfSlice hy ha hb p
  let k := cylinderChartOfSlice hy hb hc q
  let l := cylinderChartOfSlice hy ha hc (q.glue p)
  obtain ⟨r, m, lo, hi⟩ :=
    exists_midpointReparam p.rep.valid.lt q.rep.valid.lt j.collarWidth k.collarWidth k.trim_small
  obtain ⟨g, moved, eqn⟩ := l.adjust r
  have gt : g.height = linearProfile _ _ (p.rep.valid.lt.trans q.rep.valid.lt) ∘ r := eqn
  rw [← gt] at m lo hi
  have g0 : g.height 0 = a.time := by rw [gt,comp_apply,r.zero,linearProfile_zero]
  have g1 : g.height 1 = c.time := by rw [gt,comp_apply,r.one,linearProfile_one]
  have mono : Monotone g.height := by rw [gt]; exact (linearProfile ..).mono.comp r.mono

  have low : CompatibleCharts p j.chart g.chart (Prod.map id lower) :=
    j.fits
      (fun x => (localDiffeoAt_id (A := N.toOpenManifold)).prod
        (show LocalDiffeoAt openUnitInterval openUnitInterval lower _ from SurfaceDegree.lower_pos.1.regular _) |>.smoothAt)
      (funext fun x => congrFun g.page (x.1, lower x.2))
      (fun u => g.height (u/2)) (fun x => g.height_eq (x.1, lower x.2))
      (.inl fun _ _ h => mono (by linarith))
      ((by simpa using g0 : g.height (0/2) = a.time).trans (linearProfile_zero (h := p.rep.valid.lt)).symm)
      (m.trans (linearProfile_one (h := p.rep.valid.lt)).symm) (fun u => lo u)
  have high : CompatibleCharts q k.chart g.chart (Prod.map id upper) :=
    k.fits
      (fun x => (localDiffeoAt_id (A := N.toOpenManifold)).prod
        (show LocalDiffeoAt openUnitInterval openUnitInterval upper _ from SurfaceDegree.upper_pos.1.regular _) |>.smoothAt)
      (funext fun x => congrFun g.page (x.1, upper x.2))
      (fun u => g.height ((1+u)/2)) (fun x => g.height_eq (x.1, upper x.2))
      (.inl fun _ _ h => mono (by linarith))
      ((by simpa using m : g.height ((1+0)/2) = b.time).trans (linearProfile_zero (h := q.rep.valid.lt)).symm)
      ((by norm_num; exact g1 : g.height ((1+1)/2) = c.time).trans (linearProfile_one (h := q.rep.valid.lt)).symm) (fun u => hi u)

  have bl := extends_lower q p
  have bu := extends_upper q p
  refine ⟨g.cylinderMovie, ⟨⟨(low.frame bl).symm, (high.frame bu).symm, ?_,
      _, _, high.sends bu, low.sends bl, g.chart.items_append _ _⟩,
    low.phase bl, high.phase bu⟩, moved⟩
  exact fun x => (g.boundary (seam q p
    ((g.height_eq (x,⟨1/2,by norm_num⟩)).trans m))).1.trans
      (pullFrame_fst (A := N.toOpenManifold) (B := openUnitInterval) _ _)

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
open Decomposition Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily

set_option maxRecDepth 8192
open Detection.Cutting Skein.RelativeFilling Skein.RelativeFilling.Presentation Skein.Retiming
variable {a b c : PhasedLink closedStage} {i j : Height}

def boundaryChart : BoundaryChart closedStage heightSplitting.Y :=
  ⟨HeightCuts.separatorAtlas, inferInstanceAs (Nonempty boundary.X)⟩

lemma boundaryChart_positive : boundaryChart.positive :=
  fun x _ ht => (HeightCuts.positive_strip heightSplitting ⟨_, ht⟩ x).comp
    (HeightCuts.positive_sphere.pointwise _)

lemma boundaryIdentification : RealizesDecorations heightSplitting := fun a =>
  ⟨boundaryChart.wire (a.color ⟨0, by norm_num [levels]⟩), rfl, rfl⟩

abbrev reflectedBoundaryChart :
    BoundaryChart closedStage heightSplitting.eastPiece.toCollaredPiece.orientedBoundary :=
  boundaryChart.orient heightSplitting.east.outward

def forwardChart (p : Presentation.Cylinder a b i j) :=
  cylinderChartOfSlice (a := a.face i) (b := b.face j) boundaryChart_positive (cutTime i).prop
    (cutTime j).prop p

def reversedChart (p : Presentation.Cylinder a b i j) :
    CylinderChart reflectedBoundaryChart p (b.color j) (a.color i) :=
  (forwardChart p).reflect heightSplitting.opposite

lemma range_interior {M : Manifold.Collars.CompactPiece 3} {X : Type} [TopologicalSpace X]
    {b : Collar M.bd.X X}
    (s : CollarGluing M.body.collar b closedStage.X) :
    range (s.i ∘ M.toCollaredPiece.interiorInclusion) = (range s.j)ᶜ := by
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩ hx
    exact (M.body.mem_inner_iff _).mp ⟨x, rfl⟩ ((s.pushout.mem_right_iff _).mp hx)
  · intro x hx
    obtain ⟨y, rfl⟩ := (s.pushout.onto x).resolve_right hx
    obtain ⟨z, rfl⟩ := (M.body.mem_inner_iff y).mpr ((s.pushout.mem_right_iff y).not.mp hx)
    exact ⟨_, rfl⟩

abbrev chartAtHeight (i : Height) := heightSplitting.cutAt (cutTime i)

def west (a : PhasedLink closedStage) (i : Height) :
    SlabChart closedStage.lo (a.face i) (fillingDomain heightSplitting.westPiece) where
  f := (chartAtHeight i).gluing.i ∘ heightSplitting.westPiece.toCollaredPiece.interiorInclusion
  orientation := heightSplitting.west.orientation
  orientation_eq := rfl
  pos := (chartAtHeight i).west.comp HeightCuts.positive_sphere
  inj := (chartAtHeight i).gluing.pushout.closed_left.injective.comp heightSplitting.westPiece.toCollaredPiece.interiorInclusion_embedding.injective
  onto := (range_interior (M := heightSplitting.westPiece) (chartAtHeight i).gluing).trans (by
    erw [(chartAtHeight i).upper]
    exact Set.ext fun x => (not_le (a := i.val) (b := closedStage.height x)).trans (and_iff_right (closedStage.bounds x).1).symm)
  ne := boundaryChart.ne.elim fun x => ⟨heightSplitting.westPiece.body.innerCollar (x, ⟨1/2, by norm_num⟩)⟩

def east (a : PhasedLink closedStage) (i : Height) :
    SlabChart (a.face i) closedStage.hi (fillingDomain heightSplitting.eastPiece) where
  f := (chartAtHeight i).gluing.j ∘ heightSplitting.eastPiece.toCollaredPiece.interiorInclusion
  orientation := heightSplitting.east.orientation
  orientation_eq := rfl
  pos := (chartAtHeight i).east.comp HeightCuts.positive_sphere
  inj := (chartAtHeight i).gluing.pushout.closed_right.injective.comp heightSplitting.eastPiece.toCollaredPiece.interiorInclusion_embedding.injective
  onto := (range_interior (M := heightSplitting.eastPiece) (chartAtHeight i).gluing.swap).trans (by
    change (range (chartAtHeight i).gluing.i)ᶜ = _
    erw [(chartAtHeight i).lower]
    exact Set.ext fun x => (not_le (a := closedStage.height x) (b := i.val)).trans (and_iff_left (closedStage.bounds x).2).symm)
  ne := boundaryChart.ne.elim fun x => ⟨heightSplitting.eastPiece.body.innerCollar (x, ⟨1/2, by norm_num⟩)⟩

lemma run_west (a i x t) :
    (west a i).f (heightSplitting.westPiece.body.innerCollar (x, t)) =
      (chartAtHeight i).gluing.tube (x, Band.neg (toHalf t)) :=
  (congrArg _ (heightSplitting.westPiece.toCollaredPiece.interiorInclusion_innerCollar x t)).trans
    ((chartAtHeight i).gluing.tube_neg x (toHalf t)).symm

lemma run_east (a i x t) :
    (east a i).f (heightSplitting.eastPiece.body.innerCollar (x, t)) =
      (chartAtHeight i).gluing.tube (x, Band.pos (toHalf t)) :=
  (congrArg _ (heightSplitting.eastPiece.toCollaredPiece.interiorInclusion_innerCollar x t)).trans
    ((chartAtHeight i).gluing.tube_pos x (toHalf t)).symm

def westernChart (p : LowerCap a i) :
    PieceChart (M := heightSplitting.westPiece) boundaryChart p (a.color i) where
  chart := west a i
  height t := i.val - 10*t
  continuous := by fun_prop
  rise x t ht := by
    rw [run_west,
      show Band.neg (toHalf t) = shift (cutTime i) ⟨_, ht⟩ from
        Subtype.ext (by change -t.val = (i.val - 10*t.val - i.val)/10; ring)]
    exact (chartAtHeight i).collar_eq _ x
  start := by rw [mul_zero,sub_zero]; exact ⟨(cutTime i).prop,p.rep.valid.lt.le,le_refl i.val⟩
  agreesOnSlice := by rw [mul_zero,sub_zero]; exact near_ceiling p

def easternChart (p : UpperCap a i) :
    PieceChart (M := heightSplitting.eastPiece) reflectedBoundaryChart p (a.color i) where
  chart := east a i
  height t := i.val + 10*t
  continuous := by fun_prop
  rise x t ht := by
    rw [run_east,
      show Band.pos (toHalf t) = shift (cutTime i) ⟨_, ht⟩ from
        Subtype.ext (by change t.val = (i.val + 10*t.val - i.val)/10; ring)]
    exact (chartAtHeight i).collar_eq _ x
  start := by rw [mul_zero,add_zero]; exact ⟨(cutTime i).prop,le_refl i.val,p.rep.valid.lt.le⟩
  agreesOnSlice := by rw [mul_zero,add_zero]; exact near_floor p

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
open Decomposition Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily

set_option maxRecDepth 8192
open Detection.Cutting Skein.RelativeFilling Skein.RelativeFilling.Presentation Skein.Retiming
variable {a b c : PhasedLink closedStage} {i j : Height}

open MarkedCylinder (grading)

section
variable {u v : Boundary closedStage} {α : PhasedBoundary u} {β : PhasedBoundary v}
  {W : OrientedAmbient}

theorem degree_eq (p : SeparatingCut.PhasedFilling α β) :
    BoundaryComparison.degree p = grading.deg p.rep := by
  have h (i : Bidegree) : grading.scale i = i := Prod.ext rfl (one_mul _)
  rw [GradingRule.deg, h]; rfl

theorem preserves_framedDiagram (w : SlabChart u v W) (p : SeparatingCut.PhasedFilling α β) :
    RepresentsFilling w.f p (w.framedDiagram p) :=
  ⟨fun _ => rfl, rfl, w.carries p⟩

end

def readCylinder (p : Presentation.Cylinder a b i j) :
    PhasedFilm closedStage.ballData (boundaryIdentification.tangle a)
      (boundaryIdentification.tangle b) := (forwardChart p).cylinderMovie

def readEast (p : UpperCap a i) :
    EnhancedSewing.PhasedFilling closedStage.ballData heightSplitting.eastPiece
      (heightSplitting.reorient (boundaryIdentification.tangle a)) := (easternChart p).pieceMovie

def readWest (p : LowerCap a i) :
    EnhancedSewing.PhasedFilling closedStage.ballData heightSplitting.westPiece
      (boundaryIdentification.tangle a) := (westernChart p).pieceMovie

theorem labelsCylinder (a b : PhasedLink closedStage) (i j : Height) :
    FillingRealization PhasedFilm.toPhasedDiagram PhasedFilm.eval
      (cylinderEmbedding heightSplitting i j) (@readCylinder a b i j) where
  represents p := preserves_framedDiagram (forwardChart p).chart p
  degree_eq p := (forwardChart p).degree.trans (degree_eq p)
  respectsEdits v h e := (forwardChart e.source).chart.respects_pulled_relation readCylinder _ rfl v h e

theorem labelsEast (a : PhasedLink closedStage) (i : Height) :
    FillingRealization PhasedFilling.toPhasedDiagram (fun p => p.diagram.degree)
      ((chartAtHeight i).gluing.j ∘ heightSplitting.eastPiece.toCollaredPiece.interiorInclusion)
        (@readEast a i) where
  represents p := preserves_framedDiagram (east a i) p
  degree_eq p := ((east a i).degree p).trans (degree_eq p)
  respectsEdits v h e := (east a i).respects_pulled_relation readEast _ rfl v h e

theorem labelsWest (a : PhasedLink closedStage) (i : Height) :
    FillingRealization PhasedFilling.toPhasedDiagram (fun p => p.diagram.degree)
      ((chartAtHeight i).gluing.i ∘ heightSplitting.westPiece.toCollaredPiece.interiorInclusion)
        (@readWest a i) where
  represents p := preserves_framedDiagram (west a i) p
  degree_eq p := ((west a i).degree p).trans (degree_eq p)
  respectsEdits v h e := (west a i).respects_pulled_relation readWest _ rfl v h e

theorem identityCylinder (a : PhasedLink closedStage) (h : i < j) :
    (readCylinder (a.identityRep h)).Id := by
  let g := forwardChart (a.identityRep h)
  have clear (z) : AgreesAt (a.identityRep h) (a.color i) (g.chart.f z) := by
    have hx := g.chart.gap z
    have narrow : closedStage.height (g.chart.f z) ∈ collarInterval :=
      ⟨(cutTime i).prop.1.trans hx.1, hx.2.trans (cutTime j).prop.2⟩
    exact ⟨narrow, a.id_frame h _ (closedStage.collar_target.ge narrow), rfl,
      fun b => (mem_bodies _).mp b |>.elim (fun _ ⟨i,_⟩ => by cases i)⟩
  exact ⟨⟨rfl, funext fun z => (g.boundary (clear z)).1⟩, funext fun z => (g.boundary (clear z)).2⟩

theorem agreesWest : readWest westVacuum = blankAt _ _ rfl := rfl

theorem agreesEast : readEast eastVacuum = blankAt _ _ rfl := rfl

end Excision.BoundaryComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.BoundaryComparison
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Manifold.Gluing Manifold.Cutting Skein
open Skein.SeparatingCut hiding Band
open Decomposition Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily

set_option maxRecDepth 8192
open Detection.Cutting Skein.RelativeFilling Skein.RelativeFilling.Presentation Skein.Retiming
variable {a b c : PhasedLink closedStage} {i j : Height}

def heightShift (i j : Height) := HeightCuts.heightTransition (cutTime i) (cutTime j)

lemma heightShift_sync (i j : Height) :
    heightShift i j =ᶠ[𝓝 0] (fun t => t + (i.val-j.val)/10) := by
  have ct : Tendsto (fun t : ℝ => i.val + 10*t) (𝓝 0) (𝓝 i.val) := by
    simpa using (show Continuous (fun t : ℝ => i.val + 10*t) by fun_prop).tendsto 0
  filter_upwards [ct.eventually (isOpen_Ioo.eventually_mem (cutTime i).prop)] with t ht
  have h := congrArg Subtype.val (HeightCuts.heightTransition_shift (cutTime i) (cutTime j) ⟨_, ht⟩)
  change heightShift i j ((i.val + 10*t - i.val)/10) = (i.val + 10*t - j.val)/10 at h
  rw [show (i.val + 10*t - i.val)/10 = t by ring] at h
  rw [h]; ring

lemma heightShift_zero (i j : Height) : heightShift i j 0 = (i.val-j.val)/10 :=
  (heightShift_sync i j).eq_of_nhds.trans (zero_add _)

lemma eventuallyEq_id (p : Manifold.Collars.SupportedReparametrization) {x}
    (hx : x ∉ Manifold.Gluing.Band) :
    p =ᶠ[𝓝 x] id := by
  obtain ⟨s, c, h⟩ := p.support
  exact ((c.image continuous_subtype_val).isClosed.isOpen_compl.eventually_mem
    (show x ∉ _ by rintro ⟨y,_,rfl⟩; exact hx y.prop)).mono h

private def mirror (p : Manifold.Collars.IncreasingDiffeo) : Manifold.Collars.IncreasingDiffeo where
  fn x := -p (-x)
  smooth := (p.smooth.comp contDiff_id.neg).neg
  speed x := by
    change 0 < deriv (-(p.fn ∘ (-id))) x
    rw [((p.diff _).hasDerivAt.comp x (hasDerivAt_id x).neg).neg.deriv]
    simpa using p.speed (-x)
  onto y := ⟨-(p.symm (-y)), by simp [p.right]⟩

def collarShiftWest (h : i.val < j.val) : BoundaryComparison.CollarShift where
  toIncreasingDiffeo := mirror (heightShift i j).toIncreasingDiffeo
  pos := by
    change 0 < -heightShift i j (-0)
    rw [neg_zero, heightShift_zero]; linarith
  tail := by
    filter_upwards [(continuous_neg.tendsto 1).eventually
      (eventuallyEq_id (heightShift i j) (by simp [Manifold.Gluing.Band]))] with t ht
    exact (congrArg Neg.neg ht).trans (neg_neg _)

def collarShiftEast (h : i.val < j.val) : BoundaryComparison.CollarShift where
  toIncreasingDiffeo := (heightShift j i).toIncreasingDiffeo
  pos := (heightShift_zero j i).symm ▸ (by linarith)
  tail := eventuallyEq_id (heightShift j i) (by simp [Manifold.Gluing.Band])

lemma outside_boundaryCollar (M : Manifold.Collars.CollaredPiece 3) {x}
    (hx : x ∉ range M.body.innerCollar) :
    M.interiorInclusion x ∉ range M.body.collar.map := by
  rintro ⟨⟨y, t⟩, e⟩
  obtain ⟨_, _, k⟩ := M.interiorDepth_low (x := x)
      (by rw [Manifold.Collars.CollaredPiece.interiorDepth, ← e]; exact (M.depth_at y t).trans_lt t.prop.2)
  exact hx ⟨_, k⟩

lemma align_west (p : LowerCap a i) (q : Presentation.Cylinder a b i j) (p' : LowerCap b j) :
    Aligned (westernChart p) (westernChart p') (forwardChart q)
      (collarShiftWest (i := i) (j := j) q.rep.valid.lt) where
  collar_eq x t := by
    change (west a i).f _ = (west b j).f _
    rw [run_west, run_west]
    exact (HeightCuts.bicollar_compare (cutTime i) (cutTime j) x (Band.neg (toHalf t))).trans
      (congrArg (fun u => (chartAtHeight j).gluing.tube (x, u)) (Subtype.ext (neg_neg _).symm))
  off := fun _ hx =>
    HeightCuts.west_off (cutTime i) (cutTime j) _ (outside_boundaryCollar heightSplitting.westPiece.toCollaredPiece hx)
  sync := by
    have ct : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
    filter_upwards [ct.eventually (heightShift_sync i j)] with t ht
    change j.val - 10*(-heightShift i j (-t)) = i.val - 10*t
    rw [ht]; ring
  mono := .inr (show Antitone (fun t => j.val - 10*t) from fun _ _ h => by dsimp; linarith)
  span u := by
    change j.val - 10*(-heightShift i j (-0) * (1-u)) = i.val + u*(j.val-i.val)
    rw [neg_zero, heightShift_zero]; ring

lemma align_east (p : UpperCap b j) (q : Presentation.Cylinder a b i j) (p' : UpperCap a i) :
    Aligned (easternChart p) (easternChart p') (reversedChart q)
      (collarShiftEast (i := i) (j := j) q.rep.valid.lt) where
  collar_eq x t := by
    change (east b j).f _ = (east a i).f _
    rw [run_east, run_east]
    exact HeightCuts.bicollar_compare (cutTime j) (cutTime i) x (Band.pos (toHalf t))
  off := fun _ hx =>
    HeightCuts.east_off (cutTime j) (cutTime i) _ (outside_boundaryCollar heightSplitting.eastPiece.toCollaredPiece hx)
  sync := by
    filter_upwards [heightShift_sync j i] with t ht
    change i.val + 10*heightShift j i t = j.val + 10*t
    rw [ht]; ring
  mono := .inl (show Monotone (fun t => i.val + 10*t) from fun _ _ h => by dsimp; linarith)
  span u := by
    change i.val + 10*(heightShift j i 0 * (1-u)) = i.val + (1-u)*(j.val-i.val)
    rw [heightShift_zero]; ring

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
open Decomposition Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily

set_option maxRecDepth 8192
open Detection.Cutting Skein.RelativeFilling Skein.RelativeFilling.Presentation Skein.Retiming
variable {a b c : PhasedLink closedStage} {i j : Height}

lemma in_view (a : PhasedLink closedStage) (i : Height) : (a.face i).time ∈ collarInterval :=
  (cutTime i).prop

lemma compose_cylinder {k} (q : Presentation.Cylinder b c j k) (p : Presentation.Cylinder a b i j) :
    ∃ z, (readCylinder q).Stacks (readCylinder p) z ∧
      EvaluationMultiple PhasedFilm.toPhasedDiagram (readCylinder (q.glue p)) 1 z := by
  obtain ⟨z, join, m⟩ :=
    exists_stackedMovie boundaryChart_positive (in_view a i) (in_view b j) (in_view c k) q p
  refine ⟨z, join, fun v h => ?_⟩
  rw [one_smul]
  exact (h.isotopy z (readCylinder (q.glue p)) m).symm

lemma apply_west (q : Presentation.Cylinder a b i j) (p : LowerCap a i) :
    ∃ z, Applied (readCylinder q) (readWest p) z ∧
      EvaluationMultiple PhasedFilling.toPhasedDiagram (readWest (q.glue p)) 1 z :=
  apply_pieceEvaluation (align_west p q (q.glue p)) (extends_lower q p) (extends_upper q p)
    (.inl ⟨rfl, rfl⟩)

open MarkedCylinder (grading)
open OAI.CategoryTheory.BigradedDG (koszulSign)

lemma apply_east (p : UpperCap b j) (q : Presentation.Cylinder a b i j) :
    ∃ r : PhasedFilm closedStage.ballData (heightSplitting.reorient
        (boundaryIdentification.tangle b)) (heightSplitting.reorient
        (boundaryIdentification.tangle a)), ∃ z,
      (readCylinder q).MapsTo r (revTime heightSplitting.positiveBoundary) ∧
      r.eval = grading.deg q.rep ∧
      Applied r (readEast p) z ∧
      EvaluationMultiple PhasedFilling.toPhasedDiagram (readEast (p.glue q))
        (CategoryTheory.BigradedDG.koszulSign (grading.deg p.rep) (grading.deg q.rep)) z := by
  have order :
      SignedLabelOrder p q (p.glue q) (CategoryTheory.BigradedDG.koszulSign (grading.deg p.rep)
          (grading.deg q.rep)) :=
    .inr ⟨by rw [← degree_eq, ← degree_eq]; rfl, rfl⟩
  obtain ⟨z, h⟩ := apply_pieceEvaluation (align_east p q (p.glue q)) (extends_upper p q)
    (extends_lower p q) order
  exact ⟨(reversedChart q).cylinderMovie, z, (forwardChart q).reflect_by heightSplitting.opposite,
    (reversedChart q).degree.trans (degree_eq q), h⟩

def ordinaryComparison : MovieRealization heightSplitting where
  realizesDecorations := boundaryIdentification
  cylinder := readCylinder
  easternFilling := readEast
  westernFilling := readWest
  realizesCylinder := labelsCylinder
  realizesEast := labelsEast
  realizesWest := labelsWest
  id a _ _ h := identityCylinder a h
  comp := compose_cylinder
  west := apply_west
  east := apply_east
  westVacuum := agreesWest
  eastVacuum := agreesEast

end Excision.BoundaryComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Excision
open Skein.EnhancedSewing

abbrev boundaryLabels :
    Detection.TraceMovies Skein.Khovanov.SignedOperations.ballOperations
      (s := Decomposition.heightSplitting.positiveBoundary) emptyTangle :=
  BoundaryComparison.ordinaryComparison.traceMovies

end Excision

end

end OAI.Geometry.ExoticSphere
