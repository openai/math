import OAI.Geometry.ExoticSphere.Annulus.MixedEvaluation
import OAI.Geometry.ExoticSphere.Western.FramedPageLinks
import OAI.Geometry.ExoticSphere.Western.PageBounds
import OAI.Geometry.Manifold.PlanarMulticurve.CheckerboardColoring

/-!
Placement of a framed link preserves its writhe. The standard page loops have zero writhe and
compute the evaluations of their isotopy classes.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.PageCharts
open PageFibration
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Decomposition Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Manifold.PlanarIsotopy Skein.FramedCurve

open PageResolution Skein.EnhancedSewing AnnularWords _root_.OAI.Geometry.ExoticSphere.Western.Cap Annulus.MixedDiagrams
open Skein.PhasedTangle hiding Fiber LocalPhases

variable {M N : Manifold.Collars.CollaredPiece 2}

lemma placed_frame {h : PhaseMode} (p : EmptyBoundaryOps)
    (f : Manifold.Collars.OrientedEmbedding M.inside N.inside)
    (x : PhasedTangle (nil h M)) :
    ((p.one h M N f).obj x).tangle.w = pushFrame f x.tangle.w := by
  obtain ⟨e, b, -⟩ := p.unary_supported h M N f
  refine PushesFrame.eq ?_
  nth_rw 1 [← e]
  constructor
  · exact (p.one h M N f).underlying.inner x.tangle
  · intro y hy
    by_contra k
    exact hy (b x.tangle k)

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
variable (F : Skein.TangleOperad.PerfectAction H R) (g : MixedEvaluation F.action)
  (shows : ExchangeRealizable)

lemma placed_writhe (x : PhasedTangle (nil .lifted M))
    (f : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    diagramWrithe F g ((R.emptyBoundaryOps.one .lifted M N f).obj x).tangle =
      diagramWrithe F g x.tangle := by
  unfold diagramWrithe
  refine Eq.trans ?_ (g.writhe_place f ?_)
  · refine congrArg _ (ColoredLink.ext (placed_frame R.emptyBoundaryOps f x)
        (pushesFrame_zero f).symm)
  · rw [ColoredLink.charge_blueLink]
    exact g.wt_nil (decoratedTangle x)

variable {n : ℕ}

open scoped Real

private lemma standardLoop_first (i : MulticurveLabel n) {x : (page n).X}
    (m : x.val ∈ i.supportCurves)
    (t : ℝ) : (generatorWire i).tangle.w (x, 0) (0, t) 0 = t * (π/2) := by
  erw [(signedFunctionOfCurve i.face_clean.toMulticurve).toDefiningFunction.frame_apply x m 0 t]
  rfl

private lemma standardLoop_match (i : MulticurveLabel n) :
    (PageResolution.mark i.face_clean.toMulticurve).CompatibleFrame (generatorWire i).tangle.w := by
  constructor
  · exact Set.ext (fun _ => (generatorWire_mem ..).trans (mark_mem ..).symm)
  rintro ⟨x, t⟩ h
  obtain ⟨m, e : t = 0⟩ := (mark_mem ..).mp h
  subst t
  obtain ⟨r, hr, u⟩ := mark_v _ h
  rw [u, standardLoop_first i m]; positivity

private lemma standardLoop_writhe_zero (i : MulticurveLabel n) :
    diagramWrithe F g (generatorWire i).tangle = 0 := by
  apply g.writhe_graph (page n)
  · rw [ColoredLink.charge_blueLink]
    exact g.wt_nil (decoratedTangle (generatorWire i))
  · rw [ColoredLink.blueLink_s]
    intro x hx y hy e
    exact Prod.ext e (((generatorWire_mem ..).mp hx).2.trans ((generatorWire_mem ..).mp hy).2.symm)
  · rw [ColoredLink.blueLink_s]
    rintro ⟨x, t⟩ m
    obtain ⟨h, e : t = 0⟩ := (generatorWire_mem ..).mp m
    subst t
    change (((generatorWire i).tangle.w + 0) _ _ _) ≠ 0
    rw [add_zero, standardLoop_first i h]
    positivity

private local instance : T2Space (ComplexPlane.prod Skein.FramedFamily.R).X := inferInstanceAs (T2Space (ℂ × ℝ))

private lemma isotopic_of_planarIsotopy {γ η} (p : Multicurve n γ) (q : Multicurve n η)
    (dr : IsotopicWithin ComplexPlane (Pages.PlanarCurves.puncturedPlane n) γ η) :
    Ribbon.Isotopic (PageResolution.mark p) (PageResolution.mark q) := by
  suffices h :
      Diagram.MotionIn (region n) (PageResolution.line p)
        (PageResolution.line q) from ((diagramChart n).move h).isotopic
  obtain ⟨r, w, last⟩ := dr
  let G (z : ℝ × ℂ × ℝ) := ((r.f z.1) z.2.1, z.2.2)
  obtain ⟨b, run, e⟩ := (Ribbon.smoothFamily_const (P := R) compact_seg (PageResolution.line p)).map
    (N := ComplexPlane.prod R) (f := G)
    (fun _ _ _ _ => ((smoothAt_fst.pair smoothAt_snd.fst).postSmoothAt (r.smoothAt _)).pair smoothAt_snd.snd)
    (fun _ _ _ _ => ((r.localDiffeoAt ..).prod localDiffeoAt_id).immersionAt)
    (fun t _ => ((r.f t).injective.prodMap injective_id).injOn)
  have set_eq t (ht : t ∈ seg) :
      (b t).s = (r.f t '' γ) ×ˢ {(0 : ℝ)} := by
    rw [e t ht, Ribbon.map_s, line_s]
    apply Subset.antisymm
    · rintro _ ⟨x, ⟨hx, tx⟩, rfl⟩
      exact ⟨⟨_, hx, rfl⟩, tx⟩
    rintro ⟨x, t⟩ ⟨⟨y, hy, e⟩, z⟩
    exact ⟨(y, t), ⟨hy, z⟩, Prod.ext e rfl⟩

  have end_eq t (ht : t ∈ seg) {ζ} (h : Multicurve n ζ) (l : r.f t '' γ = ζ) :
      b t = PageResolution.line h := by
    have he : (b t).s = (PageResolution.line h).s := by rw [set_eq t ht,l,line_s]
    refine Ribbon.ext he ?_
    intro x hx
    rw [line_v h x (he.subset hx)]
    rw [e t ht] at hx ⊢
    obtain ⟨y, m, rfl⟩ := hx
    rw [Ribbon.map_v m, line_v p _ m]
    change derivAt (ComplexPlane.prod R) (ComplexPlane.prod R) (Prod.map (r.f t) id) y
      (0, (1 : ℝ)) = _
    erw [d_prod_apply (B := R) (p := y) (r.localDiffeoAt t y.1).smoothAt smoothAt_id, map_zero,
        d_id]
    rfl
  refine ⟨b, end_eq 0 seg_zero p (by rw [r.start, image_id]), end_eq 1 seg_one q last,
    run, fun t ht => ?_⟩
  beta_reduce
  rw [set_eq t ht]
  rintro x ⟨⟨y, hy, e⟩, _⟩
  exact ⟨e ▸ w.maps _ (p.sub hy), trivial⟩

lemma isotopic_of_sameLabel [BoundaryClassification] (hn : OneToThree n) {γ η}
    (p : EssentialMulticurve n γ) (q : EssentialMulticurve n η) (e : label n γ = label n η) :
    Ribbon.Isotopic (PageResolution.mark p.toMulticurve) (PageResolution.mark q.toMulticurve) :=
  isotopic_of_planarIsotopy _ _ ((p.equiv hn q).mp e)

lemma pageLink_isotopic [BoundaryClassification] {k : Bool}
    {W : Manifold.Collars.OrientedManifold 3} {Z : SeamCoordinates W} (S : SectionCharts Z k)
    {γ η} (p : EssentialMulticurve 3 γ) (q : EssentialMulticurve 3 η) (e : label 3 γ = label 3 η)
    (a b : Cutoff) :
    Ribbon.Isotopic (pageLink S a p.toMulticurve) (pageLink S b q.toMulticurve) :=
  ((pageLink_isotopic_to_push S a _).trans ((isotopic_of_sameLabel oneToThree_three p q e).place
        _)).trans
    (pageLink_isotopic_to_push S b _).symm

variable {top : MulticurveLabel n → pageCategory H R n} (C : PageBounds M (sheet top))

lemma loop_writhe (i : MulticurveLabel n) :
    (bareTheory F g shows M).writhe (C.loop i).tangle = 0 :=
  (placed_writhe F g (generatorWire i) C.emb).trans (standardLoop_writhe_zero ..)

lemma loop_evaluation [BoundaryClassification] (hn : OneToThree n) {γ} (p : EssentialMulticurve n γ)
    (i : MulticurveLabel n) (e : label n γ = i.multiplicities) :
    g.normalizedValues (Skein.TangleOperad.Color.empty .lifted M) 0
      ((PageResolution.mark p.toMulticurve).place C.emb) =
      Skein.ResolutionCube.WritheClosure ((bareTheory F g shows M).realizations
          (C.loop i).tangle) := by
  rw [g.move _ _ ((isotopic_of_sameLabel hn p i.face_clean
    (e.trans (MulticurveLabel.face_eq ⟨γ, p, e⟩).symm)).place C.emb)]
  refine (bareTheory_normalizedValues _ _ _ _ _ ?_).symm
  exact (placed_frame _ _ _).symm ▸ (standardLoop_match i).place C.emb

lemma pageLink_evaluation [BoundaryClassification] {top : MulticurveLabel 3 → pageCategory H R 3}
    (C : PageBounds M (sheet top))
    {k : Bool} {Z : SeamCoordinates M.inside} (S : SectionCharts Z k) (same : C.emb =
        S.pageSuspension.emb)
    {γ} (p : EssentialMulticurve 3 γ) (i : MulticurveLabel 3) (e : label 3 γ = i.multiplicities)
      (a : Cutoff) :
    g.normalizedValues (Skein.TangleOperad.Color.empty .lifted M) 0 (pageLink S a p.toMulticurve) =
      Skein.ResolutionCube.WritheClosure ((bareTheory F g shows M).realizations
          (C.loop i).tangle) := by
  rw [g.move _ _ (pageLink_isotopic_to_push S a _), ← same]
  exact loop_evaluation F g shows C oneToThree_three p i e

end Western.PageCharts

end

end OAI.Geometry.ExoticSphere
