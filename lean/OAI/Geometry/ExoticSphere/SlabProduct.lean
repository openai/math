import OAI.Geometry.ExoticSphere.Annulus.BandComposition
import OAI.Geometry.ExoticSphere.PageResolution.CheckerboardDiagrams

/-!
Stacking two diagrams agrees with placing their framed lifts in separate slabs.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Set Function Skein.EnhancedSewing Annulus.BandDuality Skein.FramedCurve

lemma Annulus.BandDuality.DisjointPlacements.blank {I : Type} [Finite I]
    {M : I → Manifold.Collars.CollaredPiece 2} {N}
    (v : DisjointPlacements M N) (h : PhaseMode) :
    (v.op h).SupportedOnImages := by
  let a := fun i => Skein.PhasedTangle.decoratedTangle (emptyTangle (M := M i) (h := h))
  have e := congrArg (fun z => z.tangle.w) (v.action_vacuum (h := h))
  refine (v.op h).supportedOnImages_at (fun i => (a i).tangle) (fun x _ => ?_)
  rw [← (v.op h).underlying_insert a]
  exact congrFun e x

namespace PageResolution
open Pages.PlanarCurves Manifold.PlanarMulticurve Diagram Manifold.PlanarIsotopy
  Skein.CylinderReparam

variable {n : ℕ} {γ η : Set ℂ}

private local instance : T2Space (smoothSlab n).X := (slab n).inside.hausdorff

section
open Manifold.Gluing Manifold.Cutting Skein.FramedFamily Manifold.Gluing.Rounding
open scoped Real

private local instance : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
private local instance : T2Space (ComplexPlane.prod R).X :=
  inferInstanceAs (T2Space (ℂ × ℝ))

def bar (p : Multicurve n γ) (z : ℝ) : Ribbon (smoothSlab n) :=
  (diagramChart n).link ((contours p).layer z) (fun _ h => ⟨p.sub h.1, trivial⟩)

lemma bar_mem (p : Multicurve n γ) (z : ℝ) (x : PageCylinder n) :
    x ∈ (bar p z).s ↔ x.1.val ∈ γ ∧ x.2 = bandEquiv.symm z := by
  constructor
  · rintro ⟨⟨x, r⟩, ⟨hx, hz⟩, rfl⟩
    cases (show r = z from hz)
    rw [diagramChart_apply (p.sub hx)]
    exact ⟨hx, rfl⟩
  rintro ⟨hx, hz⟩
  exact ⟨(x.1.val, z), ⟨hx, rfl⟩, (diagramChart_apply x.1.prop z).trans (Prod.ext rfl hz.symm)⟩

def speed (z : ℝ) : ℝ := 1 / (1 + z^2) / (π/2)

lemma d_compress (z : ℝ) :
    (derivAt R openBand bandEquiv.symm z (1 : ℝ) : ℝ) = PageResolution.speed z := by
  have g : SmoothAt openBand R Subtype.val (bandEquiv.symm z) :=
    LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular _)
  have d := g.d_comp (LocalDiffeoAt.smoothAt (positive_WIDE_symm.regular z))
  rw [d_band_val] at d

  have e : fderiv ℝ compress z 1 = derivAt R openBand bandEquiv.symm z (1 : ℝ) :=
    DFunLike.congr_fun ((d_self ..).symm.trans d) _
  rw [← e, fderiv_eq_smul_deriv, (show deriv compress z = _ from
    ((Real.hasDerivAt_arctan z).div_const (π/2)).deriv), one_smul]
  rfl

lemma bar_v (p : Multicurve n γ) (z : ℝ) {x} (m : x ∈ (bar p z).s) :
    (bar p z).v x = (0, PageResolution.speed z) := by
  obtain ⟨⟨x, r⟩, h, rfl⟩ := m
  cases (show r = z from h.2)
  have e := d_prod_apply (p := (x, z))
    (LocalDiffeoAt.smoothAt (tuck_positive (p.sub h.1)).regular)
    (LocalDiffeoAt.smoothAt (positive_WIDE_symm.regular _)) 0 (1 : ℝ)
  erw [map_zero, d_compress z] at e
  rw [bar, RegionEmbedding.link_v _ _ h, ClosedCurve.layer_v _ _ h]
  exact e

open scoped ContDiff

lemma derivAt_bandMap (g : Skein.CylinderReparam.Interval) (z : Manifold.Gluing.Band) (v : ℝ) :
    (derivAt openBand openBand g.bandMap z v : ℝ) = v * g.r := by
  have k := (LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular _)).d_comp
    (LocalDiffeoAt.smoothAt ((Skein.Cylinder.Rect.positive_endpoint g).regular z))
  have s : SmoothAt R R g.f z.val :=
    smoothAt_of_global (show ContDiff ℝ ∞ g.f from contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff _
  have q := s.d_comp (LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular z))
  erw [d_band_val] at k q
  have e := DFunLike.congr_fun (k.symm.trans q) v

  refine e.trans ?_
  change derivAt R R g.f z.val v = _
  have w : derivAt R R g.f z.val = fderiv ℝ g.f z.val := d_self ..
  rw [w]
  change fderiv ℝ g.f z.val v = _
  have a : HasDerivAt g.f (g.r*1) z.val :=
    ((hasDerivAt_id' z.val).const_mul g.r).const_add g.c
  rw [fderiv_eq_smul_deriv, a.deriv, mul_one, smul_eq_mul]

lemma fence_bar (p : Multicurve n γ) (g : Skein.CylinderReparam.Interval) (z : ℝ)
    (ht : g.bandMap 0 = bandEquiv.symm z)
    (v : PageResolution.speed 0 * g.r = PageResolution.speed z) :
    (mark p).place (stripEmbedding (page n) g) = bar p z := by
  have eq {x} (m : x ∈ (mark p).s) :
      (stripEmbedding (page n) g).f x ∈ (bar p z).s := by
    obtain ⟨a, b⟩ := (mark_mem p x).mp m
    exact (bar_mem p z _).mpr ⟨a, (congrArg g.bandMap b).trans ht⟩
  refine Ribbon.ext (Subset.antisymm ?_ ?_) ?_
  · rintro _ ⟨x, m, rfl⟩; exact eq m
  · intro x m
    obtain ⟨a, b⟩ := (bar_mem p z _).mp m
    exact ⟨(x.1, 0), (mark_mem p _).mpr ⟨a, rfl⟩, Prod.ext rfl (ht.trans b.symm)⟩
  rintro _ ⟨x, m, rfl⟩
  have w : (mark p).v x = (0, PageResolution.speed 0) := bar_v p 0 m
  rw [Ribbon.place_v _ m, w, bar_v _ _ (eq m)]
  have e := d_prod_apply (p := x) (A := smoothPage n) smoothAt_id
    (LocalDiffeoAt.smoothAt ((Skein.Cylinder.Rect.positive_endpoint g).regular _)) 0 (PageResolution.speed 0)
  erw [map_zero, derivAt_bandMap, v] at e
  exact e

lemma join_first (p : Multicurve n γ) :
    (mark p).place ((join (page n) .half).e false) = bar p (-1) := by
  apply fence_bar p OrderedPair.half.l
  · apply Subtype.ext
    change OrderedPair.half.l.f 0 = Real.arctan (-1) / (π/2)
    rw [OrderedPair.half_l, Real.arctan_neg, Real.arctan_one]
    field_simp; ring
  · change PageResolution.speed 0 * (1/2) = _
    simp only [PageResolution.speed]
    field_simp; ring

lemma join_second (p : Multicurve n γ) :
    (mark p).place ((join (page n) .half).e true) = bar p 1 := by
  apply fence_bar p OrderedPair.half.r
  · apply Subtype.ext
    change OrderedPair.half.r.f 0 = Real.arctan 1 / (π/2)
    rw [OrderedPair.half_r, Real.arctan_one]
    field_simp; ring
  · change PageResolution.speed 0 * (1/2) = _
    simp only [PageResolution.speed]
    field_simp; ring

private lemma across (x : Bool → SlabDiagram) (h : ∀ i, (x i).s ⊆ region n)
    (d : Disjoint (x false).s (x true).s)
    (sep : Ribbon.PairwiseDisjoint (fun i => (diagramChart n).link (x i) (h i))) :
    Ribbon.many _ sep = (diagramChart n).link ((x false).union (x true) d)
      (union_subset (h false) (h true)) := by
  let t := (x false).union (x true) d
  have u (i) : (x i).s ⊆ t.s := by
    cases i; exact subset_union_left; exact subset_union_right
  refine Ribbon.ext (Subset.antisymm ?_ ?_) ?_
  · intro z hz
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hz
    exact ⟨y, u i hy, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    cases hy with
    | inl l => exact mem_iUnion.mpr ⟨false,y,l,rfl⟩
    | inr r => exact mem_iUnion.mpr ⟨true,y,r,rfl⟩
  intro z hz
  obtain ⟨i, m⟩ := mem_iUnion.mp hz
  rw [Ribbon.many_v _ m]
  obtain ⟨y, hy, rfl⟩ := m
  have e : t.v y = (x i).v y := by
    cases i
    · exact Ribbon.union_left d hy
    · exact Ribbon.union_right d hy
  rw [RegionEmbedding.link_v _ _ hy, RegionEmbedding.link_v _ _ (u i hy)]
  exact congrArg _ e.symm

private lemma many_congr {a b : Bool → Ribbon (smoothSlab n)} (e : a = b) (d) :
    Ribbon.many a d = Ribbon.many b (e ▸ d) := by cases e; rfl

open Skein.PhasedTangle hiding Fiber

lemma framing_stacked_pair (p : Multicurve n γ) (q : Multicurve n η) :
    ((join (page n) .half).op .lifted).fiber (both (mark p) (mark q)) =
      (diagramChart n).link (stackedLayers p q) (stackedLayers_in p q) := by
  let x : Bool → SlabDiagram := both ((contours p).layer (-1)) ((contours q).layer 1)
  have h (i) : (x i).s ⊆ region n := by
    cases i
    · exact fun _ m => ⟨p.sub m.1, trivial⟩
    exact fun _ m => ⟨q.sub m.1, trivial⟩
  have d : Disjoint (x false).s (x true).s :=
    disjoint_left.mpr fun _ a b => (by norm_num : (-1 : ℝ) ≠ 1)
      (Eq.trans (Eq.symm a.2) b.2)
  refine (many_congr (b := fun i => (diagramChart n).link (x i) (h i))
    (by funext i; cases i; exact join_first p; exact join_second q) _).trans ?_
  exact across x h d _

end

open Skein.PhasedTangle hiding Fiber
open Annulus.MixedDiagrams

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  (F : Skein.TangleOperad.PerfectAction H R) (g : MixedEvaluation F.action)

abbrev product (n : ℕ) (x y : pageCategory H R n) : pageCategory H R n :=
  Annulus.BandDuality.stack F.action (h := .lifted) (page n) x y

lemma evaluation_product (p : Multicurve n γ) (q : Multicurve n η) {k l} {x y : pageCategory H R n}
    (a : x ∈ evaluateDiagram F g n (PageResolution.line p) k) (b : y ∈ evaluateDiagram F g n
        (PageResolution.line q) l) :
    product F n x y ∈ evaluateDiagram F g n (stackedLayers p q) (k+l) := by
  rw [evaluateDiagram_eq F g (line_in p)] at a
  rw [evaluateDiagram_eq F g (line_in q)] at b
  rw [evaluateDiagram_eq F g (stackedLayers_in p q), ← framing_stacked_pair p q]
  let t : Bool → ℤ := both k l
  have e : k+l = ∑ i, t i := by
    rw [Fintype.sum_bool]; exact add_comm k l
  rw [e]
  exact g.place (fun _ => phasedPageColor n) (phasedPageColor n) ((join (page n) .half).op .lifted)
    (DisjointPlacements.blank _ _) rfl (x := both x y) (by rintro (_|_); exact a; exact b)

lemma evaluation_stack [BoundaryClassification] (P : F.action.OperadLaws) (b : CylinderOps)
    (s : OneToThree n)
    (p : EssentialMulticurve n γ) (q : EssentialMulticurve n η) (i j : MulticurveLabel n)
    (hi : label n γ = i.multiplicities) (hj : label n η = j.multiplicities) :
    PageResolution.stack H R b i j ∈ evaluateDiagram F g n
      (stackedLayers p.toMulticurve q.toMulticurve) 0 := by
  have u :=
    evaluation_product F g _ _ (evaluation_generator F g s p i hi)
      (evaluation_generator F g s q j hj)
  rw [evaluateDiagram_eq F g (stackedLayers_in _ _)] at u ⊢
  exact g.normalizedValues_like u (stack_composeLabels P b (generatorWire i) (generatorWire j))

end PageResolution

end

end OAI.Geometry.ExoticSphere
