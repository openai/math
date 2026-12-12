import OAI.Geometry.ExoticSphere.Charge.VacuumPlacements
import OAI.Geometry.ExoticSphere.PageResolution.SimpleLabels
import OAI.Geometry.ExoticSphere.Pages.CheckerboardSigns
import OAI.Geometry.ExoticSphere.SlabProduct
import OAI.Geometry.Manifold.PlanarMulticurve.EndParity

/-!
Resolving an innermost circle uses the embedded disk it bounds and preserves the surrounding
diagram.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PageResolution
open Set Function Filter _root_.Topology
open Skein.EnhancedSewing Pages.PlanarCurves Manifold.PlanarMulticurve Manifold.PlanarIsotopy
  Skein.FramedCurve
open Diagram Annulus.MixedDiagrams

variable {n : ℕ} {γ c : Set ℂ}

section
open Manifold.Gluing Skein.FramedFamily
open Metric

private lemma large_prism {K : Set Base} (h : IsCompact K) :
    ∃ k : Prism, K ×ˢ {(0 : ℝ)} ⊆ k.center := by
  obtain ⟨r, hr⟩ := h.isBounded.subset_ball 0
  let s := max r 1
  have p : 0 < s := lt_max_of_lt_right zero_lt_one
  let t : Interval := ⟨-s, s, neg_lt_self p⟩
  refine ⟨⟨t, t, t⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hz⟩
  cases (show y = 0 from hz)
  have u : ‖x‖ < s := lt_max_of_lt_left (mem_ball_zero_iff.mp (hr hx))
  rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at u
  exact ⟨⟨abs_lt.mp u.1, abs_lt.mp u.2⟩, neg_neg_of_pos p, p⟩

lemma xy_pos :
    Manifold.Orientation.PreservesOrientation planeOrientation
      Manifold.Orientation.complexOrientation Complex.equivRealProdCLM.symm := by
  have e := Manifold.Orientation.positive_complex
  rw [Manifold.Orientation.leftFirst, Manifold.Orientation.withSign, ite_eq_right (by decide)] at e
  exact e

lemma mark_peel (p : Multicurve n γ) (hc : SmoothJordanCurve c)
    (s : closedRegion c ⊆ puncturedPlane n) (d : Disjoint γ (closedRegion c))
    (q : Multicurve n (γ ∪ c)) :
    Ribbon.LocalPrism (slab n).inside.orientation (mark q) (mark p) := by
  obtain ⟨F, pos, inj, sub, fix⟩ := peel hc
    (((open_puncturedPlane n).sdiff p.compact.isClosed).mem_nhdsSet.mpr
      (fun _ h => ⟨s h, disjoint_right.mp d h⟩))
  let e := Complex.equivRealProdCLM
  let T := e '' c
  have com : IsCompact T := hc.compact.image e.continuous
  have con : IsConnected T := hc.connected.image _ e.continuous.continuousOn
  obtain ⟨k, hk⟩ := large_prism com
  let g : Base → ℂ := F ∘ e.symm
  have ok (x) : g x ∈ puncturedPlane n \ γ := sub (mem_range_self _)
  have posg :
      Manifold.Orientation.PreservesOrientation planeOrientation
        Manifold.Orientation.complexOrientation g :=
    xy_pos.comp pos
  have memg {x} (hx : x ∈ c) : g (e x) = x := by
    unfold g; rw [comp_apply, e.symm_apply_apply]
    exact subset_of_mem_nhdsSet fix (hc.subset_closedRegion hx)
  have jg : Injective g := inj.comp e.symm.injective
  have it (x) : g x ∈ γ ∪ c ↔ x ∈ T := by
    constructor
    · intro h
      have l := h.resolve_left (ok x).2
      exact ⟨_, l, jg (memg l)⟩
    rintro ⟨y, hy, rfl⟩; rw [memg hy]; exact Or.inr hy

  let f : Solid → PageCylinder n := (diagramChart n).f ∘ Prod.map g id
  have m (x : Solid) : Prod.map g id x ∈ region n := ⟨(ok x.1).1, trivial⟩
  have im (x) : f x ∈ (mark q).s ↔ x ∈ T ×ˢ {(0 : ℝ)} :=
    ((diagramChart n).mem (line_in q) (m x)).trans (and_congr (it x.1) .rfl)
  have le : (mark p).s ⊆ (mark q).s := by
    rintro _ ⟨x, h, rfl⟩; exact ⟨x, ⟨Or.inl h.1, h.2⟩, rfl⟩

  have pp :=
    posg.prod (Manifold.Orientation.PreservesOrientation.identity
        Manifold.Orientation.realOrientation)
  refine ⟨k, f, fun x _ => (pp.pointwise x).comp ((diagramChart n).positive _ (m x)),
    fun x _ y _ h => jg.prodMap injective_id ((diagramChart n).inj (m x) (m y) h),
    ?_, ⟨0, ?_⟩, Subset.antisymm ?_ ?_, ?_⟩
  · have eq : k.block ∩ (f ⁻¹' (mark q).s) = T ×ˢ {(0 : ℝ)} :=
      Set.ext fun x => ⟨fun h => (im x).mp h.2, fun h => ⟨k.sub (hk h), (im x).mpr h⟩⟩
    rw [eq]; exact con.prod isConnected_singleton
  · intro x _ h
    have a := (im x).mp h
    have b := ((diagramChart n).mem (line_in q) (m x)).mp h
    refine ⟨hk a, a.2, 1, zero_lt_one, ?_⟩
    unfold f; rw [mark, comp_apply, RegionEmbedding.link_v _ _ b, line_v q _ b, one_smul]
    erw [(LocalDiffeoAt.smoothAt ((diagramChart n).positive _ (m x)).regular).d_comp
        (LocalDiffeoAt.smoothAt (pp.regular _))]
    erw [ContinuousLinearMap.comp_apply]

    erw [show Diagram.vertical = ((0 : Base), (1 : ℝ)) from rfl,
      d_prod_apply (LocalDiffeoAt.smoothAt (posg.regular _)) smoothAt_id, map_zero, d_id]
    rfl
  · intro x h
    refine ⟨le h, ?_⟩
    rintro ⟨y, -, rfl⟩
    exact (ok y.1).2 (((diagramChart n).mem (line_in p) (m y)).mp h).1
  · rintro _ ⟨⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩, h⟩
    refine ⟨(x, z), ⟨hx.resolve_right ?_, hz⟩, rfl⟩
    intro kx
    refine h ⟨(e x, z), k.sub (hk ⟨mem_image_of_mem e kx, hz⟩), ?_⟩
    exact congrArg (diagramChart n).f (Prod.ext (memg kx) rfl)
  · intro x h
    exact (bar_v q 0 (le h)).trans (bar_v p 0 h).symm

end

lemma bubbles_thick {S : CategoryTheory.BigradedDG.Morita.BundledCategory} (d : S.IsComplete)
    {x y : S} {P}
    (b : CircleSplitting S x y) (t : S.Thick P y) : S.Thick P x := by
  obtain ⟨z, c, ⟨q⟩⟩ := b
  have e : S.GeneratedInDegrees (fun _ : Unit => y) (fun _ _ => True) x :=
    CategoryTheory.BigradedDG.Morita.BundledCategory.GeneratedInDegrees.biproduct d q (fun i => .cell () _ trivial _ (c i).some)
  exact (e.thick d.shift.some).bind (by rintro _ ⟨_, rfl⟩; exact t)

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  (F : Skein.TangleOperad.PerfectAction H R) (g : MixedEvaluation F.action)

lemma evaluateDiagram_peel (p : Multicurve n γ) (hc : SmoothJordanCurve c)
    (s : closedRegion c ⊆ puncturedPlane n) (d : Disjoint γ (closedRegion c))
      (q : Multicurve n (γ ∪ c))
    {x : pageCategory H R n} {k} :
    x ∈ evaluateDiagram F g n (line q) k ↔
    ∃ y ∈ evaluateDiagram F g n (line p) k, CircleSplitting (pageCategory H R n) x y := by
  rw [evaluateDiagram_eq F g (line_in q), evaluateDiagram_eq F g (line_in p)]
  exact g.removeCircle (mark_peel p hc s d q)

variable [BoundaryClassification] (h : F.action.ForgetFullyFaithful) (b : OneToThree n)
include h b

lemma pageSummands_thick (p : Multicurve n γ) {i : MulticurveLabel n}
    (e : label n γ = i.multiplicities) {k} {x : pageCategory H R n}
    (m : x ∈ evaluateDiagram F g n (line p) k) :
    (pageCategory H R n).Thick ({generator H R i} : Set (pageCategory H R n)) x := by
  let motive (γ) := ∀ (p : Multicurve n γ), label n γ = i.multiplicities →
    ∀ x ∈ evaluateDiagram F g n (line p) k,
      (pageCategory H R n).Thick ({generator H R i} : Set (pageCategory H R n)) x
  refine p.disk_induct (motive := motive) ?_ ?_ p e x m
  · intro η clean _ l x m
    obtain ⟨_, -, ⟨c⟩⟩ :=
      evaluation_evaluateDiagram_diff F g h (evaluation_generator F g b clean i l) m
    exact .shift c (.of rfl)
  intro η c p hc s d ih q l x m
  obtain ⟨y, u, bub⟩ := (evaluateDiagram_peel F g p hc s d q).mp m
  rw [p.label_union (multicurve_smoothJordanCurve hc (hc.subset_closedRegion.trans s))
      (d.mono_right hc.subset_closedRegion),
    disk_label hc s, add_zero] at l
  exact bubbles_thick (pageHull H R n).perfect bub (ih p l y u)

lemma evaluation_pageSummands (p : Multicurve n γ) {k} {x : pageCategory H R n}
    (m : x ∈ evaluateDiagram F g n (line p) k) :
    ∃ i : MulticurveLabel n, label n γ = i.multiplicities ∧
      (pageCategory H R n).Thick ({generator H R i} : Set (pageCategory H R n)) x ∧
      (EssentialMulticurve n γ → ∃ d : ℤ, k = 2*d ∧
        Nonempty ((pageCategory H R n).ShiftedIso (generator H R i) x (AnnularWords.writheShift d))) := by
  let i : MulticurveLabel n := ⟨_, p.compatibleClasses b, evaluation_admitsPhase F g p m⟩
  refine ⟨i, rfl, pageSummands_thick F g h b p rfl m, fun clean => ?_⟩
  obtain ⟨d, l, e⟩ :=
    evaluation_evaluateDiagram_diff F g h (evaluation_generator F g b clean i rfl) m
  exact ⟨d, l.symm.trans (zero_add _), e⟩

omit h b

private local instance : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
private local instance : SecondCountableTopology ComplexPlane.X :=
  inferInstanceAs (SecondCountableTopology ℂ)
private local instance : T2Space (ComplexPlane.prod Skein.FramedFamily.R).X :=
  inferInstanceAs (T2Space (ℂ × ℝ))
private local instance : T2Space (smoothSlab n).X := (slab n).inside.hausdorff

omit [BoundaryClassification] in
lemma gray_rules (n : ℕ) (u) (P : pageCategory H R n → Prop) :
    GenerationRules (slab n).inside.orientation u (fun a => ∀ x ∈ g.val (phasedPageColor n) 0 a,
        (pageCategory H R n).Thick P x) where
  motionIn f k x m := k x ((g.val_move _ _ f.isotopic) ▸ m)
  frame _ e k x m := by
    obtain ⟨y, t, _, ⟨c⟩⟩ := g.val_reframe e m
    exact .shift c.symm (k y t)
  cut t l r y m := by
    obtain ⟨x, z, v, w, tri⟩ := (g.val_cross _ _ t.cut).middle m
    exact .extension ((pageHull H R n).perfect.shift.some) tri (l x v) (r z w)

variable (gallery : DiagramInduction)

include gallery h b

/-- Every support value builds from page powers. -/
lemma value_thick (a : Ribbon (smoothSlab n)) :
    ∀ x ∈ g.val (phasedPageColor n) 0 a, (pageCategory H R n).Thick (range (generator H R)) x := by
  obtain ⟨a, m, rfl⟩ := (diagramChart n).pull (M := ComplexPlane.prod Skein.FramedFamily.R) region_open (show a.s ⊆ _ from by rw [diagramChart_area]; exact subset_univ _)
  refine gallery.project (A := ComplexPlane) ((diagramChart n).generationRules
      (gray_rules F g n _ _))
    (open_puncturedPlane n) isOpen_univ ordConnected_univ 0 trivial ?_ a m m
  intro γ p s _ x
  rintro ⟨k, t⟩
  have q : Multicurve n γ := ⟨p.curveSet, p.interiorPoint, s⟩
  have t' : x ∈ evaluateDiagram F g n (line q) k := by rw [evaluateDiagram_eq F g (line_in q)]; exact t
  obtain ⟨i, -, u, -⟩ := evaluation_pageSummands F g h b q t'
  exact u.bind (fun _ e => .of ⟨i, (show _ = generator H R i from e).symm⟩)

include F g
lemma generates :
    (pageCategory H R n).Generates (generator H R) := by
  let T := pageHull H R n
  refine (CategoryTheory.BigradedDG.Morita.BundledCategory.generates_iff_thick T.perfect _).mpr
    (fun x =>
    (T.generates.thick T.perfect x).bind ?_)
  rintro _ ⟨w, rfl⟩
  obtain ⟨a, f⟩ := g.draw _ (g.regular (Skein.PhasedTangle.decoratedTangle w) rfl)
  have k := g.val_actual (phasedPageColor n) (Skein.PhasedTangle.decoratedTangle w) rfl f
  rw [g.wt_nil _] at k
  exact value_thick F g h b gallery a _ k

lemma pageEvaluations (P : F.action.OperadLaws) (r : CylinderOps) : PageEvaluations F g n r where
  generates := generates F g h b gallery
  face i := MulticurveLabel.face_eq (i.genuine.essentialMulticurve b)
  evaluation_pageSummands p := evaluation_pageSummands F g h b p
  evaluation_generator := evaluation_generator F g b
  evaluation_stack := evaluation_stack F g P r b

end PageResolution

end

end OAI.Geometry.ExoticSphere

/-! ## Coloring pages by ribbon words -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace PageResolution
open Set Function Skein.EnhancedSewing Pages.PlanarCurves Manifold.PlanarMulticurve
  Annulus.BandDuality AnnularWords
open Annulus.MixedDiagrams

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {b : CylinderOps} {F : Skein.TangleOperad.PerfectAction H R}
variable {n : ℕ} {I : Type}

section
open Manifold.Gluing

def mirrorSteps (m : ℕ) (j : Fin m) : Band :=
  ⟨(j.val : ℝ) / (m+1), (neg_neg_of_pos zero_lt_one).trans_le (by positivity),
    (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_of_lt j.isLt)⟩

lemma steps_mono (m) : StrictMono (mirrorSteps m) :=
  fun _ _ h => (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < m+1)).mpr
    (Nat.cast_lt.mpr h)

def ruled (C : DisjointAnnuli n I) (a : MulticurveLabel n) : Heights C a.multiplicities :=
  ⟨fun _ => mirrorSteps _, fun _ => steps_mono _⟩

end

variable [Finite I] [BoundaryClassification]
variable (C : DisjointAnnuli n I) (a : MulticurveLabel n) (D : Heights C a.multiplicities)

lemma turned_positiveVertical (brief : OneToThree n) (s : Spans C a.multiplicities)
    (x : I → PhasedTangle (annulusBoundary .bare))
    (tx : ∀ i, RotatedCircles (strip C a i).toSigns (D.height i) (x i).tangle.w) :
    EssentialMulticurve n D.draw ∧ label n D.draw = a.multiplicities ∧
      ∃ y : PhasedTangle (phasedPage n), PositiveVertical n D.draw y.tangle.w ∧
        y.forget = (harness C).wire x := by
  have clean : EssentialMulticurve n D.draw := C.essentialMulticurve D.finite
  have l := (C.label_union D.finite).trans (D.batch_eq s)
  change label n D.draw = a.multiplicities at l
  obtain ⟨p, tp⟩ :=
    D.rotatedCircles_signedFunction (BoundaryClassification.parityFormula brief) s
      a.vanishes_at_punctures clean.toMulticurve
  have q := (nonnegative_iff clean.toMulticurve p).mpr (l.symm ▸ a.vanishes_at_punctures)
  refine ⟨clean, l, p.wire q, pattern_positiveVertical p.toDefiningFunction,
      Charge.PhasedTangles.placedFamily.eq (harness C).apart
    ⟨fun i => (tp i).unique (tx i), fun i => ((x i).compatiblePhase.bare_eq_one rfl).symm, fun z hz => ⟨?_, rfl⟩⟩⟩
  by_contra h
  obtain ⟨i, hi⟩ := mem_iUnion.mp (D.range_cover p h)
  exact hz i hi

/-- Shared supplies for page geometry. -/
structure DiagramData (F : Skein.TangleOperad.PerfectAction H R) where
  operations : F.action.OperadLaws
  forgetFullyFaithful : F.action.ForgetFullyFaithful
  bareEvaluation : MixedEvaluation F.action
  diagramInduction : Diagram.DiagramInduction
  rowInvariance : RowInvariance F

namespace DiagramData

variable (p : DiagramData F)
include p

omit [BoundaryClassification] in
lemma ff (n : ℕ) : (forgetPhase F n).underlying.FullyFaithful :=
  pageCategory_ff F p.forgetFullyFaithful n

lemma pageEvaluations (brief : OneToThree n) (b : CylinderOps) :
    PageEvaluations F p.bareEvaluation n b :=
  PageResolution.pageEvaluations F p.bareEvaluation p.forgetFullyFaithful brief p.diagramInduction
    p.operations b

lemma generator (brief : OneToThree n) :
    (pageCategory H R n).Generates (PageResolution.generator H R) :=
  generates F p.bareEvaluation p.forgetFullyFaithful brief p.diagramInduction

lemma turned (brief : OneToThree n) (s : Spans C a.multiplicities)
    (x : I → PhasedTangle (annulusBoundary .bare))
    (tx : ∀ i, RotatedCircles (strip C a i).toSigns (D.height i) (x i).tangle.w) :
    (unphasedPageCategory H R n).Isomorphic ((forgetPhase F n).obj (PageResolution.generator H R a))
      ((harness C).on F.action .bare (fun i => F.action.objectOfBasedTangle (x i))) := by
  obtain ⟨clean, l, y, t, eq⟩ := turned_positiveVertical C a D brief s x tx
  refine ((t.isomorphic F p.bareEvaluation p.forgetFullyFaithful brief clean a l).symm.map
      (forgetPhase F n)).trans
    ((p.operations.erase_actual (phasedPageColor n) (Skein.PhasedTangle.decoratedTangle y)).trans ?_)
  change (unphasedPageCategory H R n).Isomorphic (F.action.objectOfBasedTangle y.forget) _
  rw [eq]
  exact ((harness C).actual p.operations x).symm

lemma realizedByAnnuli (brief : OneToThree n) (s : Spans C a.multiplicities)
    (x : I → PhasedTangle (annulusBoundary .bare))
    (tx : ∀ i, RealizesRow (strip C a i).toSigns (x i).tangle.w) :
    (unphasedPageCategory H R n).Isomorphic ((forgetPhase F n).obj (PageResolution.generator H R a))
      ((harness C).on F.action .bare (fun i => F.action.objectOfBasedTangle (x i))) := by
  let D := ruled C a
  choose y ty using fun i => p.rowInvariance.turned (strip C a i).toSigns (D.mono i)
  exact (p.turned C a D brief s y ty).trans
    ((harness C).preserves_equivalence (h := .bare) p.operations (fun i => p.rowInvariance.bare _ ⟨_, .inr (.inr (ty i))⟩ (tx i)))

lemma lit (brief : OneToThree n) (s : Spans C a.multiplicities)
    (x : I → PhasedTangle (annulusBoundary .lifted))
    (tx : ∀ i, RealizesRow (strip C a i).toSigns (x i).tangle.w) :
    (pageCategory H R n).Isomorphic (PageResolution.generator H R a)
      ((harness C).on F.action .lifted (fun i => F.action.objectOfBasedTangle (x i))) :=
  CategoryTheory.BigradedDG.Morita.BundledCategory.Isomorphic.lift (p.ff n)
    ((p.realizedByAnnuli C a brief s (fun i => (x i).forget) tx).trans
      (((harness C).erase p.operations _).trans
        ((harness C).preserves_equivalence (h := .bare) p.operations (fun i => p.rowInvariance.lit (x i)))).symm)

lemma pageGenerators (brief : OneToThree n) (k : AnnularModelAt R b models .bare) :
    PageGenerators F k n where
  brief := brief
  generator := p.generator brief
  ff := p.ff _
  realizedByAnnuli C a s := p.realizedByAnnuli C a brief s _ (fun _ => .straight k.straight _)

theorem pageFamily (k : AnnularModelAt R b models .bare) :
    ∃ T : PageFamily H R, CompatiblePages F k T :=
  PageResolution.pageFamily p.operations (fun s => p.pageGenerators s.oneToThree k)

end DiagramData

end PageResolution

end

end OAI.Geometry.ExoticSphere
