import OAI.CategoryTheory.BigradedDG.Morita.AdditiveActions
import OAI.Geometry.ExoticSphere.AnnularWords.PerfectHull
import OAI.Geometry.ExoticSphere.Annulus.DisjointPlacements
import OAI.Geometry.ExoticSphere.PageResolution.AnnularGenerators
import OAI.Geometry.ExoticSphere.PageResolution.MulticurveLabels
import OAI.Geometry.Manifold.PlanarMulticurve.CheckerboardColoring

/-!
Simple annular objects label the ribbons of a page diagram compatibly with the endpoint rows.
-/

/-! ## Tops by annular simples -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PageResolution

open Skein.EnhancedSewing Pages.PlanarCurves Manifold.PlanarMulticurve AnnularWords
open Annulus.BandDuality

variable {n : ℕ} {I : Type}

def harness (C : DisjointAnnuli n I) : DisjointPlacements (fun _ : I => annulusSlab) (slab n) :=
  ⟨fun i => ribbon (C i), ribbon_apart C⟩

abbrev strip (C : DisjointAnnuli n I) (a : MulticurveLabel n) (i : I) :=
  alternatingWord n a.multiplicities (C i).curveClass

abbrev unphasedPageHull (H : CategoryTheory.BigradedDG.Morita.PerfectHulls) (R : PhasedCategories)
    (n : ℕ) :=
  H.hull (R.emptyBoundaryCategory .bare (slab n))

abbrev unphasedPageCategory (H : CategoryTheory.BigradedDG.Morita.PerfectHulls)
    (R : PhasedCategories) (n : ℕ) :=
  (unphasedPageHull H R n).category

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {b : CylinderOps}

abbrev forgetPhase (F : Skein.TangleOperad.PerfectAction H R) (n : ℕ) :
    pageCategory H R n ⥤ₕ unphasedPageCategory H R n :=
  F.action.forgetPhase (.empty .lifted (slab n))

structure CompatibleAnnuli (F : Skein.TangleOperad.PerfectAction H R)
    (k : AnnularModelAt R b models .bare)
    (L : PageSummands H R n) : Prop where
  ff : (forgetPhase F n).underlying.FullyFaithful
  generator {I : Type} [Finite I] (C : DisjointAnnuli n I) (a : MulticurveLabel n) :
    Spans C a.multiplicities →
    (unphasedPageCategory H R n).Isomorphic ((forgetPhase F n).obj (generator H R a))
      ((harness C).on F.action .bare (fun i => k.wordInHull H (strip C a i)))

  top {I : Type} [Finite I] (C : DisjointAnnuli n I) (a : MulticurveLabel n) :
    Spans C a.multiplicities →
    (unphasedPageCategory H R n).Isomorphic ((forgetPhase F n).obj (L.top a))
      ((harness C).on F.action .bare (fun i => (k.simpleSystem H).simple (strip C a i).weightLabel))

abbrev CompatiblePages (F : Skein.TangleOperad.PerfectAction H R)
    (k : AnnularModelAt R b models .bare)
    (T : PageFamily H R) : Prop :=
  ∀ {n : ℕ} (u : TwoOrThree n), CompatibleAnnuli F k (T u)

end PageResolution

end

end OAI.Geometry.ExoticSphere

/-! Any straight or turned realization of an annular word has the same value. Bare realizations
suffice together with erasure `FullyFaithful`. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PageResolution

open Skein.EnhancedSewing Pages.PlanarCurves AnnularWords

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {b : CylinderOps} {h : PhaseMode}

def RealizesRow (x : Signs) (f : Skein.TangleCategory.Frame smoothAnnulus) : Prop :=
  ∃ s, ParallelCircles x s f ∨ ParallelCircles x s (-f) ∨ RotatedCircles x s f

abbrev forgetAnnularPhase (F : Skein.TangleOperad.PerfectAction H R) :
    annulusCategory H R .lifted ⥤ₕ annulusCategory H R .bare :=
  F.action.forgetPhase (annulusBoundaryColor .lifted)

structure RowInvariance (F : Skein.TangleOperad.PerfectAction H R) : Prop where
  forgetPhase_fullyFaithful : (forgetAnnularPhase F).underlying.FullyFaithful
  turned (x : Signs) {s} : StrictMono s →
    ∃ y : PhasedTangle (annulusBoundary .bare), RotatedCircles x s y.tangle.w
  bare (x : Signs) {y z : PhasedTangle (annulusBoundary .bare)} :
    RealizesRow x y.tangle.w → RealizesRow x z.tangle.w →
    (annulusCategory H R .bare).Isomorphic (F.action.objectOfBasedTangle y) (F.action.objectOfBasedTangle z)
  lit (y : PhasedTangle (annulusBoundary .lifted)) :
    (annulusCategory H R .bare).Isomorphic ((forgetAnnularPhase F).obj (F.action.objectOfBasedTangle y)) (F.action.objectOfBasedTangle y.forget)

lemma RealizesRow.straight {c : WordRealization h models.annulus} (l : HasStraightRows models c)
    (x) :
    RealizesRow x.toSigns (c.obj x).tangle.w := by
  obtain ⟨s, h⟩ := (straight_iff _).mp l x
  exact ⟨s, .inl h⟩

variable {F : Skein.TangleOperad.PerfectAction H R}

lemma RowInvariance.isomorphic (W : RowInvariance F) (x : Signs)
    {y z : PhasedTangle (annulusBoundary h)}
    (cy : RealizesRow x y.tangle.w) (cz : RealizesRow x z.tangle.w) :
    (annulusCategory H R h).Isomorphic (F.action.objectOfBasedTangle y)
      (F.action.objectOfBasedTangle z) := by
  cases h
  · exact W.bare x cy cz
  · exact CategoryTheory.BigradedDG.Morita.BundledCategory.Isomorphic.lift
      W.forgetPhase_fullyFaithful ((W.lit y).trans
      ((W.bare x (y := y.forget) (z := z.forget) cy cz).trans (W.lit z).symm))

lemma RowInvariance.pie (W : RowInvariance F) (k : AnnularModelAt R b models h)
    (x : Word h) (y : PhasedTangle (annulusBoundary h)) (cy : RealizesRow x.toSigns y.tangle.w) :
    (annulusCategory H R h).Isomorphic (F.action.objectOfBasedTangle y) (k.wordInHull H x) :=
  W.isomorphic _ cy (z := k.words.obj x) (.straight k.straight x)

lemma RowInvariance.erase (W : RowInvariance F) (l : AnnularModelAt R b models .lifted)
    (k : AnnularModelAt R b models .bare)
    (x : Word .lifted) :
    (annulusCategory H R .bare).Isomorphic ((forgetAnnularPhase F).obj (l.wordInHull H x))
      (k.wordInHull H x.erase) :=
  (W.lit _).trans (W.pie k x.erase _ (.straight l.straight x))

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

def vacuumDegreeBound (H : Morita.PerfectHulls) (R : PhasedCategories) : Prop :=
  ∀ a : MulticurveLabel 2, ∀ {d} (u : (pageCategory H R 2).cohomology (generator H R 0)
      (generator H R a)),
    Morita.Homogeneous d u → u ≠ 0 → d.1 ≤ 0

end PageResolution

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PageResolution
open Set Function Filter _root_.Topology
open Skein.EnhancedSewing
open Skein.FramedFamily Pages.PlanarCurves Manifold.PlanarMulticurve Skein.PhasedTangle
  Skein.Cylinder Annulus.BandDuality

variable {n : ℕ} {r : CompactIsotopy Manifold.PlanarIsotopy.ComplexPlane}

private def keep (h : r.Within (puncturedPlane n)) : CompactIsotopy (page n).toOpenManifold :=
  CompactIsotopy.restrict (p := r) (U := patch n) h

def pageEmbedding (h : r.Within (puncturedPlane n)) (t : ℝ) :
    Manifold.Collars.OrientedEmbedding (page n) (page n) where
  f := (keep h).f t
  inj := ((keep h).f t).injective
  preservesOrientation := Manifold.Orientation.PreservesOrientation.along (P := R) (fun t => (keep h).f t) (show IsPreconnected (univ : Set ℝ) from isPreconnected_univ)
    (fun _ _ _ => (keep h).smooth _) (fun t _ => ((keep h).f t).isLocalDiffeomorph)
    (mem_univ (0 : ℝ)) (mem_univ _) (by rw [(keep h).start]; exact .identity _)

lemma pageEmbedding_start (h : r.Within (puncturedPlane n)) : (pageEmbedding h 0).f = id :=
  (keep h).start

lemma pageEmbedding_onCylinder_placementFamily (h : r.Within (puncturedPlane n))
    (ρ : ℝ → unitInterval) (hρ : Retracts ρ) :
    PlacementFamily R unitInterval (fun t => (pageEmbedding h (ρ t)).onCylinder) := by
  intro z _
  have hs : SmoothAt (R.prod ((page n).toOpenManifold.prod Manifold.Gluing.openBand))
      ((page n).toOpenManifold.prod Manifold.Gluing.openBand) (fun y => ((pageEmbedding h y.1).f y.2.1, y.2.2)) z :=
    ((keep h).smoothAt _ |>.comp (smoothAt_fst.pair smoothAt_snd.fst)).pair smoothAt_snd.snd
  refine hs.smoothGermWithin.congr ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [show (ρ w.1).val = w.1 from congrArg Subtype.val (hρ ⟨w.1, hw⟩)]
  rfl

variable {I : Type}

lemma harness_path [BoundaryClassification] [Finite I] (b : OneToThree n) (C D : DisjointAnnuli n I)
    (e : ∀ i, (C i).curveClass = (D i).curveClass) :
    ∃ p, DisjointPlacements.Through p ∧ p 0 = harness C ∧ p 1 = harness D := by
  obtain ⟨r, hr, ha⟩ := BoundaryClassification.align b C D e (-1) 1
  let p (t : unitInterval) :
      Annulus.BandDuality.DisjointPlacements (fun _ : I => annulusSlab) (slab n) :=
    ⟨fun i => ((harness C).e i).comp (pageEmbedding hr t).onCylinder, by
      intro i j hij
      refine disjoint_left.mpr ?_
      rintro _ ⟨x, rfl⟩ ⟨y, h⟩
      exact disjoint_left.mp ((harness C).apart hij)
        ⟨x, rfl⟩ ⟨y, (pageEmbedding hr t).onCylinder.inj h⟩⟩
  refine ⟨p, fun ρ hρ i => (PlacementFamily.const _).thenP (pageEmbedding_onCylinder_placementFamily hr ρ hρ),
    DisjointPlacements.ext (fun i => ?_), DisjointPlacements.ext (fun i => ?_)⟩
  · change Prod.map (pageEmbedding hr 0).f id ∘ ((harness C).e i).f = _
    rw [pageEmbedding_start]; rfl
  · funext x
    refine Prod.ext (Subtype.ext (ha i x.2.val ?_ x.1.1⁻¹)) rfl
    exact Ioo_subset_Icc_self x.2.prop

variable {J : Type}

def retain (C : DisjointAnnuli n I) (f : J → I) (hf : Injective f) : DisjointAnnuli n J where
  annularChart i := C (f i)
  sep := fun _ _ h => C.sep (hf.ne h)
  essentialClass _ := C.essentialClass _
  inj := C.inj.comp hf
  preferred _ := C.preferred _

def MulticurveLabel.annuli (a : MulticurveLabel n) (b : OneToThree n) :
    DisjointAnnuli n a.multiplicities.support :=
  (a.genuine.realize b).choose

lemma MulticurveLabel.curveClass_annuli (a : MulticurveLabel n) (b : OneToThree n) (i) :
    (a.annuli b i).curveClass = i.1 :=
  (a.genuine.realize b).choose_spec i

lemma MulticurveLabel.basic_spans (a : MulticurveLabel n) (b : OneToThree n) :
    Spans (a.annuli b) a.multiplicities :=
  fun k hk => ⟨⟨k, hk⟩, a.curveClass_annuli b _⟩

variable {F : Skein.TangleOperad}

/-- Belt-array invariance on preferred placements. -/
lemma harness_isomorphic_basic [BoundaryClassification] [Finite I] (P : F.OperadLaws)
    (b : OneToThree n) {h : PhaseMode}
    (a : MulticurveLabel n) (x : CurveClass → F.nil h annulusSlab)
    (blank : ∀ k, a.multiplicities k = 0 → (F.nil h annulusSlab).Isomorphic (x k)
        (F.objectOfBasedTangle emptyTangle))
    (C : DisjointAnnuli n I) (s : Spans C a.multiplicities) :
    (F.nil h (slab n)).Isomorphic
      ((harness (a.annuli b)).on F h (fun i => x (a.annuli b i).curveClass))

      ((harness C).on F h (fun i => x (C i).curveClass)) := by
  choose f hf using (fun j : ↥a.multiplicities.support => s _ j.2)
  have inj : Injective f :=
    fun i j e => Subtype.ext (by rw [← hf, ← hf, e])
  have eq j : (a.annuli b j).curveClass = (C (f j)).curveClass := by rw [MulticurveLabel.curveClass_annuli,hf]
  refine CategoryTheory.BigradedDG.Morita.BundledCategory.Isomorphic.trans ?_
    ((harness C).on_reindex f P inj _ ?_).symm
  · obtain ⟨p, wide, start, stop⟩ := harness_path b (a.annuli b) (retain C f inj) eq
    simp_rw [eq]
    rw [← start]
    refine (DisjointPlacements.invariant_of_isotopy P p wide _).trans ?_
    rw [stop]
    exact CategoryTheory.BigradedDG.Morita.BundledCategory.Isomorphic.refl _ _
  · intro i hi
    apply blank
    by_contra m
    exact hi ⟨⟨_, Finsupp.mem_support_iff.mpr m⟩, C.inj (hf _)⟩

end PageResolution

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PageResolution
open Skein.EnhancedSewing AnnularWords
open Pages.PlanarCurves Manifold.PlanarMulticurve
open Annulus.SimpleObjects Annulus.BandDuality

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {b : CylinderOps} {n : ℕ}
variable {I : Type}

structure PageGenerators (F : Skein.TangleOperad.PerfectAction H R)
    (k : AnnularModelAt R b models .bare) (n : ℕ) :
    Prop where
  brief : OneToThree n
  generator : (pageCategory H R n).Generates (generator H R)
  ff : (forgetPhase F n).underlying.FullyFaithful
  realizedByAnnuli {I : Type} [Finite I] (C : DisjointAnnuli n I) (a : MulticurveLabel n) :
    Spans C a.multiplicities →
    (unphasedPageCategory H R n).Isomorphic ((forgetPhase F n).obj (PageResolution.generator H R a))
      ((harness C).on F.action .bare (fun i => k.wordInHull H (strip C a i)))

lemma MulticurveLabel.Below.spans {a a' : MulticurveLabel n} (r : a'.Below a)
    {C : DisjointAnnuli n I} (s : Spans C a.multiplicities) : Spans C a'.multiplicities :=
  fun k hk => s k (Finsupp.support_mono r.le hk)

lemma width (C : DisjointAnnuli n I) (a : MulticurveLabel n) (i) :
    (strip C a i).weightLabel.symmetricDegree = a.multiplicities (C i).curveClass :=
  Word.weightLabel_n _

lemma exists_below_of_stripSummands [BoundaryClassification] [Finite I] (b : OneToThree n) (C : DisjointAnnuli n I)
    (a : MulticurveLabel n) (s : Spans C a.multiplicities)
    (c : ∀ i, (strip C a i).weightLabel.Summand) :
    ∃ a' : MulticurveLabel n, a'.Below a ∧ ∀ i, (strip C a' i).weightLabel = (c i).tag := by
  let r i := (strip C a i).weightLabel.symmetricDegree
  let t i := (c i).tag.symmetricDegree
  have e : C.classMultiplicity r = a.multiplicities :=
    C.classMultiplicity_eq_of _ (fun i => (width C a i).symm) s
  have l : C.classMultiplicity t ≤ a.multiplicities := by
    conv_rhs => rw [← e]
    exact C.multiplicity_le_iff.mpr (fun i => (c i).length_le)
  have m : ∀ k, C.classMultiplicity t k ≡ a.multiplicities k [MOD 2] := by
    rw [← e]
    apply C.classMultiplicity_modeq
    intro i
    have er := (strip C a i).weightLabel.n_mod
    have et := (c i).tag.n_mod
    rw [(c i).charge] at et
    unfold Nat.ModEq t r
    omega
  let a' : MulticurveLabel n :=
    ⟨C.classMultiplicity t, C.compatibleClasses b _, a.vanishes_at_punctures.congr
        (fun k => (m k).symm)⟩
  refine ⟨a', ⟨l, m⟩, fun i => HighestWeight.ext ?_ ?_⟩
  · rw [width]
    exact C.at_curveClass t i
  · rw [(c i).charge, Word.weightLabel_charge, Word.weightLabel_charge]
    exact alternatingWord_mass_eq m _

variable {F : Skein.TangleOperad.PerfectAction H R} {k : AnnularModelAt R b models .bare}
variable (P : F.action.OperadLaws) (m : PageGenerators F k n)

include P m in
lemma realizedByAnnuli_retract {a a' : MulticurveLabel n} (rel : a'.Below a) :
    Nonempty ((pageCategory H R n).Retract (generator H R a') (generator H R a)) := by
  let C := a.annuli m.brief
  have s := a.basic_spans m.brief
  have p := m.realizedByAnnuli C a s
  have p' := m.realizedByAnnuli C a' (rel.spans s)
  refine ⟨CategoryTheory.BigradedDG.Morita.BundledCategory.Retract.lift m.ff (p'.some.retract.trans
    ((((harness C).perfectMap P .bare).ret ?_).trans p.symm.some.retract))⟩
  intro i
  exact ((k.representationHull H).retract (strip C a' i) (strip C a i)
    (alternatingWord_mass_eq rel.parity _) (rel.le _)).some

/-- A top summand with correct erasure. -/
structure TopSummand (F : Skein.TangleOperad.PerfectAction H R)
    (k : AnnularModelAt R b models .bare)
    (a : MulticurveLabel n) (x : pageCategory H R n) : Prop where
  retract : Nonempty ((pageCategory H R n).Retract x (generator H R a))
  isomorphic {I : Type} [Finite I] (C : DisjointAnnuli n I) :
    Spans C a.multiplicities →
    (unphasedPageCategory H R n).Isomorphic ((forgetPhase F n).obj x)
      ((harness C).on F.action .bare (fun i => (k.simpleSystem H).simple (strip C a i).weightLabel))

variable [BoundaryClassification]

include P m in
lemma exists_topSummand (a : MulticurveLabel n) : ∃ x, TopSummand F k a x := by
  let C := a.annuli m.brief
  have p := m.realizedByAnnuli C a (a.basic_spans m.brief)
  have r : (unphasedPageCategory H R n).Retract ((harness C).on F.action .bare
      (fun i => (k.simpleSystem H).simple (strip C a i).weightLabel)) ((forgetPhase F n).obj (generator H R a)) :=
    (((harness C).perfectMap P .bare).ret
      (fun i => ((k.simpleSystem H).retract_word (strip C a i)).some)).trans p.symm.some.retract
  obtain ⟨x, ret, like⟩ := (pageHull H R n).perfect.liftRetract m.ff r
  refine ⟨x, ret, fun D s => like.symm.trans
    (harness_isomorphic_basic (h := .bare) P m.brief a
      (fun t => (k.simpleSystem H).simple (alternatingWord n a.multiplicities t).weightLabel) ?_ D s)⟩
  intro t h
  rw [alternatingWord_eq_blank h, Word.weightLabel_nil]
  exact (k.simpleSystem H).simple_nil

variable {top : MulticurveLabel n → pageCategory H R n} (ok : ∀ a, TopSummand F k a (top a))

include P m ok

lemma split_top (a : MulticurveLabel n) :
    ∃ (l : ℕ) (j : Fin l → MulticurveLabel n), (∀ t, (j t).Below a) ∧
      Nonempty ((pageCategory H R n).Biproduct (top ∘ j) (generator H R a)) := by
  classical
  let C := a.annuli m.brief
  have s := a.basic_spans m.brief
  let G := ∀ i, (strip C a i).weightLabel.Summand
  choose j hj ej using exists_below_of_stripSummands m.brief C a s
  let e := (Fintype.equivFin G).symm
  refine ⟨_, j ∘ e, fun _ => hj _, ?_⟩
  obtain ⟨x, ⟨q⟩⟩ := (pageHull H R n).perfect.biproduct (top ∘ j)
  suffices h : (pageCategory H R n).Isomorphic x (generator H R a) from
    ⟨(q.transport (fun _ => CategoryTheory.BigradedDG.Morita.CohomologyIso.refl _ _) h.some).reindex e⟩
  let B := ((harness C).perfectMap P .bare).biproduct
    (fun i => (k.simpleSystem H).biproduct_obj (strip C a i))
  refine CategoryTheory.BigradedDG.Morita.BundledCategory.Isomorphic.lift m.ff
    (((q.map _).isomorphic
    (B.transport ?_ (CategoryTheory.BigradedDG.Morita.CohomologyIso.refl _ _))).trans (m.realizedByAnnuli C a s).symm)
  intro c
  have h := (ok (j c)).isomorphic C ((hj c).spans s)
  simp_rw [ej c] at h
  exact h.symm.some

omit [BoundaryClassification] in
lemma top_zero :
    (pageCategory H R n).Isomorphic (top 0) (generator H R (0 : MulticurveLabel n)) := by
  let C := (0 : MulticurveLabel n).annuli m.brief
  have s := (0 : MulticurveLabel n).basic_spans m.brief
  refine CategoryTheory.BigradedDG.Morita.BundledCategory.Isomorphic.lift m.ff
    (((ok 0).isomorphic C s).trans
    (((harness C).preserves_equivalence (h := .bare) P ?_).trans (m.realizedByAnnuli C 0 s).symm))
  intro i
  have z : strip C 0 i = .nil := alternatingWord_eq_blank rfl
  rw [z, Word.weightLabel_nil]
  exact (k.simpleSystem H).simple_nil

lemma top_power (a : MulticurveLabel n) :
    (pageCategory H R n).GeneratedOnDiagonal top (generator H R a) := by
  obtain ⟨l, j, -, ⟨q⟩⟩ := split_top P m ok a
  exact CategoryTheory.BigradedDG.Morita.BundledCategory.GeneratedInDegrees.biproduct
    (pageHull H R n).perfect q (fun i => .self (j i) rfl)

lemma top_generator : (pageCategory H R n).Generates top := by
  have d := (pageHull H R n).perfect
  rw [CategoryTheory.BigradedDG.Morita.BundledCategory.generates_iff_thick d]
  intro u
  apply (m.generator.thick d u).bind
  rintro _ ⟨a, rfl⟩
  exact CategoryTheory.BigradedDG.Morita.BundledCategory.GeneratedInDegrees.thick d.shift.some
    (top_power P m ok a)

omit ok

lemma pageSummands : ∃ L : PageSummands H R n, CompatibleAnnuli F k L := by
  choose t ht using exists_topSummand P m
  have base : (sheet t).GeneratorLaws :=
    ⟨top_generator P m ht, fun i => (ht i).retract, fun i => by
      obtain ⟨l, j, -, q⟩ := split_top P m ht i
      exact ⟨l, j, q⟩,
      top_zero P m ht, top_power P m ht⟩
  exact ⟨⟨t, base, split_top P m ht, realizedByAnnuli_retract P m⟩,
    m.ff, m.realizedByAnnuli, fun C a => (ht a).isomorphic C⟩

omit m

theorem pageFamily (h : ∀ {n}, TwoOrThree n → PageGenerators F k n) :
    ∃ T : PageFamily H R, CompatiblePages F k T :=
  ⟨fun b => (pageSummands P (h b)).choose, fun b => (pageSummands P (h b)).choose_spec⟩

end PageResolution

end

end OAI.Geometry.ExoticSphere
