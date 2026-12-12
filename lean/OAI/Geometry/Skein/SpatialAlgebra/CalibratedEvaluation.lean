import OAI.Geometry.Skein.CylinderMovie.FrameEnds
import OAI.Geometry.Skein.CylinderMovie.GradedEvaluation
import OAI.Geometry.Skein.CylinderMovie.Splicing
import OAI.Geometry.Skein.EnhancedSewing.Comparison
import OAI.Geometry.Skein.SpatialAlgebra.Calibration
import OAI.Geometry.Skein.SpatialAlgebra.PhasePair

/-!
Evaluating a movie in a calibrated spatial diagram agrees with its value in the cylinder algebra.
-/

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {K : BallOperations} {h : PhaseMode} {s t u : PhasedSite h}
variable {x y z : EnhancedSewing.PhasedTangle s}
variable [HasMovieOperations]

private def Represents (p : PhasedFilm K x y) (a : WireMovie K x y) (z : s.movieDomain.X) : Prop :=
  p.diagram.w z = a.val.w z ∧ (z ∈ p.diagram.exterior → a.val.u z = p.phase z)

section
omit [HasMovieOperations]
variable {i j : EnhancedSewing.PhasedTangle t}

private theorem represents {p : PhasedFilm K x y} {a : WireMovie K x y}
    (hs : p.diagram.list.map toGerm = a.val.labeledGerms)
    (h : ∀ z, Represents p a z) : RepresentsGerms a.val p.toPhasedDiagram where
  labeledGerms := hs
  frame := funext fun z => (h z).1
  phase := fun z => (h z).2

private theorem pass {a : WireMovie K x y} {p : PhasedFilm K x y}
    (h : RepresentsGerms a.val p.toPhasedDiagram)
    (q : PhasedFilm K i j) (b : WireMovie K i j)
    (f : s.movieDomain.X → t.movieDomain.X) (hf : ∀ z, LocalDiffeoAt (Ambient s.piece)
        (Ambient t.piece) f z)
    (l : List (LabelledBall K t.movieDomain))
    (hg : openings l ⊆ openings q.diagram.list)
    (hs : p.diagram.Sends f l)
    (hw : pullFrame s.movieDomain.toOpenManifold (B := t.movieDomain.toOpenManifold) f q.diagram.w =
        p.diagram.w)
    (hu : EqOn p.phase (q.phase ∘ f) p.diagram.exterior)
    (hi : gaugePull (Ambient s.piece) (B := Ambient t.piece) f 1 b.val.field = a.val.field) :
    a.val.labeledGerms.map (LabeledGerm.map (CylinderMovie.cylinder t.piece) f) = l.map toGerm ∧
    ∀ z, Represents q b (f z) := by
  refine ⟨?_, fun z => ⟨(hf z).cancel.mp ?_, fun hz => ?_⟩⟩
  · rw [← h.labeledGerms]
    exact toGerms_map hs
  · erw [hw, h.frame]
    exact congrArg Fiber.frame (congrFun hi.symm z)
  · rw [← openings_map hs] at hg
    have he : z ∈ p.diagram.exterior := fun hm => hz (hg ⟨z, hm, rfl⟩)
    exact (div_one _).symm.trans ((congrArg Fiber.phase (congrFun hi z)).trans
      ((h.phase he).trans (hu he)))

private theorem represents_still {p : PhasedFilm K x y} {s' : Set s.piece.inside.X}
    (h : p.FixedOn s') {a : WireMovie K x y} {z : s.movieDomain.X} (hz : z.1 ∈ s')
    (ha : a.val.field z = still (decoratedTangle x) z) : Represents p a z :=
  ⟨(h.1 (by exact hz)).trans (congrArg Fiber.frame ha.symm),
    fun _ => (congrArg Fiber.phase ha).trans ((div_one _).trans (h.2 (by exact hz)).symm)⟩

end

theorem blooms_id {p : PhasedFilm K x x} (h : p.Id) :
    RepresentsGerms (idle K (decoratedTangle x)).val p.toPhasedDiagram where
  labeledGerms := by
    erw [h.1.1]; rfl
  frame := h.1.2
  phase := fun z _ => (div_one _).trans (congrFun h.2.symm z)

variable {a : WireMovie K x y} {p : PhasedFilm K x y}

theorem blooms_back (h : RepresentsGerms a.val p.toPhasedDiagram)
    {q : PhasedFilm K y.minus x.minus} (hq : p.MapsTo q (revTime s)) :
    RepresentsGerms (reflectWire a).val q.toPhasedDiagram := by
  obtain ⟨hl, he⟩ := pass h q (reflectWire a) (revTime s) (fun _ => mirrorLocalDiffeo _) _
    Subset.rfl hq.1 hq.2.1.symm hq.2.2 (reversal_involutive s.piece _)
  refine represents hl.symm (fun z => ?_)
  obtain ⟨z, rfl⟩ := (mirrorMap_involutive s.piece).surjective z
  exact he z

theorem blooms_mapWire (h : RepresentsGerms a.val p.toPhasedDiagram)
    {f : UnaryOp s t} {q : PhasedFilm K (f.obj x) (f.obj y)} (hq : f.ActsOnFilms p q) :
    RepresentsGerms (mapWire f a).val q.toPhasedDiagram := by
  have m := placeUnary_spec (phasedUnary f) a
  obtain ⟨hl, he⟩ := pass h q (mapWire f a) (Prod.map f.embedding.f id)
    (fun z => (place_here ((phasedUnary f).placements ()) _).prod localDiffeoAt_id) _
    Subset.rfl hq.1.1.1 hq.1.1.2 (fun z _ => congrFun hq.1.2 z) m.field
  refine represents (m.pins.trans hl).symm ?_
  rintro ⟨z, t⟩
  by_cases hz : z ∈ range f.embedding.f
  · obtain ⟨z, rfl⟩ := hz
    exact he (z, t)
  · exact represents_still hq.2 hz (m.out (decoratedTangle x) hz)

theorem blooms_pairWire {i j : EnhancedSewing.PhasedTangle t} {b : WireMovie K i j}
    {q : PhasedFilm K i j}
    (ha : RepresentsGerms a.val p.toPhasedDiagram) (hb : RepresentsGerms b.val q.toPhasedDiagram)
    {f : BinaryOp s t u} {k : PhasedFilm K (f.obj x i) (f.obj y j)} (hk : f.ActsOnFilms p q k) :
    RepresentsGerms (pairWire f a b).val k.toPhasedDiagram := by
  have m := placeBinary_spec (phasedBinary f) a b
  obtain ⟨l, r, e, hl, hr⟩ := hk.1
  obtain ⟨el, pl⟩ := pass ha k (pairWire f a b) (Prod.map f.leftEmbedding.f id)
    (fun z => (place_here ((phasedBinary f).placements false) _).prod localDiffeoAt_id) l
    (by rw [e, openings_append]; exact subset_union_left)
    hl.1.1 hl.1.2 (fun z _ => congrFun hl.2 z) m.fst
  obtain ⟨er, pr⟩ := pass hb k (pairWire f a b) (Prod.map f.rightEmbedding.f id)
    (fun z => (place_here ((phasedBinary f).placements true) _).prod localDiffeoAt_id) r
    (by rw [e, openings_append]; exact subset_union_right)
    hr.1.1 hr.1.2 (fun z _ => congrFun hr.2 z) m.snd
  apply represents
  · erw [e, List.map_append, ← el, ← er]
    exact m.pins.symm
  rintro ⟨z, t⟩
  by_cases hz : z ∈ range f.leftEmbedding.f ∪ range f.rightEmbedding.f
  · rcases hz with ⟨z,rfl⟩|⟨z,rfl⟩
    · exact pl (z, t)
    · exact pr (z, t)
  · exact represents_still hk.2 hz (m.out (decoratedTangle x) (decoratedTangle i) hz)

variable [BallRealization]

omit [HasMovieOperations] in
private theorem represents_mid
    (hs : p.diagram.list.map toGerm = a.val.labeledGerms)
    (hm : ∀ z, p.diagram.w (z, midTime) = a.val.w (z, midTime) ∧ (z, midTime) ∉
        balls p.diagram.list)
    (e : ∀ z t, t ≠ midTime → Represents p a (z, t)) : RepresentsGerms a.val p.toPhasedDiagram := by
  apply represents hs
  rintro ⟨z, t⟩
  by_cases ht : t = midTime
  case neg => exact e z t ht
  subst t
  refine ⟨(hm z).1, fun h_ext => ?_⟩
  obtain ⟨b, hb⟩ := (moviePresentation K x y).to_generator p
  have hw : a.val.field.frame = b.val.field.frame := by
    apply Eq.trans _ hb.frame
    symm
    funext ⟨z, t⟩
    by_cases ht : t = midTime
    · subst t; exact (hm z).1
    · exact (e z t ht).1
  have hnb : (z, midTime) ∉ b.val.centers := fun h => h_ext (hb.centers h)
  have hna : (z, midTime) ∉ a.val.centers := by
    erw [GermDiagram.centers, ← hs, hb.labeledGerms]
    exact hnb
  have ga := (Movie.admissible a).phaseCompatible _ hna
  have gb := (Movie.admissible b).phaseCompatible _ hnb
  rw [← hb.phase h_ext]
  cases h
  · exact (ga.unphased rfl).trans (gb.unphased rfl).symm
  have hc := (ga.phased rfl).div (gb.phased rfl)
  rw [hw, div_self', Topology.HermitianLine.Line.within_one, continuousWithinAt_univ] at hc
  have f : Tendsto (Prod.mk z) (𝓝[<] midTime) (𝓝 (z, midTime)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  refine div_eq_one.mp (tendsto_nhds_unique_of_eventuallyEq (hc.tendsto.comp f)
    tendsto_const_nhds ?_)
  have : T2Space s.movieDomain.X := (CylinderMovie.cylinder s.piece).hausdorff
  filter_upwards [self_mem_nhdsWithin,
    f.eventually ((balls_compact _).isClosed.isOpen_compl.mem_nhds (hm z).2)] with t ht he
  have hx : (z, t) ∈ p.diagram.exterior := fun h => he (openings_subset h)
  exact div_eq_one.mpr (((e z t (ne_of_lt ht)).2 hx).trans (hb.phase hx).symm)

theorem blooms_splice {a : WireMovie K y z} {p : PhasedFilm K y z} {b : WireMovie K x y}
    {q : PhasedFilm K x y}
    (ha : RepresentsGerms a.val p.toPhasedDiagram) (hb : RepresentsGerms b.val q.toPhasedDiagram)
    {k : PhasedFilm K x z} (hk : p.Stacks q k) : RepresentsGerms (splice a b).val
      k.toPhasedDiagram := by
  have m := splice_spec a b
  obtain ⟨⟨wq, wp, wm, l, r, hl, hr, e⟩, uq, up⟩ := hk
  change k.diagram.list = l ++ r at e
  obtain ⟨el, pl⟩ := pass ha k (splice a b) (upperMap s.piece)
    (place_here (upperPlace s.piece)) l
    (by rw [e, openings_append]; exact subset_union_left)
    hl wp (fun z _ => congrFun up z) m.upper
  obtain ⟨er, pr⟩ := pass hb k (splice a b) (lowerMap s.piece)
    (place_here (lowerPlace s.piece)) r
    (by rw [e, openings_append]; exact subset_union_right)
    hr wq (fun z _ => congrFun uq z) m.lower
  apply represents_mid
  · erw [e, List.map_append, ← el, ← er]
    exact m.pins.symm
  · intro z
    refine ⟨(wm z).trans (((congrArg Fiber.frame (m.seam z)).trans
      (pullFrame_fst (B := openUnitInterval) y.tangle.w (z, midTime))).symm), ?_⟩
    erw [e, balls_append, ← balls_map hl, ← balls_map hr]
    rintro (⟨⟨_,t⟩,_,e⟩|⟨⟨_,t⟩,_,e⟩)
    · exact (half_after t).ne' (congrArg Prod.snd e)
    · exact (half_before t).ne (congrArg Prod.snd e)
  intro z t ht
  rcases ht.lt_or_gt with h|h
  · obtain ⟨t, rfl⟩ := via_lower h
    exact pr (z, t)
  · obtain ⟨t, rfl⟩ := via_upper h
    exact pl (z, t)

omit [HasMovieOperations] in
def representative (p : PhasedFilm K x y) : WireMovie K x y :=
  ((moviePresentation K x y).to_generator p).choose

omit [HasMovieOperations] in
theorem blooms_representative (p : PhasedFilm K x y) :
    RepresentsGerms (representative p).val p.toPhasedDiagram :=
  ((moviePresentation K x y).to_generator p).choose_spec

omit [HasMovieOperations] in
theorem representative_respectsRelations (rr : ReparamRefl K) {V : Type} [AddCommGroup V] [Module ℂ V]
    {f : WireMovie K x y → V} (hf : BallGerm.RespectsRelations f) :
    EnhancedSewing.RespectsRelations PhasedFilm.toPhasedDiagram (fun p => f (representative p)) ∧
      ∀ a p, RepresentsGerms a.val p.toPhasedDiagram → f a = f (representative p) := by
  obtain ⟨v, hv, e⟩ := (moviePresentation K x y).to_respectsBallRelations rr hf
  obtain rfl : v = fun p => f (representative p) :=
    funext fun p => (e _ _ (blooms_representative p)).symm
  exact ⟨hv, e⟩

omit [BallRealization] in
theorem BareComparison.read_mkClass_film {k : CylinderModels K} {F : FilmComposition K} {P : Placements K}
    (c : BareComparison k F P)
    (ha : RepresentsGerms a.val p.toPhasedDiagram) :
    c.read (mkClass p.film) = (k.phaseForgetful h).map ((k.skeinPresentation h).movieClass a) ∧
      p.eval = CylinderMovie.degree a := by
  obtain ⟨hc, hp⟩ := c.post p.film (forgetPhaseMovie a) ⟨ha.frame, ha.labeledGerms⟩
  exact ⟨hc.trans (k.forgetPhaseMovie a), hp⟩

omit [HasMovieOperations] in
theorem degree_representative (p : PhasedFilm K x y) :
    CylinderMovie.degree (representative p) = p.eval :=
  congrArg (· + boundaryShift (site s)) (BallRealization.degree
      (blooms_representative p).toRealizes)

end

end OAI.Geometry.Skein.CylinderMovie

/-! Movie image under the global calibration. -/

namespace OAI.Geometry.Skein.SpatialAlgebra.Calibration

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing PhasedTangle Cylinder CylinderReparam CylinderMovie TangleCategory Skein
  SpatialAlgebra

variable [HasMovieOperations] {K : BallOperations} {films : FilmComposition K} {P : Placements K}
  {k : CylinderModels K}
variable {S : PhasePair} {R : S.Reflection} (n : Calibration k R) (c : BareComparison k films P)
variable {s t u : Site}

open OAI.CategoryTheory.DG.ArrowMonoid

abbrev coefficient {x y : s.obj} :
    TangleCategory.Hom K x y →ₗ[ℂ] (S.cylinderAlgebra .bare).Hom (castAct x) (castAct y) :=
  (n.map (unphased s)).map.toLinearMap.comp c.read.toLinearMap

def movieImage (s : Site) : FilmRepresentation films (S.places.C s) where
  get := n.coefficient c
  graded w := (n.map (unphased s)).map.map_degree (c.gr w)
  comp a b :=
    (congrArg ((n.map (unphased s)).map) (c.comp a b)).trans
      ((n.map (unphased s)).map_mul ..)
  id x :=
    (congrArg ((n.map (unphased s)).map) (c.id x)).trans
      ((n.map (unphased s)).map_one _)

variable (S) in
abbrev includeHomology (s : Site) :
    (S.places.C s).asBimoduleObject ⟶ (S.cylinderAlgebra .bare).homologyCategory (unphased s) :=
  CohomologyCat.Q.map (enterBareFiber (S.globalDiagram .bare) s)

lemma enter_log {x y : s.obj} (a : TangleCategory.Hom K x y) :
    (includeHomology S s).map ((n.movieImage c s).get a) = (n.map (unphased s)).map (c.read a) :=
  DFunLike.congr_fun (Morita.CohomologyMap.ofMap_id _) ((n.movieImage c s).get a)

section
omit [HasMovieOperations]
variable (S)

lemma includeHomology_unary (p : UnaryPlacement s t) :
    (S.places.one p).markedMap.cohomology ≫ includeHomology S t =
      includeHomology S s ≫ (S.cylinderAlgebra .bare).unary (ordinaryUnary p) := by
  erw [IsLocal.places_one, CohomologyCat.strict_cohomology]
  exact (CohomologyCat.Q.map_comp ..).symm.trans
    (CohomologyCat.Q.map_comp (enterBareFiber (S.globalDiagram .bare) s) (push _ (ordinaryUnary p)))

lemma includeHomology_binary (p : BinaryPlacement s t u) :
    (S.places.binaryOp p).markedMap.cohomology ≫ includeHomology S u =
      (includeHomology S s ⊗ₘ includeHomology S t) ≫ (S.cylinderAlgebra .bare).binary
        (ordinaryBinary p) := by
  have a := congrArg MarkedDG.Hom.cohomology ((S.isLocal .bare).bareBinary_enter p)
  simp only [MarkedDG.comp_cohomology, MarkedDG.tensor_cohomology,
      CohomologyCat.strict_cohomology] at a
  erw [IsLocal.places_two, IsLocal.binary_cylinderAlgebra]
  exact a

lemma includeHomology_binary_map (p : BinaryPlacement s t u) {x y : s.obj} {z w : t.obj}
    (a : (S.places.C s).cohomHom x y) (b : (S.places.C t).cohomHom z w) :
    (includeHomology S u).map ((S.places.binaryOp p).mapCohomology₂ a b) =
      (S.cylinderAlgebra .bare).send₂ (ordinaryBinary p) ((includeHomology S s).map a)
        ((includeHomology S t).map b) := by
  let d :=
    CohomologyCat.both (X := (S.places.C s).asBimoduleObject) (Y := (S.places.C t).asBimoduleObject)
      a b
  change (includeHomology S u).map ((S.places.binaryOp p).mapCohomology d) = _
  rw [← MarkedDG.marked_map]
  have q := congrArg (fun g => tag (g.map d)) (includeHomology_binary S p)
  have e := tag_inj q
  refine e.trans ?_
  let f := ordinaryBinary p
  exact (congrArg (((S.cylinderAlgebra .bare).binary f).map)
    (CohomologyCat.tensorHom_both (includeHomology S s) (includeHomology S t) a b)).trans
      ((S.cylinderAlgebra .bare).binary_pair f ..)

end

lemma sends (p : UnaryPlacement s t) :
    Sends P (n.movieImage c s) (n.movieImage c t) (S.places.one p) := by
  intro x y a
  apply ((CohomologyCat.qff_of_iso (includeHomology S t)) _ _).injective
  rw [enter_log, c.unary, ← MarkedDG.marked_map]
  let f := ordinaryUnary p
  have e := (n.forward .bare).send trivial trivial f (c.read a)
  refine e.trans (Eq.trans ?_ (tag_inj (congrArg
    (fun g => tag (g.map ((n.movieImage c s).get a))) (includeHomology_unary S p).symm)))
  exact congrArg (((S.cylinderAlgebra .bare).unary f).map) (n.enter_log c a).symm

lemma sends₂ (p : BinaryPlacement s t u) :
    Sends₂ P (n.movieImage c s) (n.movieImage c t) (n.movieImage c u) (S.places.binaryOp p) := by
  intro x y z w a b
  apply ((CohomologyCat.qff_of_iso (includeHomology S u)) _ _).injective
  let f := ordinaryBinary p
  have e₀ := n.enter_log c (s := u) (P.two p a b)
  have e₁ := congrArg (n.map (unphased u)).map (c.binary p a b)
  have e₂ := (n.forward .bare).send₂ trivial trivial trivial f (c.read a) (c.read b)
  have e₃ :=
    congrArg₂ ((S.cylinderAlgebra .bare).send₂ f (p := castAct x) (q := castAct y) (u := castAct z)
        (v := castAct w) · ·)
    (n.enter_log c a) (n.enter_log c b)
  have e₄ := includeHomology_binary_map S p ((n.movieImage c s).get a) ((n.movieImage c t).get b)
  exact e₀.trans (e₁.trans (e₂.trans (e₄.trans e₃).symm))

end

end OAI.Geometry.Skein.SpatialAlgebra.Calibration

/-! ## Action under entry -/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open TangleCategory EnhancedSewing PhasedTangle CylinderMovie OAI.Algebra.BigradedComplex
  OAI.CategoryTheory.BigradedDG

open OAI.CategoryTheory.DG.MarkedDG (strict)
open OAI.CategoryTheory.DG.CohomologyCat (Q)
variable {h : PhaseMode}
section
variable {s t u : PhasedSite h}

private lemma readSquare
    {X Y Z X' Y' Z' : CohomologyCat}
    (f : X ⊗ Y ⟶ Z) (g : X' ⊗ Y' ⟶ Z')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (q : f ≫ w = (u ⊗ₘ v) ≫ g)
    {i j k l} (a : X.dg.cohomHom i j) (b : Y.dg.cohomHom k l) {a' b'}
    (ha : u.map a = a') (hb : v.map b = b') :
    ArrowMonoid.tag (w.map (f.map (CohomologyCat.both (X := X) (Y := Y) a b))) =
      ArrowMonoid.tag (g.map (CohomologyCat.both (X := X') (Y := Y') a' b')) := by
  subst a'; subst b'
  have z := congrArg (fun t => ArrowMonoid.tag (t.map (CohomologyCat.both (X := X) (Y := Y) a b))) q
  rw [CohomologyCat.comp_map, CohomologyCat.comp_map, CohomologyCat.tensorHom_both] at z
  exact z

private lemma across {X Y Z X' Y' Z' : MarkedDG}
    {f : (X ⊗ Y).Obj → Z.Obj}
    (m : Morita.QuasiFunctor (X ⊗ Y).dg Z.dg f)
    (g : X' ⊗ Y' ⟶ Z')
    (u : X.dgCat ⟶ X'.dgCat) (v : Y.dgCat ⟶ Y'.dgCat) (w : Z.dgCat ⟶ Z'.dgCat)
    (q : m.markedMap ≫ strict w = (strict u ⊗ₘ strict v) ≫ g)
    {i j k l} (a : X.dg.cohomHom i j) (b : Y.dg.cohomHom k l) {a' b'}
    (ha : (CohomologyCat.Q.map u).map a = a') (hb : (CohomologyCat.Q.map v).map b = b') :
    ArrowMonoid.tag ((CohomologyCat.Q.map w).map (m.mapCohomology (MarkedDG.pair a b))) =
      ArrowMonoid.tag (g.cohomology.map
        (CohomologyCat.both (X:=X'.cohomologyObj) (Y:=Y'.cohomologyObj) a' b')) := by
  have z := congrArg MarkedDG.Hom.cohomology q
  erw [MarkedDG.comp_cohomology, MarkedDG.comp_cohomology, MarkedDG.tensor_cohomology,
    CohomologyCat.strict_cohomology, CohomologyCat.strict_cohomology, CohomologyCat.strict_cohomology] at z
  exact readSquare (X := X.cohomologyObj) (Y := Y.cohomologyObj)
    (X' := X'.cohomologyObj) (Y' := Y'.cohomologyObj)
    m.markedMap.cohomology g.cohomology (CohomologyCat.Q.map u) (CohomologyCat.Q.map v) (CohomologyCat.Q.map w) z a b ha hb

private lemma mapPoint {X : DGCat} {I : Type} (f : I → X.Obj)
    {i j} (a : X.marked.dg.cohomHom (f i) (f j)) :
    ((CohomologyCat.Q.map (DGCat.inducedInclusion (A := X) f)).map (i := i) (j := j) a) = a := by
  exact DFunLike.congr_fun (Morita.CohomologyMap.ofMap_id _) a

lemma Q_phasedFiber (F : GlobalDiagram h) {i j} (a : (phasedFiber F s).cohomHom i j) :
    (CohomologyCat.Q.map (enterPhasedFiber F s)).map a = a :=
  mapPoint _ a

namespace PhasePair.Reflection
variable {S : PhasePair} (R : S.Reflection)

lemma diskAction_binary_tag (p : BinaryOp s t u) {x y i j}
    (a : (R.diskAction.C s).cohomHom x y) (b : (R.diskAction.C t).cohomHom i j) :
    ArrowMonoid.tag (A := S.on (site u))
      (i := decoratedTangle (p.obj x i)) (j := decoratedTangle (p.obj y j))
        ((R.diskAction.binaryOp p).mapCohomology (i := (x, i)) (i' := (y, j))
          (Morita.crossProduct a b)) =
        ArrowMonoid.tag (((S.isLocal h).pair (phasedBinary p)).cohomology.map
          (i:=(decoratedTangle x,decoratedTangle i)) (j:=(decoratedTangle y,decoratedTangle j)) (Morita.crossProduct a b)) := by
  have k := across
    (X := (R.diskAction.C s).indexed) (Y := (R.diskAction.C t).indexed) (Z := (R.diskAction.C u).indexed)
    (X' := (S.on (site s)).indexed) (Y' := (S.on (site t)).indexed) (Z' := (S.on (site u)).indexed)
    (R.diskAction.binaryOp p) ((S.isLocal h).pair (phasedBinary p))
    (enterPhasedFiber (S.globalDiagram h) s) (enterPhasedFiber (S.globalDiagram h) t) (enterPhasedFiber (S.globalDiagram h) u)
    (by erw [R.diskAction_binary_markedMap]; exact (S.isLocal h).phasedBinary_enter p) a b
    (Q_phasedFiber (s := s) (S.globalDiagram h) a) (Q_phasedFiber (s := t) (S.globalDiagram h) b)
  erw [Q_phasedFiber] at k
  exact k

lemma diskAction_unary_mapQ (p : UnaryOp s t) {x y} (a : (R.diskAction.C s).cohomHom x y) :
    (R.diskAction.one p).mapCohomology a =
      (CohomologyCat.Q.map (push (S.globalDiagram h) (PhasedTangle.phasedUnary p))).map
        (i := decoratedTangle x) (j := decoratedTangle y) a :=
  MarkedDG.strict_map (SpatialAlgebra.phasedUnary (S.globalDiagram h) p) a

lemma diskAction_rev_mapQ {x y} (a : (R.diskAction.C s).cohomHom x y) :
    (R.diskAction.rev s).mapCohomology a =
      (CohomologyCat.Q.map ((R.mirror h).flip (site s))).map (i := decoratedTangle x)
        (j := decoratedTangle y) a :=
  MarkedDG.strict_map ((R.mirror h).rev s) a

lemma drop_Q {x y} (a : (R.diskAction.C s).cohomHom x y) :
    (R.drop s).mapCohomology a =
      (CohomologyCat.Q.map (S.forgetPhaseBackground (site s))).map (i := decoratedTangle x)
        (j := decoratedTangle y) a :=
  MarkedDG.strict_map (S.lower s) a

end PhasePair.Reflection

end
variable {s t u : Site}

lemma Q_bareFiber (F : GlobalDiagram .bare) {i j} (a : (bareFiber F s).cohomHom i j) :
    (CohomologyCat.Q.map (enterBareFiber F s)).map a = a :=
  mapPoint _ a

namespace IsLocal
variable {F : GlobalDiagram .bare} (R : IsLocal F)

lemma places_two_tag (p : BinaryPlacement s t u) {x y i j}
    (a : (R.places.C s).cohomHom x y) (b : (R.places.C t).cohomHom i j) :
    ArrowMonoid.tag (A := actual F (unphased u))
      (i := unphasedDecoratedTangle (unphased u) (p.obj x i)) (j := unphasedDecoratedTangle
          (unphased u) (p.obj y j)) ((R.places.binaryOp p).mapCohomology (i := (x, i))
          (i' := (y, j)) (Morita.crossProduct a b)) =
        ArrowMonoid.tag ((R.pair (ordinaryBinary p)).cohomology.map
          (i:=(unphasedDecoratedTangle (unphased s) x,unphasedDecoratedTangle (unphased t) i)) (j:=(unphasedDecoratedTangle (unphased s) y,unphasedDecoratedTangle (unphased t) j)) (Morita.crossProduct a b)) := by
  have k := across
    (X := (R.places.C s).indexed) (Y := (R.places.C t).indexed) (Z := (R.places.C u).indexed)
    (X' := (actual F (unphased s)).indexed) (Y' := (actual F (unphased t)).indexed) (Z' := (actual F (unphased u)).indexed)
    (R.places.binaryOp p) (R.pair (ordinaryBinary p))
    (enterBareFiber F s) (enterBareFiber F t) (enterBareFiber F u)
    (by erw [R.places_two]; exact R.bareBinary_enter p) a b
    (Q_bareFiber (s := s) F a) (Q_bareFiber (s := t) F b)
  erw [Q_bareFiber] at k
  exact k

end IsLocal

end

end OAI.Geometry.Skein.SpatialAlgebra

/-! Literal equations on H. -/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.ArrowMonoid
open TangleCategory EnhancedSewing PhasedTangle CylinderMovie OAI.Algebra.BigradedComplex
  OAI.CategoryTheory.BigradedDG

namespace IsLocal
variable {F : GlobalDiagram .bare} (s : IsLocal F)
variable {u v w : Site}

lemma places_two_h (p : BinaryPlacement u v w) {x y i j}
    (a : (s.places.C u).cohomHom x y) (b : (s.places.C v).cohomHom i j) :
    (s.places.binaryOp p).mapCohomology (i := (x, i)) (i' := (y, j)) (Morita.crossProduct a b) =
      s.cylinderAlgebra.send₂ (ordinaryBinary p)
        (p := unphasedDecoratedTangle (unphased u) x) (q := unphasedDecoratedTangle (unphased u) y)
        (u := unphasedDecoratedTangle (unphased v) i) (v := unphasedDecoratedTangle (unphased v) j)
          a b := by
  have k := s.places_two_tag p a b
  erw [← s.binary_cylinderAlgebra] at k
  exact (tag_inj k).trans (s.cylinderAlgebra.binary_pair (ordinaryBinary p)
    (x := unphasedDecoratedTangle (unphased u) x) (x' := unphasedDecoratedTangle (unphased u) y)
    (y := unphasedDecoratedTangle (unphased v) i) (y' := unphasedDecoratedTangle (unphased v) j) a b)

end IsLocal

namespace PhasePair.Reflection
variable {S : PhasePair} (R : S.Reflection)
variable {h : PhaseMode} {s t u : PhasedSite h}

lemma diskAction_unary_cohomology (p : UnaryOp s t) {x y} (a : (R.diskAction.C s).cohomHom x y) :
    (R.diskAction.one p).mapCohomology a = (S.cylinderAlgebra h).send (PhasedTangle.phasedUnary p)
      (x := decoratedTangle x) (y := decoratedTangle y) a :=
  R.diskAction_unary_mapQ p a

lemma diskAction_binary_cohomology (p : BinaryOp s t u) {x y i j}
    (a : (R.diskAction.C s).cohomHom x y) (b : (R.diskAction.C t).cohomHom i j) :
    (R.diskAction.binaryOp p).mapCohomology (i := (x, i)) (i' := (y, j)) (Morita.crossProduct a b) =
      (S.cylinderAlgebra h).send₂ (phasedBinary p)
        (p := decoratedTangle x) (q := decoratedTangle y) (u := decoratedTangle i)
          (v := decoratedTangle j) a b := by
  have k := R.diskAction_binary_tag p a b
  erw [← (S.isLocal h).binary_cylinderAlgebra] at k
  exact (tag_inj k).trans ((S.cylinderAlgebra h).binary_pair (phasedBinary p)
    (x := decoratedTangle x) (x' := decoratedTangle y) (y := decoratedTangle i) (y' := decoratedTangle j) a b)

lemma diskAction_rev_cohomology {x y} (a : (R.diskAction.C s).cohomHom x y) :
    (R.diskAction.rev s).mapCohomology a = (R.cylinderReflection h).map (x := decoratedTangle x)
      (y := decoratedTangle y) a :=
  R.diskAction_rev_mapQ a

lemma drop_h {x y} (a : (R.diskAction.C s).cohomHom x y) :
    (R.drop s).mapCohomology a = (S.phaseForgetful h).map (x := decoratedTangle x)
      (y := decoratedTangle y) a :=
  R.drop_Q a

def cylinderRealization (h : PhaseMode) : PhasedComparison R.diskAction (S.cylinderAlgebra h) where
  toLocal := Morita.CohomologyMap.id _
  bij _ _ := Function.bijective_id
  one _ := rfl
  mul _ _ := rfl
  send := R.diskAction_unary_cohomology
  send₂ := R.diskAction_binary_cohomology

lemma reflects (h : PhaseMode) : (R.cylinderRealization h).Reflects (R.cylinderReflection h) :=
  fun a => R.diskAction_rev_cohomology a

end PhasePair.Reflection

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI.Geometry.Skein.SpatialAlgebra.Calibration

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Skein TangleCategory EnhancedSewing PhasedTangle BallGerm CylinderMovie
  OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable [HasMovieOperations]
variable {K : BallOperations} {k : CylinderModels K}
variable {S : PhasePair} {R : S.Reflection} (n : Calibration k R)
variable {h : PhaseMode} {s t u : PhasedSite h} {x y z : EnhancedSewing.PhasedTangle s}

def evaluateMovie (a : WireMovie K x y) : (R.diskAction.C s).cohomHom x y :=
  (n.forward h).map trivial ((k.skeinPresentation h).movieClass a)

lemma evaluateMovie_honest (x y : EnhancedSewing.PhasedTangle s) :
    BallGerm.RespectsRelations (n.evaluateMovie (x := x) (y := y)) :=
  ((n.forward h).pushEvaluation (k.skeinPresentation h)).respectsRelations trivial

lemma evaluateMovie_gr (a : WireMovie K x y) :
    Morita.Homogeneous (CylinderMovie.degree a) (n.evaluateMovie a) :=
  ((n.forward h).pushEvaluation (k.skeinPresentation h)).gr trivial a

lemma evaluateMovie_idle (x : EnhancedSewing.PhasedTangle s) :
    n.evaluateMovie (idle K (decoratedTangle x)) = (R.diskAction.C s).one x :=
  (congrArg ((n.forward h).map trivial)
    ((k.skeinPresentation h).idle (decoratedTangle x))).trans ((n.forward h).one trivial (decoratedTangle x))

lemma evaluateMovie_splice (a : WireMovie K y z) (b : WireMovie K x y) :
    n.evaluateMovie (splice a b) = n.evaluateMovie a ⋄ n.evaluateMovie b :=
  ((n.forward h).pushEvaluation (k.skeinPresentation h)).splice trivial a b

lemma evaluateMovie_mapWire (f : UnaryOp s t) (a : WireMovie K x y) :
    n.evaluateMovie (mapWire f a) = (R.diskAction.one f).mapCohomology (n.evaluateMovie a) :=
  (((n.forward h).pushEvaluation (k.skeinPresentation h)).placeUnary trivial trivial
      (PhasedTangle.phasedUnary f) a).trans
    (R.diskAction_unary_cohomology f (n.evaluateMovie a)).symm

lemma evaluateMovie_pairWire {i j : EnhancedSewing.PhasedTangle t} (f : BinaryOp s t u)
    (a : WireMovie K x y) (b : WireMovie K i j) :
    n.evaluateMovie (pairWire f a b) = (R.diskAction.binaryOp f).mapCohomology₂ (n.evaluateMovie a)
      (n.evaluateMovie b) :=
  (congrArg ((n.forward h).map trivial) ((k.skeinPresentation h).pair (phasedBinary f) a b)).trans
    (((n.forward h).send₂ trivial trivial trivial (phasedBinary f) _ _).trans
      (R.diskAction_binary_cohomology f (n.evaluateMovie a) (n.evaluateMovie b)).symm)

lemma evaluateMovie_back (a : WireMovie K x y) :
    n.evaluateMovie (reflectWire a) = (R.diskAction.rev s).mapCohomology (n.evaluateMovie a) :=
  (congrArg ((n.forward h).map trivial) (k.mirror a)).trans
    ((n.cylinderReflection _).trans (R.diskAction_rev_cohomology (n.evaluateMovie a)).symm)

variable {F : FilmComposition K} {P : Placements K}

lemma drop_evaluateMovie (c : BareComparison k F P)
    {a : WireMovie K x y} {p : PhasedFilm K x y} (h : RepresentsGerms a.val p.toPhasedDiagram) :
    (R.drop s).mapCohomology (n.evaluateMovie a) = (n.movieImage c s.site).get (mkClass p.film) :=
  (R.drop_h (n.evaluateMovie a)).trans ((n.dim _).symm.trans
    (congrArg ((n.forward .bare).map trivial) (c.read_mkClass_film h).1.symm))

variable [BallRealization] (rr : ReparamRefl K)

include rr in
lemma evaluateMovie_nub {a : WireMovie K x y} {p : PhasedFilm K x y}
    (h : RepresentsGerms a.val p.toPhasedDiagram) :
    n.evaluateMovie a = n.evaluateMovie (representative p) :=
  (representative_respectsRelations rr (n.evaluateMovie_honest x y)).2 a p h

def movieEvaluation : FilmEvaluation K R.diskAction where
  eval p := n.evaluateMovie (representative p)
  degree p := degree_representative p ▸ n.evaluateMovie_gr (representative p)
  respectsRelations x y := (representative_respectsRelations rr (n.evaluateMovie_honest x y)).1
  eval_id _ h := (n.evaluateMovie_nub rr (blooms_id h)).symm.trans (n.evaluateMovie_idle _)
  comp p q _ h :=
    (n.evaluateMovie_nub rr (blooms_splice (blooms_representative p) (blooms_representative q) h)).symm.trans (n.evaluateMovie_splice ..)
  eval_unary f _ _ p _ h :=
    (n.evaluateMovie_nub rr (blooms_mapWire (blooms_representative p) h)).symm.trans (n.evaluateMovie_mapWire f _)

  eval_binary f _ _ _ _ p q _ h :=
    (n.evaluateMovie_nub rr (blooms_pairWire (blooms_representative p) (blooms_representative q) h)).symm.trans (n.evaluateMovie_pairWire f _ _)
  turn p _ h :=
    (n.evaluateMovie_nub rr (blooms_back (blooms_representative p) h)).symm.trans (n.evaluateMovie_back _)

lemma forget_evaluation (c : BareComparison k F P) (p : PhasedFilm K x y) :
    (R.drop s).mapCohomology ((n.movieEvaluation rr).eval p) = (n.movieImage c s.site).get
      (mkClass p.film) :=
  n.drop_evaluateMovie c (blooms_representative p)

def gradedEvaluation : GradedEvaluation (n.movieEvaluation rr) where
  evaluate := n.evaluateMovie
  respectsRelations := n.evaluateMovie_honest
  grading := n.evaluateMovie_gr
  idle := n.evaluateMovie_idle
  splice := n.evaluateMovie_splice
  placeUnary := n.evaluateMovie_mapWire
  pair := n.evaluateMovie_pairWire
  mirror := n.evaluateMovie_back
  via _ _ := n.evaluateMovie_nub rr

lemma evaluate_trace (j : ObjectPath (decoratedTangle x) (decoratedTangle y)) :
    (n.gradedEvaluation rr).evaluate (j.trace K) = ((S.isLocal h).says_pathTransport j).iso.val :=
  ((n.forward h).pushEvaluation (k.skeinPresentation h)).trace trivial j

lemma gradedEvaluation_apply (a : WireMovie K x y) :
    (n.gradedEvaluation rr).evaluate a = (n.forward h).map trivial
      ((k.skeinPresentation h).movieClass a) := rfl

end

end OAI.Geometry.Skein.SpatialAlgebra.Calibration
