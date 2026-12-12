import OAI.Geometry.Skein.SignedDisk.MovieMap.Concatenation
import OAI.Geometry.Skein.SignedDisk.StateIso.Truncation

/-!
The cone evaluation formula gives the comparison of closed states on movie generators.
-/

namespace OAI.Geometry.Skein.SignedDisk.StateIso

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Projection
open Lee Lee.Diagram
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Set Function Filter
open scoped _root_.Topology
open SignedDisk
open OAI.Geometry.Skein.SignedDisk.MovieMap hiding HasBoundaryWords
open ResolutionCube
open _root_.OAI.Geometry.Skein.TangleCategory (Frame support pullFrame)
open OAI.Geometry.Skein (Euclidean)
open FramedFamily (derivAt)
open Manifold.Gluing Manifold.Cutting

variable {A B : OrientedBoundary} {X Y : MovieMap.Tangle A B}

abbrev movieFrame (m : MovieMap.Movie X Y) : TangleCategory.Frame MovieSpace :=
  fun p => planeEquiv.toContinuousLinearMap ∘L m.field p

lemma movieFrame_mem (m : MovieMap.Movie X Y) (p) :
    p ∈ TangleCategory.support (movieFrame m) ↔ p ∈ MovieMap.support m.field := by
  apply not_congr
  constructor
  · intro e
    exact ContinuousLinearMap.ext fun v =>
      planeEquiv.injective ((DFunLike.congr_fun e v).trans (map_zero _).symm)
  · intro e
    rw [movieFrame, e]
    exact ContinuousLinearMap.comp_zero _

lemma movieFrame_wall (m : MovieMap.Movie X Y) : wall (movieFrame m) = m.wall :=
  congrArg₂ FramedSurface.mk (Set.ext (movieFrame_mem m))
    (funext fun _ => ContinuousLinearMap.ext fun _ => planeEquiv.symm_apply_apply _)

def SmallScale (c : OpenUnit) := c.val ≤ 1/2

lemma smallScale_eventually : ∀ᶠ c in atBot, SmallScale c := eventually_le_atBot half

def timeScaleSlot (c : OpenUnit) (h : SmallScale c) : Subinterval :=
  ⟨⟨c.val/4, c.val, div_pos c.prop.1 (by norm_num)⟩,
    by simp only [Scale.lo,Scale.atX]; linarith [c.prop.1],
    by simp only [Scale.hi,Scale.atX]; linarith [show c.val ≤ 1/2 from h]⟩

lemma timeScaleSlot_eq (c) (h : SmallScale c) (t) :
    (timeScaleSlot c h).atX t = timeScale c t := add_comm _ _

def zoomSlot (c : OpenUnit) : Subinterval :=
  ⟨⟨c.val, 0, c.prop.1⟩,
    by simp only [Scale.lo,Scale.atX]; linarith [c.prop.2],
    by simp only [Scale.hi,Scale.atX]; linarith [c.prop.2]⟩

lemma zoomSlot_eq (c) (x) :
    (zoomSlot c).atX x = c.val * x := zero_add _

def spatialScale (c : OpenUnit) : PlanarRescaling := ⟨(zoomSlot c).toScale, (zoomSlot c).toScale⟩

lemma spatialScale_eq (c) (q) : (spatialScale c).atQ q = c.val • q :=
  Prod.ext (zoomSlot_eq c _) (zoomSlot_eq c _)

abbrev rescaled (m : MovieMap.Movie X Y) (c) (h : SmallScale c) :=
  ((m.place (spatialScale c)).fit (zoomSlot c)).time (timeScaleSlot c h)

lemma movieFrame_rescaled (m : MovieMap.Movie X Y) (c) (h : SmallScale c) :
    pullFrame MovieSpace (reparametrize c) (movieFrame (rescaled m c h)) = movieFrame m := by
  funext ⟨t, x, q⟩
  have e : reparametrize c (t, x, q) =
      ((timeScaleSlot c h).atX t, (zoomSlot c).atX x, (spatialScale c).atQ q) := by
    rw [timeScaleSlot_eq, zoomSlot_eq, spatialScale_eq]
    rfl
  rw [FramedFamily.pullFrame_eq, e, reparametrize_jet]
  refine ContinuousLinearMap.ext ?_
  rintro ⟨a, b, d, f⟩
  change planeEquiv (m.field
    ((timeScaleSlot c h).read ((timeScaleSlot c h).atX t), (zoomSlot c).read ((zoomSlot c).atX x),
      (spatialScale c).read ((spatialScale c).atQ q))
    ((c.val/4)⁻¹*((c.val/4)*a), c.val⁻¹*(c.val*b), c.val⁻¹*(c.val*d), c.val⁻¹*(c.val*f))) =
      planeEquiv (m.field (t, x, q) (a, b, d, f))
  rw [Scale.read_at, Scale.read_at, PlanarRescaling.read_at,
    inv_mul_cancel_left₀ (div_ne_zero c.prop.1.ne' (by norm_num)),
    inv_mul_cancel_left₀ c.prop.1.ne', inv_mul_cancel_left₀ c.prop.1.ne',
    inv_mul_cancel_left₀ c.prop.1.ne']

lemma inner_trim (m : MovieMap.Movie X Y) (s : Subinterval) :
    ∃ a b, s.lo < a ∧ b < s.hi ∧ CollaredAt (m.time s) ⟨a, b, -1, 1⟩ := by
  obtain ⟨d, k, B, T⟩ := m.movieFamily.productEnds
  obtain ⟨d', l, r⟩ := exists_between (max_lt k zero_lt_one)
  obtain ⟨i, p⟩ := max_lt_iff.mp l
  refine ⟨_, _, s.mono (neg_lt_neg r), s.mono r,
    s.mono (show -d' < d' by linarith), m.collaredAt.wide, ?_, ?_,
    (m.time s).collaredAt.west, (m.time s).collaredAt.east⟩
  · intro t h
    apply s.send_holds
    rw [← m.bottom]
    exact B 0 _ (((s.mono.le_iff_le).mp ((s.at_read t).le.trans h)).trans_lt (neg_lt_neg i))
  · intro t h
    apply s.send_holds
    rw [← m.top_eq]
    exact T 0 _ (i.trans_le (s.mono.le_iff_le.mp (h.trans (s.at_read t).ge)))

lemma rescaled_trim (m : MovieMap.Movie X Y) (c) (h : SmallScale c) :
    ∃ a b, timeScale c (-1) < a ∧ b < timeScale c 1 ∧ CollaredAt (rescaled m c h) ⟨a, b, -1,
        1⟩ := by
  rw [← timeScaleSlot_eq c h, ← timeScaleSlot_eq c h]
  exact inner_trim _ (timeScaleSlot c h)

variable {F : Sectors} {D : WordModel F} {x y : Word A B}
variable {j : CubeHom D x y}
variable {s : Box} {W Z : FramedSurface}

lemma leaf_sync (t : ℝ) (e : ∀ v, W.AgreeAt Z (t, v)) : W.slice t = Z.slice t :=
  congrArg₂ FramedCurve.mk (Set.ext fun v => (e v).1)
    (funext fun v => congrArg (· ∘L _) (e v).2)

lemma agrees (p : RepresentsLocalMap D Z s j) (reg : RegularBox W s)
    (e : ∀ y : SpaceTime, y.1 ∈ times s → W.AgreeAt Z y) :
    RepresentsLocalMap D W s j := by
  have g : area W s = area Z s :=
    Set.ext fun y => and_congr (and_congr_right (fun t => (e y t).1)) Iff.rfl
  refine p.unframed reg ⟨g.subset, ?_⟩ g
  rintro y ⟨⟨t, _⟩, _⟩
  exact ⟨.id, by rw [LinearMap.det_id]; exact zero_lt_one,
    DFunLike.congr_fun (e y t).2.symm⟩

lemma part_sharp (h : ValidDiagram W s) {a b : ℝ}
    (l : s.a ≤ a) (r : b ≤ s.b) (g : a < b)
    (e : ∀ t ∈ Icc a b, (W.slice t).generic) :
    ValidDiagram W ⟨a, b, s.l, s.r⟩ ∧ AllSharp W ⟨a, b, s.l, s.r⟩ := by
  have i := Icc_subset_Icc l r
  have m := h.regularFamily
  exact ⟨⟨g, m.width_pos,
    fun _ j => m.regularAt _ (i j),
    fun _ j => m.left _ (i j),
    fun _ j => m.right _ (i j),
    fun _ _ => e _ (left_mem_Icc.mpr g.le) _,
    fun _ _ => e _ (right_mem_Icc.mpr g.le) _⟩,
    fun _ j _ _ => e _ j _⟩

lemma extend_timeWindow (h : ValidDiagram W s) {a b : ℝ}
    (l : s.a < a) (r : b < s.b)
    (p : RepresentsLocalMap D W ⟨a, b, s.l, s.r⟩ j)
    (e : ∀ t, t ∉ Ioo a b → (W.slice t).generic) :
    RepresentsLocalMap D W s j := by
  have g : a < b := p.picture.regularFamily.time_lt
  obtain ⟨k, k'⟩ := part_sharp h le_rfl (g.trans r).le l
    (fun t i => e t (fun m => m.1.not_ge i.2))
  obtain ⟨u, u'⟩ := part_sharp h (l.trans g).le le_rfl r
    (fun t i => e t (fun m => m.2.not_ge i.1))
  exact (p.extend_backward k k').extend_forward u u'

structure CoversTimeWindow (c : OpenUnit) (s : Box) : Prop where
  lo : s.a ≤ timeScale c (-1)
  hi : timeScale c 1 ≤ s.b
  left : s.l ≤ -1
  right : 1 ≤ s.r

lemma coversTimeWindow_eventually (c : OpenUnit) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ b in atTop, ∀ᶠ r in atTop, CoversTimeWindow c ⟨a, b, -r, r⟩ := by
  have v : 0 < timeScale c (-1) := by unfold timeScale; linarith [c.prop.1]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_le_nhds v)] with _ l
  filter_upwards [eventually_ge_atTop (timeScale c 1)] with _ u
  exact (eventually_ge_atTop (1 : ℝ)).mono fun _ e => ⟨l, u, neg_le_neg e, e⟩

variable {c : OpenUnit}

lemma represents_on_timeWindow (p : ValidDiagram W s) (h : CoversTimeWindow c s)
    (m : MovieMap.Movie X Y) (pr : RepresentsMap D m j)
    (tiny : SmallScale c)
    (e : ∀ y : SpaceTime, y.1 ∈ timeWindow c → W.AgreeAt (rescaled m c tiny).wall y)
    (outer : ∀ t, t ∉ timeWindow c → (W.slice t).generic) :
    RepresentsLocalMap D W s j := by
  have q : RepresentsMap D (rescaled m c tiny) j := ((pr.place _).fit _).time _
  obtain ⟨a, b, l, r, g⟩ := rescaled_trim m c tiny
  have i : Inside ⟨a, b, s.l, s.r⟩ s :=
    Inside.mk' (h.lo.trans l.le) (r.le.trans h.hi) le_rfl le_rfl
  apply extend_timeWindow p (h.lo.trans_lt l) (r.trans_le h.hi)
  · exact agrees (q.within g (Inside.mk' le_rfl le_rfl h.left h.right))
      ((regularBox p).part i)
      (fun y t => e y ⟨l.trans_le t.1, t.2.trans_lt r⟩)
  intro t z
  by_cases k : t ∈ timeWindow c
  · rw [leaf_sync t (fun v => e (t, v) k)]
    exact (g.regularWithEnds q.bot.sharp q.top.sharp).good _ z
  · exact outer t k

attribute [local irreducible] unscaledCoords base timeDiffeo cylinderToEuclidean cylinderToBall
  scaledDiffeo

lemma wall_copy {S T : TangleCategory.Frame MovieSpace} (p : SpaceTime) (e : S p = T p) :
    (wall S).AgreeAt (wall T) p :=
  ⟨(congrArg (· ≠ 0) e).to_iff, congrArg (planeEquiv.symm.toContinuousLinearMap ∘L ·) e⟩

variable {a b : ClosedTangle} {r : OpenUnit} {w : TangleCategory.Frame SmoothCylinder}

theorem movie_formula {d : Clear a b}
    (k : ContainsMovie d w) (n : SupportedInside r w)
    (m : MovieMap.Movie X Y) (shows : ExtendsMovie d (movieFrame m)) (pr : RepresentsMap D m j)
    (tiny : SmallScale c) (h : CoversTimeWindow c s)
    (p : ValidDiagram (wall (transportedFrame r c w)) s) :
    RepresentsLocalMap D (wall (transportedFrame r c w)) s j := by
  refine represents_on_timeWindow p h m pr tiny (fun y i => ?_) (fun _ => k.off c n)
  rw [← movieFrame_wall]
  exact wall_copy _ (k.matches c n shows (movieFrame_rescaled m c tiny) y i)

end

end OAI.Geometry.Skein.SignedDisk.StateIso

namespace OAI.Geometry.Skein.SignedDisk.StateIso

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Projection
open Lee Lee.Diagram
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Set Function Filter
open scoped _root_.Topology
open SignedDisk
open OAI.Geometry.Skein.SignedDisk.MovieMap hiding HasBoundaryWords
open ResolutionCube
open _root_.OAI.Geometry.Skein.TangleCategory
open OAI.Geometry.Skein (Euclidean)
open FramedFamily (derivAt)
open Manifold.Gluing Manifold.Cutting

open Lee.Khovanov.ClosedTangles (ClosedWord emptyBoundary emptyWord)

attribute [local irreducible] unscaledCoords base timeDiffeo cylinderToEuclidean cylinderToBall
  scaledDiffeo
attribute [local instance] filter_neBot

variable {F : Sectors} {D : WordModel F} {M : SignedDisk.MovieEvaluation D}
variable {x y : Khovanov.ClosedTangles.ClosedWord} {a b : ClosedTangle} {rc : Scales}
variable {g : Bidegree}

abbrev diagramWord (u : GenericLink) : Khovanov.ClosedTangles.ClosedWord :=
  (ConeMovie.normalizedDiagram u).u.realization.word

structure DiagramChoice (a : ClosedTangle) (x : Khovanov.ClosedTangles.ClosedWord) where
  shot : GenericLink
  presentsLink : PresentsLink a shot
  word_eq : diagramWord shot = x

variable (signedBallEval : TangleCategory.BallEvaluation Khovanov.SignedOperations.ballOperations)
  (T : HomologyComparison M)

def toBallLabel (α : DiagramChoice a x) (rc : Scales) (k : SupportBound a rc.1) :
    State a ≃ₗ[ℂ] TangleCategory.GradedLabel Khovanov.SignedOperations.ballOperations
      (ConeMovie.boundaryLink α.shot) :=
  (α.presentsLink.spans rc.1 rc.2 k).skeinEquiv.trans (signedBallEval.read _)

def reindexStates (e : x = y) : D.State x ≃ₗ[ℂ] D.State y :=
  e ▸ LinearEquiv.refl ℂ (D.State x)

def labelToCube (α : DiagramChoice a x) :
    TangleCategory.GradedLabel Khovanov.SignedOperations.ballOperations
      (ConeMovie.boundaryLink α.shot) ≃ₗ[ℂ] D.State x :=
  (T.labelEquiv (ConeMovie.normalizedDiagram α.shot).u).symm.trans (reindexStates α.word_eq)

def cubeStateOfLabel (α : DiagramChoice a x) (l : GradedLabels α.shot g) : D.State x :=
  labelToCube T α (DirectSum.of _ g l)

def evaluation (α : DiagramChoice a x) (rc : Scales) (k : SupportBound a rc.1) :
    State a ≃ₗ[ℂ] D.State x :=
  (toBallLabel signedBallEval α rc k).trans (labelToCube T α)

lemma cubeStateOfLabel_emptySlot (α : DiagramChoice a x) (l : GradedLabels α.shot g) :
    (arg l).labeledWord T = ⟨x, cubeStateOfLabel T α l⟩ := by
  obtain ⟨_, _, rfl⟩ := α
  rfl

lemma cubeStateOfLabel_fold (α : DiagramChoice a x) (l : GradedLabels α.shot g) :
    ConeMovie.fold T [arg l] = ⟨x, cubeStateOfLabel T α l⟩ :=
  (ConeMovie.stack_unit T _).trans (cubeStateOfLabel_emptySlot ..)

lemma movieClass_represents {s} (f : Film s x y) :
    RepresentsLocalMap D f.w s (M.eval f) :=
  ⟨_, (M.graded f).representative, M.represents f _⟩

abbrev specializedMap (D : WordModel F) (j : CubeHom D x y) :
    F.simple.cohomology (D.reduced x) (D.reduced y) :=
  Morita.BundledCategory.StrictFunctor.mapCohomology (F.reduce ..) j

lemma specializedMap_one :
    specializedMap D ((F.formal.port Khovanov.ClosedTangles.emptyBoundary
          Khovanov.ClosedTangles.emptyBoundary).one (D.cube x)) =
    F.simple.one (D.reduced x) :=
  (Morita.toQuasiFunctor_cohomology (F.reduce (boundaryList Khovanov.ClosedTangles.emptyBoundary)
        (boundaryList Khovanov.ClosedTangles.emptyBoundary)) _ _ _).symm.trans
    ((Morita.toQuasiFunctor _).mapCohomology_one _)

lemma drawing_value (β : DiagramChoice b y) (rc : Scales) (k : SupportBound b rc.1)
    {s : State b} {args : List ConeMovie.PortLabel} {test}
    (p : HasDrawing β.shot rc s args test)
    (q : D.State x) (g : ConeMovie.fold T args = ⟨x, q⟩)
    (j : CubeHom D x y)
    (calcPrice : ∀ w, test w → SupportedInside rc.1 w → ∀ (t : Box), CoversTimeWindow rc.2 t →
      ∀ f : Film t x y, f.w = wall (transportedFrame rc.1 rc.2 w) → RepresentsLocalMap D f.w t j) :
    evaluation signedBallEval T β rc k s = specializedMap D j ⋄ q := by
  rcases β with ⟨u, h, rfl⟩
  obtain ⟨t, rfl, m, snap⟩ := p
  let z := h.spans rc.1 rc.2 k (K := Khovanov.SignedOperations.ballOperations)
  let check := z.onGenerators t
  obtain ⟨d, wit⟩ := check.prop
  obtain ⟨rug, line, labels⟩ := snap.captures d wit
  have cut := ConeMovie.formula T d (ConeMovie.normalizedDiagram u) args ⟨x, q⟩ line labels g
  obtain ⟨_, c, k₁⟩ := (cut.and (coversTimeWindow_eventually rc.2)).exists
  obtain ⟨_, c, k₁⟩ := (c.and k₁).exists
  obtain ⟨_, ⟨f, w, _, _, _, e⟩, i⟩ := (c.and k₁).exists
  have v : M.eval f = j := (movieClass_represents _).unique
    (calcPrice _ m snap.narrow _ i _ (w.trans rug))
  change (T.labelEquiv (ConeMovie.normalizedDiagram u).u).symm
    (signedBallEval.read _ (z.skeinEquiv (mkClass t))) = _
  rw [z.skeinEquiv_mkClass]
  rw [signedBallEval.eval_class d (b := check) wit, e,
    LinearEquiv.symm_apply_apply]
  change specializedMap D (M.eval f) ⋄ q = _
  rw [v]

lemma allSlicesSharp_value (α : DiagramChoice a x) (rc : Scales) (k : SupportBound a rc.1)
    {s : State a} {args : List ConeMovie.PortLabel}
    (p : HasDrawing α.shot rc s args AllSlicesSharp)
    (q : D.State x) (g : ConeMovie.fold T args = ⟨x, q⟩) :
    evaluation signedBallEval T α rc k s = q := by
  have v := drawing_value signedBallEval T α rc k p q g
    ((F.formal.port Khovanov.ClosedTangles.emptyBoundary Khovanov.ClosedTangles.emptyBoundary).one (D.cube x)) (fun w br n _ _ f e =>
      RepresentsLocalMap.identity (sharp_id f.picture
        (by
          rw [e]
          exact fun _ _ _ _ => br.transportedFrame _ n _ _)
        f.shape.south))
  rw [v, specializedMap_one, Morita.id_cohomComp]

def AgreesOnGenerators (α : DiagramChoice a x) (p : State a ≃ₗ[ℂ] D.State x) :=
  ∀ {g} (l : GradedLabels α.shot g), p (labelState α.presentsLink l) = cubeStateOfLabel T α l

lemma AgreesOnGenerators.induct {α : DiagramChoice a x} {p : State a ≃ₗ[ℂ] D.State x}
    (h : AgreesOnGenerators T α p)
    {P : State a → Prop} (zero : P 0)
    (add : ∀ s t, P s → P t → P (s+t))
    (spark : ∀ {g} (l : GradedLabels α.shot g), P (labelState α.presentsLink l))
    (s : State a) : P s := by
  obtain ⟨y, rfl⟩ := p.symm.surjective s
  obtain ⟨z, rfl⟩ := (labelToCube T α).surjective y
  induction z using DirectSum.induction_on with
  | zero => rwa [map_zero,map_zero]
  | add _ _ i k => rw [map_add,map_add]; exact add _ _ i k
  | of g l =>
    change P (p.symm (cubeStateOfLabel T α l))
    rw [← h l, LinearEquiv.symm_apply_apply]
    exact spark l

variable (c : FilmComposition Khovanov.SignedOperations.ballOperations)

lemma AgreesOnGenerators.unique {α : DiagramChoice a x} {p q : State a ≃ₗ[ℂ] D.State x}
    (h : AgreesOnGenerators T α p) (k : AgreesOnGenerators T α q) :
    p = q := by
  apply LinearEquiv.ext
  refine h.induct T (by simp) ?_ ?_
  · intro s t i j
    rw [map_add, map_add, i, j]
  · intro g l
    exact (h l).trans (k l).symm

include c in
lemma agreesOnGenerators_evaluation (α : DiagramChoice a x) :
    ∀ᶠ rc in scaleFilter, ∃ k, AgreesOnGenerators T α (evaluation signedBallEval T α rc k) := by
  filter_upwards [portTime_drawing c α.presentsLink, above (supportBound a)] with rc p k
  exact ⟨k, fun l => allSlicesSharp_value signedBallEval T α rc k (p l) _ (cubeStateOfLabel_fold T α l)⟩

include signedBallEval c in
lemma exists_agreesOnGenerators (α : DiagramChoice a x) : ∃ p, AgreesOnGenerators T α p := by
  obtain ⟨_, _, h⟩ := (agreesOnGenerators_evaluation signedBallEval T c α).exists
  exact ⟨_, h⟩

def stateEquiv (α : DiagramChoice a x) : State a ≃ₗ[ℂ] D.State x :=
  (exists_agreesOnGenerators signedBallEval T c α).choose

lemma stateEquiv_agreesOnGenerators (α : DiagramChoice a x) :
    AgreesOnGenerators T α (stateEquiv signedBallEval T c α) :=
  (exists_agreesOnGenerators signedBallEval T c α).choose_spec

lemma equiv_on_label (α : DiagramChoice a x) : ∀ᶠ rc in scaleFilter,
    ∃ k, stateEquiv signedBallEval T c α = evaluation signedBallEval T α rc k := by
  filter_upwards [agreesOnGenerators_evaluation signedBallEval T c α] with _ h
  exact h.imp (fun _ => AgreesOnGenerators.unique T (stateEquiv_agreesOnGenerators signedBallEval T c α))

lemma stateEquiv_unit (α : DiagramChoice StateIso.emptyTangle Khovanov.ClosedTangles.emptyWord) :
    stateEquiv signedBallEval T c α (c.id StateIso.emptyTangle) = F.simple.one _ := by
  obtain ⟨rc, ⟨k, e⟩, p⟩ := ((equiv_on_label signedBallEval T c α).and (unit_drawing c α.presentsLink)).exists
  rw [e]
  exact allSlicesSharp_value signedBallEval T α rc k p _ rfl

lemma stateEquiv_clear (α : DiagramChoice a x) (β : DiagramChoice b y)
    (d : Clear a b)
    {X Y : MovieMap.Tangle Khovanov.ClosedTangles.emptyBoundary
        Khovanov.ClosedTangles.emptyBoundary} (m : MovieMap.Movie X Y)
      (shows : ExtendsMovie d (movieFrame m))
    (j : CubeHom D x y) (pr : RepresentsMap D m j)
    (s : State a) :
    stateEquiv signedBallEval T c β (c.comp (mkClass d.val) s) =
      specializedMap D j ⋄ stateEquiv signedBallEval T c α s := by
  revert s
  refine AgreesOnGenerators.induct T (stateEquiv_agreesOnGenerators signedBallEval T c α) ?_ ?_ ?_
  · simp
  · intro _ _ i k
    rw [map_add, map_add, i, k, map_add, map_add]
  intro g l
  have v := movie_drawing c α.presentsLink β.presentsLink d l
  obtain ⟨rc, ⟨k, e⟩, t, p⟩ :=
    ((equiv_on_label signedBallEval T c β).and ((below smallScale_eventually).and v)).exists
  rw [stateEquiv_agreesOnGenerators signedBallEval T c α l, e]
  refine drawing_value signedBallEval T β rc k p _ (cubeStateOfLabel_fold T α l) j ?_
  intro w h n u sp f eq
  rw [eq]
  exact movie_formula h n m shows pr t sp (eq ▸ f.picture)

lemma stateEquiv_stacked (z : Placements Khovanov.SignedOperations.ballOperations)
    (α : DiagramChoice a x) (β : DiagramChoice b y)
    (δ : DiagramChoice (stacked z a b) (x.cat y))
    (s : State a) (t : State b) :
    stateEquiv signedBallEval T c δ (stackStates c z s t) =
      tensorState T.link (stateEquiv signedBallEval T c α s) (stateEquiv signedBallEval T c β t) := by
  unfold stackStates tensorState Morita.BundledCategory.StrictFunctor.mapCohomology₂
  revert s
  refine AgreesOnGenerators.induct T (stateEquiv_agreesOnGenerators signedBallEval T c α) ?_ ?_ ?_
  · simp
  · intro _ _ i k
    simp only [map_add, LinearMap.add_apply, i, k]
  intro g l
  revert t
  refine AgreesOnGenerators.induct T (stateEquiv_agreesOnGenerators signedBallEval T c β) ?_ ?_ ?_
  · simp
  · intro _ _ i k
    simp only [map_add, LinearMap.add_apply, i, k]
  intro h r
  have v := stacked_drawing c z α.presentsLink β.presentsLink δ.presentsLink l r
  obtain ⟨rc, ⟨k, e⟩, p⟩ := ((equiv_on_label signedBallEval T c δ).and v).exists
  rw [stateEquiv_agreesOnGenerators signedBallEval T c α l, stateEquiv_agreesOnGenerators signedBallEval T c β r, e]
  exact allSlicesSharp_value signedBallEval T δ rc k p _
    (congrArg₂ (ConeMovie.LabeledWord.stack T) (cubeStateOfLabel_emptySlot T α l) (cubeStateOfLabel_fold T β r))

lemma labelToCube_grade (α : DiagramChoice a x) (g : Degree) (s) :
    Morita.Homogeneous (g + (0, α.shot.curve.framingNumber)) (labelToCube T α s) ↔
      s ∈ LinearMap.range (DirectSum.lof ℂ _ _ g) := by
  obtain ⟨u, _, rfl⟩ := α
  let pane := (ConeMovie.normalizedDiagram u).u
  refine (ConeMovie.graded T pane _ ((T.labelEquiv pane).symm s)).symm.trans ?_
  rw [LinearEquiv.apply_symm_apply]
  rfl

def GradedEvaluation :=
  ∀ {L} (s : ballFillings Khovanov.SignedOperations.ballOperations L),
    signedBallEval.read L (mkClass s) ∈ LinearMap.range (DirectSum.lof ℂ _ _ s.val.degree)

lemma state_degree (s : StateDrawing a) : TangleCategory.degree s = s.val.degree := by
  have e : StateIso.emptyBoundary.p.w = 0 := by
    funext v
    simp [FramedPoints.w, StateIso.emptyBoundary, BoundarySite, spanSite, FramedPoints.ends,
      OrderedConfig.nil, emptyConfig, FramedPoints.empty]
  have n : TangleCategory.support StateIso.emptyBoundary.p.w = ∅ := by rw [e]; ext; simp [TangleCategory.support]
  unfold TangleCategory.degree
  rw [n, Set.ncard_empty]
  simp

lemma toBallLabel_post (h : GradedEvaluation signedBallEval) (α : DiagramChoice a x) (k : SupportBound a rc.1)
    (s : StateDrawing a) :
    toBallLabel signedBallEval α rc k (mkClass s) ∈ LinearMap.range (DirectSum.lof ℂ _ _
        (TangleCategory.degree s)) := by
  rw [state_degree, toBallLabel, LinearEquiv.trans_apply,
      OrientedDiffeo.RespectsRelations.skeinEquiv_mkClass]
  have d := h ((α.presentsLink.spans rc.1 rc.2 k).onGenerators s)
  rw [OrientedDiffeo.RespectsRelations.onGenerators_val,
      OrientedDiffeo.pushforwardDrawing_degree] at d
  exact d

lemma stateEquiv_shiftedGrade (h : GradedEvaluation signedBallEval) (α : DiagramChoice a x) (g : Degree)
    (s : State a) :
    Homogeneous g s ↔ Morita.Homogeneous (g + (0, α.shot.curve.framingNumber))
      (stateEquiv signedBallEval T c α s) := by
  obtain ⟨rc, k, e⟩ := (equiv_on_label signedBallEval T c α).exists
  rw [e, evaluation, LinearEquiv.trans_apply, labelToCube_grade]
  constructor
  · rw [Homogeneous]
    let R :=
      LinearMap.range (DirectSum.lof ℂ _ (Khovanov.SignedOperations.ballOperations.Label
            (ConeMovie.boundaryLink α.shot)) g)
    change _ → s ∈ R.comap (toBallLabel signedBallEval α rc k).toLinearMap
    apply Submodule.span_le.mpr
    rintro _ ⟨d, rfl, rfl⟩
    exact toBallLabel_post signedBallEval h α k d
  · rintro ⟨l, el⟩
    have es : labelState α.presentsLink l = s := by
      apply (stateEquiv signedBallEval T c α).injective
      rw [stateEquiv_agreesOnGenerators signedBallEval T c α l, e, evaluation, LinearEquiv.trans_apply, ← el]
      rfl
    by_cases eg : TangleCategory.degree (labelMovie α.presentsLink l) = g
    · exact (congrArg₂ Homogeneous eg es).mp (homogeneous_mkClass (labelMovie α.presentsLink l))
    obtain ⟨y, ey⟩ := toBallLabel_post signedBallEval h α k (labelMovie α.presentsLink l)
    have rel := ey.trans ((congrArg (toBallLabel signedBallEval α rc k) es).trans el.symm)
    have v := congrArg (DirectSum.component ℂ _ _ g) rel
    rw [DirectSum.component.of, DirectSum.component.of, dite_eq_right eg, dite_eq_left rfl] at v
    have ez : s = 0 := by
      apply (toBallLabel signedBallEval α rc k).injective
      rw [map_zero, ← el, ← show 0 = l from v, map_zero]
    rw [ez]
    exact Submodule.zero_mem _

end

end OAI.Geometry.Skein.SignedDisk.StateIso
