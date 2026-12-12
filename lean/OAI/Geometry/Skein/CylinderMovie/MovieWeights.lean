import OAI.Geometry.Skein.BallGerm.GradedQuotient
import OAI.Geometry.Skein.CylinderMovie.PlacementNaturality
import OAI.Geometry.Skein.CylinderMovie.TangleEnds
import OAI.Geometry.Skein.CylinderMovie.TraceSquares

/-!
Relative weights satisfy formulas for splicing, placement and reflection. The unphased presentation
agrees with marked evaluation.
-/

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm

variable {h : PhaseMode} {K : BallOperations}
variable {M N T : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
  {d : Background h T}
variable {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X} {t : Set Q.X}
variable {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}
variable {x y z w : DecoratedTangle b}

open EulerShift

lemma Movie.tangleEnds (a : Movie K x y) : TangleEnds x.tangle y.tangle a.val.w :=
  ⟨a.endCondition.initialSlice.mono fun _ h q => congrArg Fiber.frame (h q),
   a.endCondition.finalSlice.mono fun _ h q => congrArg Fiber.frame (h q),
   a.endCondition.off.mono fun _ h q => congrArg Fiber.frame (h q)⟩

lemma Movie.surfaceMovie_of (a : Movie K x y)
    {p : TangleCategory.Filling K (interval M.inside)} (i : Realizes a.val p) :
    p ∈ Films K x.tangle y.tangle :=
  (surfaceMovie_iff _).mpr ⟨i.closed a.admissible, by rw [i.frame]; exact a.tangleEnds⟩

lemma Movie.surfaceMovie_exists (a : Movie K x y) :
    ∃ p : Films K x.tangle y.tangle, Realizes a.val p.val :=
  let ⟨p, i⟩ := admissible_realize a.admissible
  ⟨⟨p, a.surfaceMovie_of i⟩, i⟩

lemma Movie.surfaceMovie_degree (a : Movie K x y)
    (p : Films K x.tangle y.tangle) (i : Realizes a.val p.val) :
    TangleCategory.degree p = CylinderMovie.degree a := by rw [CylinderMovie.degree,i.degree]; rfl

lemma movie_ready (a : Movie K x y) :
    Topology.AlexanderSpanier.FiniteCohomology (TangleCategory.support a.val.w) :=
  let ⟨p, i⟩ := a.surfaceMovie_exists
  i.admissibleSupport_iff.mpr (ExoticSphere.SurfaceDegree.film_finiteCohomology p)

variable [HasMovieOperations]

lemma degree_idle (K : BallOperations) (x : DecoratedTangle b) :
    CylinderMovie.degree (idle K x) = 0 := by
  obtain ⟨p, i⟩ := (idle K x).surfaceMovie_exists
  rw [← Movie.surfaceMovie_degree _ p i]
  exact ExoticSphere.SurfaceDegree.degree_product ⟨List.map_eq_nil_iff.mp i.labeledGerms, i.frame⟩

omit [HasMovieOperations] in
lemma degree_delta
    {a : Movie K x y} {a' : Movie K z w}
    {p q r s : DecoratedTangle c} {v : Movie K p q} {v' : Movie K r s}
    {f : Manifold.Collars.OrientedEmbedding (CylinderMovie.cylinder M) (CylinderMovie.cylinder N)}
      {g} {l r}
    (i : Placed f.f g l r a.val v.val) (j : Placed f.f g l r a'.val v'.val)
    (out : EqOn v.val.field v'.val.field (range f.f)ᶜ)
    {C : Set (CylinderMovie.cylinder N).X} (hC : IsClosed C) (ic : C ⊆ range f.f)
    (eq : EqOn a.val.field a'.val.field (f.f ⁻¹' Cᶜ)) :
    CylinderMovie.degree v - CylinderMovie.degree v' = CylinderMovie.degree a -
      CylinderMovie.degree a' := by
  rw [CylinderMovie.degree, CylinderMovie.degree, CylinderMovie.degree, CylinderMovie.degree,
      add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
  exact (framePlacement_delta i.framePlacement j.framePlacement (movie_ready a) (movie_ready a')
    v.admissible.lc v'.admissible.lc (movie_ready v) hC ic
    (framePlacement_agree_off i.framePlacement j.framePlacement (fun _ hx => congrArg Fiber.frame (out hx))
      fun _ hx => congrArg Fiber.frame (eq hx))).2

lemma placeUnary_placed (F : Unary b c) (a : Movie K x y) :
    Placed (OperationPath.constant F).slot.f (F.gauges () ∘ Prod.fst) [] [] a.val
      (placeUnary F a).val :=
  ⟨(placeUnary_spec ..).field, by
    rw [(placeUnary_spec ..).pins, List.append_nil, List.nil_append]; rfl⟩

lemma degree_placeUnary (F : Unary b c) (a : Movie K x y) :
    CylinderMovie.degree (placeUnary F a) = CylinderMovie.degree a := by
  suffices CylinderMovie.degree (placeUnary F a) - CylinderMovie.degree (placeUnary F (idle K x)) =
      CylinderMovie.degree a - CylinderMovie.degree (idle K x) by
    simpa only [placeUnary_idle, degree_idle, sub_zero] using this
  obtain ⟨D, kd, e⟩ := mem_cocompact.mp a.endCondition.off
  refine degree_delta (placeUnary_placed ..) (placeUnary_placed ..) ?_
    (((kd.image (F.placements ()).embedding.continuous).isClosed).preimage continuous_fst)
    ?_ ?_
  · rintro ⟨z, t⟩ hz
    have hn : z ∉ range (F.placements ()).f := by rintro ⟨v,rfl⟩; exact hz ⟨(v,t),rfl⟩
    exact ((placeUnary_spec ..).out x hn).trans ((placeUnary_spec ..).out x hn).symm
  · rintro ⟨z, t⟩ hz
    change z ∈ (F.placements ()).f '' D at hz
    obtain ⟨v, _, rfl⟩ := hz
    exact ⟨(v, t), rfl⟩
  · rintro ⟨z, t⟩ hz
    exact e (fun h => hz ⟨z, h, rfl⟩) t

omit [HasMovieOperations] in
lemma Isotopic.degree [IsotopyAndCompression] {a b : Movie K x y} (h : Isotopic a b) :
    CylinderMovie.degree a = CylinderMovie.degree b := by
  rw [CylinderMovie.degree, CylinderMovie.degree, Motion.degree h]

lemma degree_splice [IsotopyAndCompression] (a : Movie K y z) (g : Movie K x y) :
    CylinderMovie.degree (splice a g) = CylinderMovie.degree a + CylinderMovie.degree g := by
  rw [← sub_eq_iff_eq_add, ← (idle_splice g).degree]
  conv => rhs; rw [← sub_zero (CylinderMovie.degree a), ← degree_idle K y]
  obtain ⟨u, hu⟩ := eventually_startFilter.mp a.endCondition.initialSlice
  refine degree_delta (splice_spec a g).box.placedL
    (splice_spec ..).box.placedL ((splice_spec ..).box.offL (splice_spec ..).box)
    (C := {z | upper u ≤ z.2}) (isClosed_le continuous_const continuous_snd) ?_ ?_
  · rintro ⟨q, t⟩ h
    obtain ⟨t, rfl⟩ := via_upper (s := t) ((half_after _).trans_le h)
    exact ⟨(q, t), rfl⟩
  · rintro ⟨q, t⟩ h
    exact hu t (upper_mono.lt_iff_lt.mp (lt_of_not_ge h)) _

lemma degree_pair [IsotopyAndCompression] (F : Insertion e c)
    {p q : DecoratedTangle (e false)} {u v : DecoratedTangle (e true)} (a : Movie K p q)
      (g : Movie K u v) :
    CylinderMovie.degree (placeBinary F a g) = CylinderMovie.degree a + CylinderMovie.degree g := by
  rw [(placeBinary_left ..).degree, degree_splice, degree_placeUnary, degree_placeUnary]

lemma Square.isotopic_degreeAux (K : BallOperations) {p : ObjectPath x y} {q : ObjectPath y w}
    {r : ObjectPath x z} {s : ObjectPath z w}
    (sq : Square p q r s) :
    Isotopic (splice (q.trace K) (p.trace K)) (splice (s.trace K) (r.trace K)) :=
  sq.motion ⟨fun ha hg => ha.splice hg, fun _ h => PictureFamily.trace K h⟩

lemma pathTrace_const (K : BallOperations) (x : DecoratedTangle b) :
    (ObjectPath.constant x).trace K = idle K x := run_constant K x

lemma pathTrace_cancel (K : BallOperations) (j : ObjectPath x y) :
    Isotopic (splice (j.reverse.trace K) (j.trace K)) (idle K x) := by
  have q : Square j j.reverse (.constant x) (.constant x) := by
    refine ⟨_, j.smoothFamily.reparam (lerp_mem_unitInterval second first (.const _ zero01)), ?_, ?_, ?_, ?_⟩
    all_goals
      intro t _
      simp [ObjectPath.reverse, ObjectPath.constant, lerp, j.start]
  refine (q.isotopic_degreeAux K).trans ?_
  rw [pathTrace_const]
  exact idle_splice _

lemma degree_trace_reverse (K : BallOperations) (j : ObjectPath x y) :
    CylinderMovie.degree (j.reverse.trace K) = CylinderMovie.degree (j.trace K) := by
  rw [← degree_mirror (j.trace K), mirror_trace]
  unfold CylinderMovie.degree ObjectPath.trace
  rw [ObjectPath.run_val, ObjectPath.run_val]
  rfl

variable [IsotopyAndCompression]

lemma degree_trace (K : BallOperations) (j : ObjectPath x y) :
    CylinderMovie.degree (j.trace K) = 0 := by
  have e := (pathTrace_cancel K j).degree
  rw [degree_splice, degree_idle, degree_trace_reverse] at e
  exact Prod.ext (add_self_eq_zero.mp (congrArg Prod.fst e))
    (add_self_eq_zero.mp (congrArg Prod.snd e))

end

end OAI.Geometry.Skein.CylinderMovie

namespace OAI.Geometry.Skein.CylinderMovie

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm
open Filling

variable {K : BallOperations}

section
variable {W : OrientedAmbient} {P : AdmissibleFamily K W}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def barePlaque (b : TangleCategory.Filling K W) : PhasedDiagram .bare K W where
  diagram := b
  phase := 1
  compatiblePhase := ⟨fun _ => rfl, fun _ _ _ => continuousWithinAt_const, by rintro ⟨⟩⟩

lemma barePlaque_shell (p : PhasedDiagram .bare K W) : barePlaque p.diagram = p := by
  obtain ⟨_, _, gloss⟩ := p
  cases gloss.bare_eq_one rfl
  rfl

lemma works_bare {v : P → V} :
    Filling.RespectsRelations v ↔ EnhancedSewing.RespectsRelations (fun b => barePlaque b.val)
      v := by
  constructor
  · intro h
    exact {
      isotopy := by
        rintro a b ⟨f, start, path, small, e, s, _⟩
        exact h.isotopy a b ⟨f, start, path, small, e, s⟩
      phaseEquiv := fun _ _ e _ => congrArg v (Subtype.ext e)
      insert := fun _ _ _ => h.insert _ _
      reparametrize := fun _ _ _ => h.reparametrize _ _
      gradedSwap := fun _ _ _ _ _ _ _ e p q => h.permute _ _ _ _ _ _ p q e
      linearInLabel := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ e d p q r =>
        h.linear _ _ _ _ _ _ _ _ _ _ _ _ p q r e d }
  · intro h
    have k (a b : P) : (barePlaque a.val).PhaseEqOnExterior (barePlaque b.val) := fun _ _ => rfl
    exact {
      isotopy := by
        rintro a b ⟨f, start, path, small, e, s⟩
        exact h.isotopy a b ⟨f, start, path, small, e, s, fun _ _ => rfl⟩
      insert := fun _ _ => h.insert _ _ (k ..)
      reparametrize := fun _ _ => h.reparametrize _ _ (k ..)
      permute := fun _ _ _ _ _ _ p q e => h.gradedSwap _ _ _ _ _ _ (k ..) e p q
      linear := fun _ _ _ _ _ _ _ _ _ _ _ _ p q r e d =>
        h.linearInLabel _ _ _ _ _ _ _ _ _ _ _ _ (k ..) (k ..) e d p q r }

end

section
variable {W : Manifold.Collars.OrientedManifold 4}

def ClosedBoundaryCondition (D : BoundaryCondition .bare W) (P : AdmissibleFamily K (fillingAmbient W)) :=
  ∀ b, b ∈ P ↔ IsClosed b.exteriorSurface ∧ D.ends (makeField b.w 1)

namespace ClosedBoundaryCondition

variable {D : BoundaryCondition .bare W} {P : AdmissibleFamily K (fillingAmbient W)}
  (s : ClosedBoundaryCondition D P)

include s

def diagramPresentation : DiagramPresentation D (fun a : P => barePlaque a.val) where
  flat := funext fun _ => D.base.unphased rfl (mem_univ _)
  valid i := (s i.val).mp i.prop
  any p := ⟨p.val.diagram, (s _).mpr ⟨p.prop.1, by
    have e := p.prop.2
    rw [← barePlaque_shell p.val] at e
    exact e⟩⟩
  spec _ := barePlaque_shell _
  uniq _ := rfl

omit s in
lemma represented_of_inflates (a : BallGerm.Generator K D) (b : P) (i : Realizes a.val b.val) :
    RepresentsGerms a.val (barePlaque b.val) :=
  ⟨i, fun _ _ => congrFun (a.prop.1.bare rfl) _⟩

variable [BallRealization]

lemma enlarge (a : BallGerm.Generator K D) : ∃ b : P, Realizes a.val b.val :=
  let ⟨b, h, _⟩ := s.diagramPresentation.to_ballDiagram a
  ⟨b, h.toRealizes⟩

lemma narrow (b : P) : ∃ a : BallGerm.Generator K D, Realizes a.val b.val :=
  let ⟨a, h⟩ := s.diagramPresentation.to_generator b
  ⟨a, h.toRealizes⟩

variable (rr : ReparamRefl K)

include rr

lemma comparison : ∃ L : TangleCategory.SkeinModule P ≃ₗ[ℂ] BallGerm.SkeinModule K D,
    ∀ (a : BallGerm.Generator K D) (b : P), Realizes a.val b.val → L (mkClass b) = classOf a := by
  obtain ⟨f, hf, h⟩ :=
    s.diagramPresentation.to_respectsRelations rr (works_bare.mp respectsRelations_class)
  obtain ⟨v, hv, e⟩ := s.diagramPresentation.to_respectsBallRelations rr classOf_respectsRelations
  have w := works_bare.mpr hv
  refine ⟨LinearEquiv.ofLinearMap w.lift hf.lift ?_ ?_, fun a b i =>
    (w.lift_class b).trans (e a b (represented_of_inflates a b i)).symm⟩
  · apply BallGerm.skeinModule_ext
    intro a
    obtain ⟨b, i⟩ := s.enlarge a
    rw [LinearMap.comp_apply, hf.lift_classOf, h a b (represented_of_inflates a b i),
      w.lift_class, LinearMap.id_apply, e a b (represented_of_inflates a b i)]
  · apply Filling.skeinModule_ext
    intro b
    obtain ⟨a, i⟩ := s.narrow b
    rw [LinearMap.comp_apply, w.lift_class, ← e a b (represented_of_inflates a b i),
      hf.lift_classOf, LinearMap.id_apply, h a b (represented_of_inflates a b i)]

def equiv (_s : ClosedBoundaryCondition D P) (rr : ReparamRefl K) :
    TangleCategory.SkeinModule P ≃ₗ[ℂ] BallGerm.SkeinModule K D :=
  (_s.comparison rr).choose

lemma equiv_post (a : BallGerm.Generator K D) (b : P) (i : Realizes a.val b.val) :
    s.equiv rr (mkClass b) = classOf a :=
  (s.comparison rr).choose_spec a b i

end ClosedBoundaryCondition

end

section
variable {M : Manifold.Collars.CollaredPiece 2} {b : Background .bare M}

lemma surfaceMovie_closedBoundaryCondition (K : BallOperations) (x y : DecoratedTangle b) :
    ClosedBoundaryCondition (strip x y) (Films K x.tangle y.tangle) :=
  fun d => (surfaceMovie_iff d).trans (and_congr_right' (endCondition_bare x y _).symm)

lemma exists_movie [BallRealization] (x y : DecoratedTangle b) (a : Films K x.tangle y.tangle) :
    ∃ t : Movie K x y, Realizes t.val a.val :=
  (surfaceMovie_closedBoundaryCondition K x y).narrow _

end

section
variable {U V W : Manifold.Collars.OrientedManifold 4}

abbrev CompatiblePlacement (e : Manifold.Collars.OrientedEmbedding U V)
    (a : TangleCategory.Filling K (fillingAmbient U)) (b : TangleCategory.Filling K (fillingAmbient V)) (l) :=
  a.Sends (W' := fillingAmbient V) e.f l ∧ pullFrame U.toOpenManifold (B := V.toOpenManifold) e.f b.w = a.w

lemma placement_compatible (e : Manifold.Collars.OrientedEmbedding U V) {a : GermDiagram K U} {b}
    (i : Realizes a b) {w}
    (p : pullFrame U.toOpenManifold (B := V.toOpenManifold) e.f w = a.w) :
    ∃ l : List (LabeledBall K V), CompatibleBalls w l ∧ balls l ⊆ range e.f ∧
      l.map toGerm = a.labeledGerms.map (LabeledGerm.map V e.f) ∧
      ∀ c : TangleCategory.Filling K (fillingAmbient V), c.w = w → CompatiblePlacement e b c l := by
  have t := i.compatibleBalls
  rw [← p] at t
  have s := sends_postLabeledBall e b.list
  refine ⟨_, ⟨pairwise_postLabeledBall e t.pair, ?_⟩, ?_, ?_, fun c h => ⟨s, by rw [h, p, i.frame]⟩⟩
  · intro j hj
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
    exact (cone_postLabeledBall_iff e).mp (t.cone k hk)
  · rw [← balls_map s]; exact image_subset_range ..
  · rw [← toGerms_map s, i.labeledGerms]

end

variable {h : PhaseMode}
variable {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
  {x y z : DecoratedTangle b}

/-- `FilmComposition` carrying a movie. -/
abbrev IsInflation (t : Movie K x y) (a : Films K x.tangle y.tangle) := Realizes t.val a.val

lemma pack (t : Movie K x y) {l} (ht : CompatibleBalls t.val.w l)
    (he : l.map toGerm = t.val.labeledGerms) :
    ∃ a : Films K x.tangle y.tangle, IsInflation t a ∧ a.val.list = l :=
  have i : Realizes t.val (ht.toFilling t.admissible.regularOffCenters) := ⟨rfl, he⟩
  ⟨⟨_, t.surfaceMovie_of i⟩, i, rfl⟩

lemma pack_one {U : Manifold.Collars.OrientedManifold 4} (t : Movie K x y)
    (e : Manifold.Collars.OrientedEmbedding U (CylinderMovie.cylinder M))
    {a : GermDiagram K U} {r} (i : Realizes a r)
    (p : pullFrame U.toOpenManifold (B := Ambient M) e.f t.val.w = a.w)
    (he : t.val.labeledGerms = a.labeledGerms.map (LabeledGerm.map _ e.f)) :
    ∃ d : Films K x.tangle y.tangle, IsInflation t d ∧ CompatiblePlacement e r d.val
      d.val.list := by
  obtain ⟨l, ht, _, h, g⟩ := placement_compatible e i p
  obtain ⟨d, u, rfl⟩ := pack t ht (h.trans he.symm)
  exact ⟨_, u, g _ u.frame⟩

lemma pack_two {U V : Manifold.Collars.OrientedManifold 4} (t : Movie K x y)
    (e : Manifold.Collars.OrientedEmbedding U (CylinderMovie.cylinder M))
      (f : Manifold.Collars.OrientedEmbedding V (CylinderMovie.cylinder M))
    (hd : Disjoint (range e.f) (range f.f))
    {a : GermDiagram K U} {g : GermDiagram K V} {r s} (i : Realizes a r) (j : Realizes g s)
    (p : pullFrame U.toOpenManifold (B := Ambient M) e.f t.val.w = a.w)
    (q : pullFrame V.toOpenManifold (B := Ambient M) f.f t.val.w = g.w)
    (he : t.val.labeledGerms = a.labeledGerms.map (LabeledGerm.map _ e.f) ++ g.labeledGerms.map
        (LabeledGerm.map _ f.f)) :
    ∃ d : Films K x.tangle y.tangle, IsInflation t d ∧
      ∃ l m, d.val.list = l ++ m ∧ CompatiblePlacement e r d.val l ∧
        CompatiblePlacement f s d.val m := by
  obtain ⟨l, ht, hb, h₁, g₁⟩ := placement_compatible e i p
  obtain ⟨m, ht', hb', h₂, g₂⟩ := placement_compatible f j q
  obtain ⟨d, u, w⟩ := pack t (CompatibleBalls.append.mpr ⟨ht, ht', hd.mono hb hb'⟩)
    (by rw [List.map_append, h₁, h₂, ← he])
  exact ⟨_, u, _, _, w, g₁ _ u.frame, g₂ _ u.frame⟩

lemma isInflation_fixed (t : Movie K x y) {a} (h : IsInflation t a) {s}
    (p : EqOn t.val.field (still x) (Prod.fst ⁻¹' s)) : SupportedIn a s := by
  unfold SupportedIn
  rw [h.frame]
  exact fun _ hx => congrArg Fiber.frame (p hx)

variable [HasMovieOperations]

lemma isInflation_idle (K : BallOperations) (x : DecoratedTangle b) :
    ∃ a, IsInflation (idle K x) a ∧ ProductFilling a :=
  let ⟨a, i, h⟩ := pack (idle K x) CompatibleBalls.nil rfl
  ⟨a, i, h, i.frame⟩

lemma isInflation_splice (t : Movie K y z) (v : Movie K x y)
    {a g} (i : IsInflation t a) (j : IsInflation v g) :
    ∃ d, IsInflation (splice t v) d ∧ Join a g d := by
  have s := splice_spec t v
  obtain ⟨d, h, l, m, e, r, u⟩ := pack_two (splice t v) _ _ (spliceBox y).disjoint_ranges i j
    (congrArg Field.frame s.upper) (congrArg Field.frame s.lower) s.pins
  refine ⟨d, h, u.2, r.2, fun x => ?_, l, m, r.1, u.1, e⟩
  rw [h.frame]
  exact (congrArg Fiber.frame (s.seam x)).trans (constantFrame_eq y.tangle (x, midTime))

lemma isInflation_placeUnary (F : Unary b c) (t : Movie K x y) {a} (i : IsInflation t a) :
    ∃ d, IsInflation (placeUnary F t) d ∧
      CompatiblePlacement (OperationPath.constant F).slot a.val d.val d.val.list ∧
      SupportedIn d (range (F.placements ()).f)ᶜ := by
  have s := placeUnary_spec F t
  obtain ⟨d, h, p⟩ := pack_one (placeUnary F t) (OperationPath.constant F).slot i
    (congrArg Field.frame s.field) s.pins
  exact ⟨d, h, p, isInflation_fixed _ h (s.out x)⟩

lemma isInflation_pair {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}
    (F : Insertion e c) {p q : DecoratedTangle (e false)} {u v : DecoratedTangle (e true)}
    (t : Movie K p q) (w : Movie K u v) {a g}
    (i : IsInflation t a) (j : IsInflation w g) :
    ∃ d, IsInflation (placeBinary F t w) d ∧
      SupportedIn d (range (F.placements false).f ∪ range (F.placements true).f)ᶜ ∧
      ∃ l m, d.val.list = l ++ m ∧
        CompatiblePlacement (pairBox F p u).L a.val d.val l ∧ CompatiblePlacement
          (pairBox F p u).R g.val d.val m := by
  have s := placeBinary_spec F t w
  obtain ⟨d, h, r⟩ := pack_two (placeBinary F t w) _ _ (pairBox F p u).disjoint_ranges i j
    (congrArg Field.frame s.fst) (congrArg Field.frame s.snd) s.pins
  exact ⟨_, h, isInflation_fixed _ h (s.out p u), r⟩

lemma mirror_w (t : Movie K x y) :
    pullFrame (Ambient M) (mirrorPlace M).f (mirror t).val.w = t.val.w :=
  congrArg Field.frame (reversal_involutive M t.val.field)

lemma isInflation_turn (F : Unary b.opposite c) (t : Movie K x y) {a} (i : IsInflation t a) :
    ∃ d, IsInflation (placeUnary F (mirror t)) d ∧
      CompatiblePlacement ((mirrorPlace M).comp (OperationPath.constant F).slot) a.val d.val
        d.val.list ∧
      SupportedIn d (range (F.placements ()).f)ᶜ := by
  let e := mirrorPlace M
  let f := (OperationPath.constant F).slot
  have s := placeUnary_spec F (mirror t)
  have p : pullFrame (Ambient M.neg) f.f (placeUnary F (mirror t)).val.w = (mirror t).val.w :=
    congrArg Field.frame s.field
  obtain ⟨d, h, r⟩ := pack_one (placeUnary F (mirror t)) (e.comp f) i
    (funext fun z => ((place_here e z).smoothAt.pullFrame_comp (place_here f _).smoothAt _).symm.trans
      (by rw [p]; exact congrFun (mirror_w t) z))
    (by rw [s.pins]; simp only [mirror, reflectedPicture, List.map_map, ← LabeledGerm.map_comp]; rfl)
  exact ⟨d, h, r, isInflation_fixed _ h (s.out _)⟩

namespace CylinderModels

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {p : BoundaryPoints M} {x y z : Tangle M p}

omit [HasMovieOperations] in
lemma poster [BallRealization] (a : Films K x y) :
    ∃ t : Movie K (castAct x) (castAct y), IsInflation t a :=
  exists_movie (castAct x) (castAct y) a

variable (k : CylinderModels K) [BallRealization] (rr : ReparamRefl K)
include k rr

def bareEquiv : TangleCategory.Hom K x y ≃ₗ[ℂ] (k.obj .bare).Hom (castAct x) (castAct y) :=
  ((surfaceMovie_closedBoundaryCondition K (castAct x) (castAct y)).equiv rr).trans
    (k.skeinPresentation .bare).homologyEquiv

lemma bare_post (a : Films K x y) (t : Movie K (castAct x) (castAct y))
    (i : IsInflation t a) : k.bareEquiv rr (mkClass a) = (k.skeinPresentation .bare).movieClass t :=
  (congrArg (k.skeinPresentation .bare).homologyEquiv ((surfaceMovie_closedBoundaryCondition K
          (castAct x) (castAct y)).equiv_post rr t a i)).trans
    ((k.skeinPresentation .bare).class_eq t)

def bareId (x : Tangle M p) : TangleCategory.Hom K x x :=
  (k.bareEquiv rr).symm ((k.obj .bare).one (castAct x))

lemma bare_id (x : Tangle M p) :
    k.bareEquiv rr (k.bareId rr x) = (k.obj .bare).one (castAct x) :=
  (k.bareEquiv rr).apply_symm_apply _

def bareComp :
    TangleCategory.Hom K y z →ₗ[ℂ] TangleCategory.Hom K x y →ₗ[ℂ] TangleCategory.Hom K x z :=
  ((((k.obj .bare).cat _).mul.compl₁₂
    (k.bareEquiv rr).toLinearMap (k.bareEquiv rr).toLinearMap).compr₂
    (k.bareEquiv rr).symm.toLinearMap)

lemma bare_comp (a : TangleCategory.Hom K y z) (g : TangleCategory.Hom K x y) :
    k.bareEquiv rr (k.bareComp rr a g) = k.bareEquiv rr a ⋄ k.bareEquiv rr g :=
  (k.bareEquiv rr).apply_symm_apply _

def films : FilmComposition K where
  id := k.bareId rr
  comp := k.bareComp rr
  id_eq x := by
    obtain ⟨d, h, p⟩ := isInflation_idle K (castAct x)
    refine ⟨d, p, (k.bareEquiv rr).injective ?_⟩
    rw [bare_id, k.bare_post rr _ _ h, (k.skeinPresentation .bare).idle]
  comp_eq a g := by
    obtain ⟨t, i⟩ := poster a
    obtain ⟨v, j⟩ := poster g
    obtain ⟨d, h, p⟩ := isInflation_splice t v i j
    refine ⟨d, p, (k.bareEquiv rr).injective ?_⟩
    rw [bare_comp, k.bare_post rr _ _ h, k.bare_post rr _ _ i, k.bare_post rr _ _ j,
      (k.skeinPresentation .bare).splice]
  left x := by
    apply (k.bareEquiv rr).injective
    rw [bare_comp, bare_id]
    exact Morita.id_cohomComp _
  right x := by
    apply (k.bareEquiv rr).injective
    rw [bare_comp, bare_id]
    exact Morita.cohomComp_id _
  assoc z y x := by
    apply (k.bareEquiv rr).injective
    rw [bare_comp, bare_comp, bare_comp, bare_comp, Morita.cohomComp_assoc]

variable {A B C : Site} {x y : A.obj} {z w : B.obj}

def bareUnary (u : UnaryPlacement A B) :
    TangleCategory.Hom K x y →ₗ[ℂ] TangleCategory.Hom K (u.obj x) (u.obj y) :=
  (k.bareEquiv rr).symm.toLinearMap.comp
    (((k.obj .bare).send (ordinaryUnary u) (x := castAct x) (y := castAct y)).toLinearMap.comp
     (k.bareEquiv rr).toLinearMap)

lemma bare_one (u : UnaryPlacement A B) (a : TangleCategory.Hom K x y) :
    k.bareEquiv rr (k.bareUnary rr u a) = (k.obj .bare).send (ordinaryUnary u)
      (x := castAct x) (y := castAct y) (k.bareEquiv rr a) :=
  (k.bareEquiv rr).apply_symm_apply _

def bareBinary (u : BinaryPlacement A B C) :
    TangleCategory.Hom K x y →ₗ[ℂ] TangleCategory.Hom K z w →ₗ[ℂ] TangleCategory.Hom K (u.obj x z)
      (u.obj y w) :=
  let s :
      (k.obj .bare).Hom (castAct x) (castAct y) →ₗ[ℂ]
      (k.obj .bare).Hom (castAct z) (castAct w) →ₗ[ℂ]
      (k.obj .bare).Hom (castAct (u.obj x z)) (castAct (u.obj y w)) :=
    by
      have s := (k.obj .bare).send₂ (ordinaryBinary u)
         (p := castAct x) (q := castAct y) (u := castAct z) (v := castAct w)
      exact s
  (s.compl₁₂
    (k.bareEquiv rr (x := x) (y := y)).toLinearMap (k.bareEquiv rr (x := z) (y := w)).toLinearMap).compr₂
    (k.bareEquiv rr (x := u.obj x z) (y := u.obj y w)).symm.toLinearMap

lemma bare_two (u : BinaryPlacement A B C) (a : TangleCategory.Hom K x y)
    (g : TangleCategory.Hom K z w) :
    k.bareEquiv rr (k.bareBinary rr u a g) = (k.obj .bare).send₂ (ordinaryBinary u)
      (p := castAct x) (q := castAct y) (u := castAct z) (v := castAct w)
      (k.bareEquiv rr a) (k.bareEquiv rr g) :=
  (k.bareEquiv rr).apply_symm_apply _

def paste : FillingOperations K where
  one u := k.bareUnary rr u
  two u := k.bareBinary rr u
  unary u x y a := by
    obtain ⟨t, i⟩ := poster a
    obtain ⟨d, h, p, f⟩ := isInflation_placeUnary (ordinaryUnary u) t i
    refine ⟨d, p, f, (k.bareEquiv rr).injective ?_⟩
    rw [bare_one, k.bare_post rr a t i, k.bare_post rr (x := u.obj x) (y := u.obj y) d _ h]
    exact ((k.skeinPresentation .bare).placeUnary (ordinaryUnary u) t).symm
  binary := by
    intro A B C u x y z w a g
    obtain ⟨t, i⟩ := poster a
    obtain ⟨v, j⟩ := poster g
    obtain ⟨d, h, f, l, m, e, p, q⟩ := isInflation_pair (ordinaryBinary u)
      (p := castAct x) (q := castAct y) (u := castAct z) (v := castAct w)
      t v i j
    refine ⟨d, l, m, e, p, q, f, (k.bareEquiv rr).injective ?_⟩
    rw [bare_two, k.bare_post rr a t i, k.bare_post rr g v j,
      k.bare_post rr (x := u.obj x z) (y := u.obj y w) d _ h]
    exact ((k.skeinPresentation .bare).pair (ordinaryBinary u)
      (p := castAct x) (q := castAct y) (u := castAct z) (v := castAct w)
      t v).symm

def placements (r : TangleOperations) : Placements K := ⟨r, k.paste rr⟩

def bareComparison (r : TangleOperations) : BareComparison k (k.films rr) (k.placements rr r) where
  read := k.bareEquiv rr
  id := k.bare_id rr
  comp := k.bare_comp rr
  unary u := k.bare_one rr u
  binary u := k.bare_two rr u
  exists_representative := poster
  post a t i := ⟨k.bare_post rr a t i, t.surfaceMovie_degree _ i⟩
  exists_reflectedMovie := by
    intro A B u x y a
    obtain ⟨t, i⟩ := poster a
    obtain ⟨d, h, p, _⟩ := isInflation_turn (b := unphased A) (ordinaryUnary u) t i
    refine ⟨d, p.2, p.1, ?_⟩
    rw [k.bare_post rr a t i, ← k.mirror,
      k.bare_post rr (x := u.obj (minusTangle y)) (y := u.obj (minusTangle x)) d _ h]
    exact (k.skeinPresentation .bare).placeUnary (ordinaryUnary u)
      (x := (castAct y).opposite) (y := (castAct x).opposite) (CylinderMovie.mirror t)
  mirror_ff := k.reflection_ff

end CylinderModels

end

end OAI.Geometry.Skein.CylinderMovie
