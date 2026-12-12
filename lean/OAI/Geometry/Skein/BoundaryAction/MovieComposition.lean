import OAI.Geometry.ExoticSphere.SurfaceDegree
import OAI.Geometry.Skein.BoundaryAction.Evaluation
import OAI.Geometry.Skein.BoundaryAction.Families
import OAI.Geometry.Skein.CylinderMovie.Composition

/-!
Insertion descends to filling classes, respects composition and shifts the grading by the degree of
the movie.
-/

namespace OAI.Geometry.Skein.BoundaryAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open EnhancedSewing hiding chargeDifference
open FramedFamily hiding derivAt
open BallGerm CylinderMovie PhasedTangle Skein TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
variable {x y z : EnhancedSewing.PhasedTangle (boundarySite h W)}

private lemma refit_germ {U : Manifold.Collars.OrientedManifold 4} {i : LabeledBall K U} {l}
    {w w' : Frame U.toOpenManifold} (h : BallEdit i w l)
    (e : ∀ u ∈ i.body, w =ᶠ[𝓝 u] w') : BallEdit i w' l := by
  cases h with
  | plug L D eq hOn =>
    exact .plug _ _ eq fun _ hx =>
      (pullFrame_mono (e _ ⟨_, Metric.ball_subset_closedBall hx, rfl⟩).eq_of_nhds.symm).trans (hOn hx)
  | reparam j r c =>
    rw [r.1] at e
    exact .reparam _ r (c.germ e)

def BeyondCollar (d : OpenUnit) (i : InputBall (fillingAmbient (Interior W))) :=
  ∀ u ∈ i.body, d.val < W.toCollaredPiece.interiorDepth u

lemma beyondCollar (i : InputBall (fillingAmbient (Interior W))) : ∀ᶠ d in startFilter, BeyondCollar d i :=
  let ⟨_, h⟩ := W.toCollaredPiece.avoid i.compact_body
  eventually_startFilter.mpr ⟨_, fun _ lt _ hu => lt_trans lt (h _ hu)⟩

namespace Inserted

variable {d : OpenUnit} {a : WireMovie K x y} {w w₁ w₂ : Sheet K x} {v v₁ v₂ : Sheet K y}

abbrev Block (d : OpenUnit) (a : WireMovie K x y) :=
  a.val.labeledGerms.map (LabeledGerm.map (Interior W) (reversedCollar W d))

lemma frame_eq_of_eq (h : Inserted d a w v) (j : Inserted d a w₁ v₁) {u}
    (e : w.val.field u = w₁.val.field u) : v.val.field u = v₁.val.field u := by
  by_cases m : u ∈ range (reversedCollar W d)
  · obtain ⟨_, rfl⟩ := m
    exact (cancel (wall_here ..)).mp (congrFun (h.frameData.trans j.frameData.symm) _)
  rw [h.out m, j.out m, e]

lemma swap (h : Inserted d a w v) (j : Inserted d a w₁ v₁)
    {s} (r : Swap w.val s w₁.val) : Swap v.val s v₁.val := by
  obtain ⟨e, l, t, i, k, p, q, sign⟩ := r
  exact ⟨funext (fun _ => h.frame_eq_of_eq j (congrFun e _)), Block d a ++ l, t, i, k,
    by rw [h.pins,p,List.append_assoc],
    by rw [j.pins,q,List.append_assoc],sign⟩

lemma frame_germ (h : Inserted d a w v) {u} (hu : d.val < W.toCollaredPiece.interiorDepth u) :
    w.val.w =ᶠ[𝓝 u] v.val.w := by
  filter_upwards [W.toCollaredPiece.interiorDepth_continuous.continuousAt (lt_mem_nhds hu)] with _
    lt
  exact congrArg Fiber.frame (h.out fun hm => not_lt_of_ge lt.le (mem_wall_iff.mp hm)).symm

lemma pocket (h : Inserted d a w v) {l i r} (p : IsolatedBall w.val l i r)
    (s : BeyondCollar d i.toInputBall) : IsolatedBall v.val (Block d a ++ l) i r where
  labeledGerms := by rw [h.pins,p.labeledGerms,List.append_assoc]
  cone := p.cone.germ fun _ hu => h.frame_germ (s _ hu)
  disjointCenters := by
    rw [List.append_assoc, centers_append, disjoint_union_right]
    refine ⟨?_, p.disjointCenters⟩
    rw [Block, centers_map]
    exact Set.disjoint_left.mpr fun _ hu hm =>
      not_lt_of_ge (s _ hu).le (mem_wall_iff.mp (image_subset_range _ _ hm))

lemma fit (h : Inserted d a w v) (j : Inserted d a w₁ v₁)
    {l i r} (f : LocalReplacement w.val l i r w₁.val) (s : BeyondCollar d i.toInputBall) :
    LocalReplacement v.val (Block d a ++ l) i r v₁.val := by
  obtain ⟨e, m, p, q⟩ := f
  exact ⟨fun _ hu => h.frame_eq_of_eq j (e hu), m,
    by rw [j.pins,p]; simp [Block,List.append_assoc],
    refit_germ q fun _ hu => j.frame_germ (s _ hu)⟩

lemma edit (h : Inserted d a w v) (j : Inserted d a w₁ v₁) (k : Inserted d a w₂ v₂)
    {i α β} (e : Edit w.val i α β w₁.val w₂.val) (s : BeyondCollar d i) :
    Edit v.val i α β v₁.val v₂.val := by
  obtain ⟨_, _, _, _, _, _, p, m, n⟩ := e
  exact ⟨_, _, _, _, _, _, h.pocket p s, h.fit j m s, h.fit k n s⟩

end Inserted

namespace ActionConstruction

lemma realizesInsertion {w : Sheet K x} {d} (hd : CollaredThrough w d)
    (f : WireMovie K x y → Sheet K y)
    (h : ∀ a, Inserted d a w (f a)) : InducedByPlacement (collarEmbedding W d) f where
  spec := ⟨1,[], w.val.labeledGerms, GaugeOn.refl, hd.disj, fun a => ⟨(h a).frameData, (h a).pins⟩⟩
  out a b := (h a).out.trans (h b).out.symm

abbrev Current (K : BallOperations) (x y : EnhancedSewing.PhasedTangle (boundarySite h W)) :=
  CylinderMovie.SkeinModule K (decoratedTangle x) (decoratedTangle y) →ₗ[ℂ] module K y

lemma exists_current (y : EnhancedSewing.PhasedTangle (boundarySite h W)) (w : Sheet K x) :
    ∃ f : Current K x y, ∀ ⦃d a v⦄, Inserted d a w v → f (classOf a) = classOf v := by
  obtain ⟨_, hd⟩ := (collaredThrough w).exists
  choose g hg using fun a : WireMovie K x y => hd.exists_inserted a
  let L := realizesInsertion hd g hg
  refine ⟨L.linear, fun _ a _ h => (L.linear_classOf a).trans ?_⟩
  exact classOf_respectsRelations.motion ((hg a).motion h)

def current (y : EnhancedSewing.PhasedTangle (boundarySite h W)) (w : Sheet K x) :=
  (exists_current y w).choose

lemma current_spec {a : WireMovie K x y} {d w v} (h : Inserted d a w v) :
    current y w (classOf a) = classOf v :=
  (exists_current y w).choose_spec h

lemma honest (y : EnhancedSewing.PhasedTangle (boundarySite h W)) :
    BallGerm.RespectsRelations (current (x := x) (K := K) y) where
  motion h := skeinModule_ext fun a => by
    obtain ⟨w, hw, rfl, rfl⟩ := motion_sheetFamily h
    have hs := hw.reparam (P := R) (I := unitIntervalSet) (f := id)
      ⟨fun _ _ => trivial, fun _ _ => smoothAt_id.smoothGermWithin⟩
    obtain ⟨_, _, _, hi, hj, m⟩ := hs.insertions_at_endpoints (.const a)
    exact (current_spec hi).trans ((classOf_respectsRelations.motion m).trans
        (current_spec hj).symm)
  swap {w v s} h := skeinModule_ext fun a => by
    obtain ⟨_, r, t⟩ := ((collaredThrough w).and (collaredThrough v)).exists
    obtain ⟨_, i⟩ := r.exists_inserted a
    obtain ⟨_, j⟩ := t.exists_inserted a
    rw [LinearMap.smul_apply, current_spec i, current_spec j]
    exact classOf_respectsRelations.swap (i.swap j h)
  edit {w b c kt α β} h := skeinModule_ext fun a => by
    obtain ⟨_, r, s, t, u⟩ :=
      ((collaredThrough w).and ((collaredThrough b).and ((collaredThrough c).and
              (beyondCollar kt)))).exists
    obtain ⟨_, i⟩ := r.exists_inserted a
    obtain ⟨_, j⟩ := s.exists_inserted a
    obtain ⟨_, k⟩ := t.exists_inserted a
    simp only [LinearMap.add_apply, LinearMap.smul_apply, current_spec i, current_spec j,
        current_spec k]
    exact classOf_respectsRelations.edit (i.edit j k h u)

def action :
    CylinderMovie.SkeinModule K (decoratedTangle x) (decoratedTangle y) →ₗ[ℂ] module K x →ₗ[ℂ]
      module K y :=
  (honest y).lift.flip

lemma inserts {a : WireMovie K x y} {d w v} (h : Inserted d a w v) :
    classOf v = action (classOf a) (classOf w) := by
  rw [action, LinearMap.flip_apply, (honest y).lift_classOf, current_spec h]

end ActionConstruction

end

end OAI.Geometry.Skein.BoundaryAction

namespace OAI.Geometry.Skein.BoundaryAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open EnhancedSewing hiding chargeDifference
open FramedFamily hiding derivAt
open BallGerm CylinderMovie PhasedTangle Skein TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {r : PhasedCategories} {K : BallOperations} {R : FilmEvaluation K r}
variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode}
  {H : Morita.LeftModule (r.C (boundarySite h W))}
variable {x y z : EnhancedSewing.PhasedTangle (boundarySite h W)}

variable {w : Sheet K x} {v : Sheet K y} {a : WireMovie K x y} {d : OpenUnit}

section finiteness

def wireLink (x : EnhancedSewing.PhasedTangle (boundarySite h W)) :
    Link W.toCollaredPiece.orientedBoundary :=
  haveI : CompactSpace (boundarySite h W).piece.inside.X := W.compact_edge
  ⟨x.tangle.w, x.tangle.neat, x.tangle.relCompact.1.isCompact⟩

variable [BallRealization]

theorem Sheet.finite (w : Sheet K x) :
    Topology.AlexanderSpanier.FiniteCohomology (TangleCategory.support w.val.w) := by
  obtain ⟨p, h, _⟩ := (sheetPresentation K x).to_ballDiagram w
  exact (BallRealization.lift_evaluation h.toRealizes).mpr
    (ExoticSphere.SurfaceDegree.fills_finiteCohomology (M := W.toCollaredPiece) (p := wireLink x) ⟨_, p.collar, p.tight⟩)

theorem movie_finite {s : PhasedSite h} {x y : EnhancedSewing.PhasedTangle s}
    (a : WireMovie K x y) :
    Topology.AlexanderSpanier.FiniteCohomology (TangleCategory.support a.val.w) := by
  obtain ⟨p, h, _⟩ := (moviePresentation K x y).to_ballDiagram a
  exact (BallRealization.lift_evaluation h.toRealizes).mpr
    (ExoticSphere.SurfaceDegree.film_finiteCohomology p.film)

end finiteness

lemma CollaredThrough.pull_supp (h : CollaredThrough w d) :
    reversedCollar W d ⁻¹' TangleCategory.support w.val.w = TangleCategory.support x.tangle.w ×ˢ (univ : Set OpenUnit) := by
  ext u
  have e : pullFrame (CollarDomain W.toCollaredPiece) (reversedCollar W d) w.val.w =
      pullFrame (CollarDomain W.toCollaredPiece) Prod.fst x.tangle.w := congrArg Field.frame h.frameData
  rw [mem_preimage, ← (wall_here W d u).supp_iff, e]
  exact (ExoticSphere.SurfaceDegree.supp_fst ..).trans (and_iff_left (mem_univ _)).symm

lemma Inserted.pull_supp (h : Inserted d a w v) :
    reversedCollar W d ⁻¹' TangleCategory.support v.val.w = TangleCategory.support a.val.w := by
  rw [← h.wall_frame]
  exact Set.ext fun u => (wall_here W d u).supp_iff.symm

/-- The whole change sits in a closed inner depth. -/
lemma Inserted.limit (h : Inserted d a w v) {t : OpenUnit}
    (ht : ∀ s < t, ∀ z, a.val.field (z, s) = productBoundary x (z, s)) :
    EqOn v.val.field w.val.field {u | (CollarContraction.pull d t).val < W.toCollaredPiece.interiorDepth u} := by
  intro u hu
  by_cases hm : u ∈ range (reversedCollar W d)
  · obtain ⟨⟨z, s⟩, rfl⟩ := hm
    have hs : s < t :=
      lt_of_not_ge fun h => not_lt_of_ge ((CollarContraction.anti d).antitone h) <|
        show (CollarContraction.pull d t).val < (CollarContraction.pull d s).val from lt_of_lt_of_eq
          hu (high_wall ..)
    apply (cancel (wall_here ..)).mp
    change wallLook d _ _ = wallLook d _ _
    rw [h.frameData, h.collaredThrough.frameData]
    exact ht _ hs _
  exact h.out hm

private def degree (s : PhasedSite h) : ℤ := ((TangleCategory.support s.ends.points.w).ncard : ℤ) / 2

variable [BallRealization]

private theorem degree_χ (i : Inserted d a w v)
    (lw : IsLocallyClosed (TangleCategory.support w.val.w)) (lv : IsLocallyClosed (TangleCategory.support v.val.w)) :
    Topology.AlexanderSpanier.χ (TangleCategory.support v.val.w) = Topology.AlexanderSpanier.χ (TangleCategory.support w.val.w) +
      (Topology.AlexanderSpanier.χ (TangleCategory.support a.val.w) - BoundaryAction.degree
          (boundarySite h W)) := by
  obtain ⟨t, ht⟩ := eventually_startFilter.mp a.endCondition.initialSlice
  have := ExoticSphere.SurfaceDegree.metrizable (Interior W)
  have c : IsClosed {u | W.toCollaredPiece.interiorDepth u ≤ (CollarContraction.pull d t).val} :=
    isClosed_le W.toCollaredPiece.interiorDepth_continuous continuous_const
  refine (Topology.AlexanderSpanier.Euler.delta (f := reversedCollar W d)
      (collarEmbedding W d).embedding c
    (fun _ hu => mem_wall_iff.mpr (lt_of_le_of_lt hu (CollarContraction.pull_lt ..)))
    lw lv ?_ ⟨w.finite, rfl⟩ ?_ ?_).2
  · ext u
    apply and_congr_left
    intro hu
    have e : v.val.w u = w.val.w u :=
      congrArg Fiber.frame (i.limit ht (show _ < W.toCollaredPiece.interiorDepth u from not_le.mp hu))
    change (w.val.w u ≠ 0) ↔ v.val.w u ≠ 0
    rw [e]
  · rw [i.collaredThrough.pull_supp]
    have : ContractibleSpace OpenUnit :=
      (convex_Ioo ..).contractibleSpace (nonempty_Ioo.mpr zero_lt_one)
    exact Topology.AlexanderSpanier.Euler.prod_hasEuler (ExoticSphere.SurfaceDegree.tangle_hasEuler
        x.tangle)
      (Homeomorph.contractibleSpace (Homeomorph.Set.univ OpenUnit))
  · rw [i.pull_supp]
    exact ⟨movie_finite a, rfl⟩

theorem Inserted.degree_of_lc (i : Inserted d a w v)
    (lw : IsLocallyClosed (TangleCategory.support w.val.w)) (lv : IsLocallyClosed (TangleCategory.support v.val.w)) :
    v.val.degree = CylinderMovie.degree a + w.val.degree := by
  have e :
      CylinderMovie.boundaryShift (site (boundarySite h W)) =
        (0, BoundaryAction.degree (boundarySite h W)) := rfl
  rw [CylinderMovie.degree, e, GermDiagram.degree, GermDiagram.degree, GermDiagram.degree,
      degree_χ i lw lv,
    i.pins, List.map_append, List.map_map, List.sum_append]
  have em : (fun p : LabeledGerm K (Interior W) => p.label.g) ∘
      (LabeledGerm.map (Interior W) (U := CylinderMovie.cylinder (BoundaryChamber W)) (reversedCollar W d)) =
      (fun p => p.label.g) := rfl
  rw [em]
  apply Prod.ext <;> simp; abel

end

end OAI.Geometry.Skein.BoundaryAction

/-! ## Wall action laws -/

namespace OAI.Geometry.Skein.BoundaryAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open EnhancedSewing hiding chargeDifference
open FramedFamily hiding derivAt
open BallGerm CylinderMovie PhasedTangle Skein TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
variable {x y z : EnhancedSewing.PhasedTangle (boundarySite h W)}

open CollarContraction

namespace Inserted

variable {a : WireMovie K x y} {b : WireMovie K y z} {d : OpenUnit}
variable {w : Sheet K x} {m : Sheet K y} {v : Sheet K z}

lemma at_rest (h : Inserted d a w m) {t}
    (r : Rest a.val t (decoratedTangle y)) :
    AtDepth y m.val (pull d t) := by
  refine ⟨fun u => wallLook_wire_iff.mp ((congrFun h.frameData (u, t)).trans (r.still u)), ?_⟩
  intro u
  change reversedCollar W d (u, t) ∉ centers _
  rw [h.pins, centers_append, centers_map]
  rintro (⟨_,hz,e⟩|hw)
  · exact (r.regular u).1 ((collarEmbedding W d).inj e ▸ hz)
  · exact Set.disjoint_left.mp h.collaredThrough.disj ⟨_, rfl⟩ hw

lemma upper_wall (d : OpenUnit) :
    reversedCollar W (pull d midTime) = reversedCollar W d ∘ upperMap (BoundaryChamber W) := by
  funext z
  change W.toCollaredPiece.body.innerCollar (z.1, pull (pull d midTime) z.2) =
    W.toCollaredPiece.body.innerCollar (z.1, pull d (upper z.2))
  exact congrArg _ (Prod.ext rfl (Subtype.ext
    (by dsimp [pull,midTime,upper]; ring)))

variable [HasMovieOperations]

lemma collaredThrough_half (h : Inserted d (splice (idle K (decoratedTangle y)) a) w m) :
    CollaredThrough m (pull d midTime) := by
  obtain ⟨t₀, ht₀⟩ := eventually_endFilter.mp (finalSlice_often a)
  obtain ⟨t, ht⟩ := exists_gt t₀
  refine ⟨pull d (lower t), anti d (half_before t), fun u hu => ?_⟩
  obtain ⟨u, rfl⟩ := (range_pull d).ge (hu.trans (pull_lt ..))
  apply h.at_rest
  have p := splice_spec (idle K (decoratedTangle y)) a
  rcases tri_mid u with ⟨u,rfl⟩|rfl|⟨u,rfl⟩
  · exact p.timePullbackL.rest ((ht₀ _ ht).rest
      (lower_mono.lt_iff_lt.mp ((anti _).lt_iff_gt.mp hu)).le)
  · exact p.seam_rest
  · exact p.timePullbackU.rest (rest_idle ..)

lemma later_half (h : Inserted d (splice (idle K (decoratedTangle y)) a) w m)
    (j : Inserted d (splice b a) w v) :
    Inserted (pull d midTime) b m v := by
  have p := splice_spec (idle K (decoratedTangle y)) a
  have q := splice_spec b a
  refine ⟨h.collaredThrough_half, ?_, ?_, ?_⟩
  · funext z
    rw [← q.upper, ← j.frameData]
    unfold wallLook
    rw [upper_wall]
    exact (through (place_here (upperPlace (BoundaryChamber W)) z).smoothAt
      (wall_here W d _).smoothAt v.val.field).symm
  · rw [j.pins, h.pins, q.pins, p.pins, upper_wall, LabeledGerm.map_comp
        (V := CylinderMovie.cylinder (BoundaryChamber W)),
      show (idle K (decoratedTangle y)).val.labeledGerms = [] from rfl]
    simp only [List.map_append, List.map_map, List.map_nil, List.nil_append, List.append_assoc]
  · intro u hu
    by_cases hm : u ∈ range (reversedCollar W d)
    · obtain ⟨⟨z, t⟩, rfl⟩ := hm
      apply (cancel (wall_here ..)).mp
      change wallLook d _ _ = wallLook d _ _
      rw [j.frameData, h.frameData]
      rcases tri_mid t with ⟨t,rfl⟩|rfl|⟨t,rfl⟩
      · exact (cancel (place_here (lowerPlace (BoundaryChamber W)) (z, t))).mp
          (congrFun (q.lower.trans p.lower.symm) (z, t))
      · exact (q.seam z).trans (p.seam z).symm
      · exact (hu ⟨(z, t), congrFun (upper_wall d) (z, t)⟩).elim
    exact (j.out hm).trans (h.out hm).symm

end Inserted

variable [BallRealization] [HasMovieOperations]
open ActionConstruction

def movieAction (K : BallOperations) (h : PhaseMode) (W : Manifold.Collars.CompactPiece 3) :
    MovieAction K h W where
  push := action
  fill a _ _ h := h.exists_inserted a
  inserts := inserts
  degree {_ _ _ _ w v} i := i.degree_of_lc w.thick.lc v.thick.lc
  comp {x y z} b a w := by
    obtain ⟨_, hd⟩ := (collaredThrough w).exists
    obtain ⟨_, h⟩ := hd.exists_inserted (y := y) (splice (idle K (decoratedTangle y)) a)
    obtain ⟨_, j⟩ := hd.exists_inserted (y := z) (splice b a)
    rw [← inserts j, inserts (h.later_half j), inserts h, (idle_splice a).class_eq]

end

end OAI.Geometry.Skein.BoundaryAction
