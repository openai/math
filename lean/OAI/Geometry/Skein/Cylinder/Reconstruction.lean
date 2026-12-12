import OAI.Geometry.Skein.Cylinder.Gluing
import OAI.Geometry.Skein.DiskDensity.DiskFamilies

/-!
Restricting to the input rectangles and the exterior recovers a glued cylinder field. Compatible
ends determine how this reconstruction varies under interpolation.
-/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {h : PhaseMode} {ι : Type} {X : ι → Manifold.Collars.OrientedManifold 2}
  {Y : Manifold.Collars.OrientedManifold 2}
variable {k : ℕ} {P : OpenManifold k} {s : Set P.X}

/-- Take finitely many collars simultaneously. -/
theorem common_collar [Finite ι] (R : ι → ℝ → Prop)
    (hi : ∀ i, ∃ d < (1 : ℝ), ∀ d' ≥ d, R i d') :
    ∃ d, 0 < d ∧ d < 1 ∧ ∀ i, R i d := by
  have hr : ∀ᶠ x in 𝓝[<] (1 : ℝ), ∀ i, R i x := by
    rw [eventually_all]
    intro i
    obtain ⟨d, hd, h⟩ := hi i
    exact (eventually_nhdsWithin_of_eventually_nhds
      (eventually_mem_set.mpr (lt_mem_nhds hd))).mono fun _ hx => h _ hx.le
  have hs : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < x ∧ x < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds
      (eventually_mem_set.mpr (lt_mem_nhds zero_lt_one))).and self_mem_nhdsWithin
  obtain ⟨_, ⟨a, b⟩, c⟩ := (hs.and hr).exists
  exact ⟨_, a, b, c⟩

theorem pick_rect {Z : Manifold.Collars.OrientedManifold 2} (r : Rect Z Y)
    (b : Field (infiniteCylinder Y)) :
    pull (cylinder Z) r.placement.f (restrictBand b) = restrictBand
      (pull (infiniteCylinder Z) r.post.f b) :=
  (pull_comp (fun z => (place_here r.placement z).smoothAt)
    (fun _ => (bandIncl_here _).smoothAt) b).trans
    (pull_comp (fun _ => (bandIncl_here _).smoothAt) r.post.smooth b).symm

theorem pick_constantInTime {Z : Manifold.Collars.OrientedManifold 2} (r : Rect Z Y)
    (b : Field Y.toOpenManifold) :
    pull (infiniteCylinder Z) r.post.f (constantInTime b) = constantInTime
      (pull Z.toOpenManifold r.map.f b) :=
  (pull_comp r.post.smooth (fun _ => smoothAt_fst) b).trans
    (pull_comp (fun _ => smoothAt_fst)
      (fun x => (place_here r.map x).smoothAt) b).symm

namespace DisjointPlacements
open LittleDisks

variable (f : DisjointPlacements X Y)

def rect (i : ι) : Rect (X i) Y := ⟨f.e i, 1⟩

theorem rect_placement (i) : (f.rect i).placement.f = Prod.map (f.e i).f id :=
  funext fun _ => Prod.ext rfl (Subtype.ext (Homothety.one_f (E := ℝ) _))

theorem rect_post (i) : (f.rect i).post.f = Prod.map (f.e i).f id :=
  funext fun _ => Prod.ext rfl (Homothety.one_f (E := ℝ) _)

variable [Finite ι]

def boundary (a : ∀ i, Cylinder.Boundary h (X i)) : Cylinder.Boundary h Y where
  src := f.markedPoint (fun i => (a i).src)
  tgt := f.markedPoint (fun i => (a i).tgt)
  same := by rw [(markedPoint_eqs _ _).2,(markedPoint_eqs _ _).2]; simp only [fun i => (a i).same]

variable (a : ∀ i, Cylinder.Boundary h (X i))

theorem boundary_background (i) (x) :
    (f.boundary a).src.phases ((f.e i).f x) = (a i).src.phases x := by
  simp only [boundary, (markedPoint_eqs _ _).2, spread_read]

theorem pick_markedPoint (p : ∀ i, Endpoint h (X i)) (i) :
    pull (infiniteCylinder (X i)) (f.rect i).post.f (constantInTime (f.markedPoint p).field) =
      constantInTime (p i).field := by
  rw [pick_constantInTime]
  change constantInTime (pull _ (f.e i).f _) = _
  rw [← gaugePull_one (f.e i).f, markedPoint_read]

abbrev interpolate (v : ∀ i, Field (infiniteCylinder (X i))) :=
  glueMarks a (f.boundary a) f.rect 0 v

theorem pick_interpolate (v : ∀ i, Field (infiniteCylinder (X i))) (i) :
    pull (infiniteCylinder (X i)) (f.rect i).post.f (f.interpolate a v) = v i := by
  let := Fintype.ofFinite ι
  have root :
      pull (infiniteCylinder (X i)) (f.rect i).post.f (f.boundary a).sourceMark =
        (a i).sourceMark :=
    pick_markedPoint f (fun j => (a j).src) i
  rw [interpolate, glueMarks, zero_add, finsum_eq_sum_of_fintype,
    map_add, root, map_sum, Fintype.sum_eq_single i]
  · rw [Rect.push, OpenInclusion.pull_push, add_sub_cancel]
  · intro j h
    funext z
    apply pull_zero
    apply OpenInclusion.push_off
    rw [Rect.post_range]
    exact fun hx => (disjoint_left.mp (f.disjointImages h)) hx ⟨_, rfl⟩

theorem interpolate_zero (v : ∀ i, Field (infiniteCylinder (X i))) (i) {x}
    (h : v i x = 0) : f.interpolate a v ((f.e i).f x.1, x.2) = 0 := by
  rw [← show (f.rect i).post.f x = ((f.e i).f x.1, x.2) from congrFun (f.rect_post i) _]
  exact (pull_cancel (c := 0) ((f.rect i).post.smoothAt x).bij.2).mp
    (by rw [pick_interpolate, map_zero]; exact h)

theorem interpolate_off (v : ∀ i, Field (infiniteCylinder (X i))) {z} (hz : z.1 ∉ f.images) :
    f.interpolate a v z = 0 := by
  let := Fintype.ofFinite ι
  have root : (f.boundary a).sourceMark z = 0 :=
    pull_zero (markedPoint_off (fun i => (a i).src) hz).1
  rw [interpolate, glueMarks, zero_add, finsum_eq_sum_of_fintype,
    Pi.add_apply, root, zero_add, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => (f.rect i).post.push_off _
    (fun h => hz (mem_iUnion.mpr ⟨i, (Rect.post_range ..).mp h⟩))

theorem interpolate_constantInTime (v : ∀ i, Field (infiniteCylinder (X i)))
    (p : ∀ i, Endpoint h (X i))
    (t : ℝ)
    (hp : ∀ i x, v i (x, t) = gaugePull (infiniteCylinder (X i)) Prod.fst 1 (p i).field (x, t))
    (y : Y.X) :
    f.interpolate a v (y, t) = gaugePull (infiniteCylinder Y) Prod.fst 1 (f.markedPoint p).field
      (y, t) := by
  simp only [gaugePull_one] at hp ⊢

  by_cases hy : y ∈ f.images
  · obtain ⟨i, x, rfl⟩ := mem_iUnion.mp hy
    have e : (f.rect i).post.f (x, t) = ((f.e i).f x, t) := congrFun (f.rect_post i) _
    rw [← e, ← pull_cancel ((f.rect i).post.smoothAt (x, t)).bij.2, pick_interpolate]
    exact (hp i x).trans (congrFun (pick_markedPoint f p i).symm _)
  · exact (interpolate_off f a v hy).trans (pull_zero (markedPoint_off p hy).1).symm

theorem interpolate_constantEnds {v : ∀ i, Field (infiniteCylinder (X i))} {d}
    (h : ∀ i, ConstantEnds (a i) (v i) d) :
    ConstantEnds (f.boundary a) (f.interpolate a v) d :=
  ⟨fun z hz => interpolate_constantInTime f a v (fun i => (a i).src) z.2
     (fun i x => (h i).west (x, z.2) hz) z.1,
   fun z hz => interpolate_constantInTime f a v (fun i => (a i).tgt) z.2
     (fun i x => (h i).east (x, z.2) hz) z.1⟩

end DisjointPlacements

variable [Finite ι]

theorem extendedDecoration_phased {a : P.X → Cylinder.Boundary h Y}
    {x : ∀ p, ExtendedDecoration (a p)}
    (hx : ExtendedDecorationFamily P s x) :
    PhasedOn h P (infiniteCylinder Y) s (fun p => (a p).src.phases ∘ Prod.fst)
      (fun p => (x p).field) := by
  refine PhasedOn.mk ?_ hx.phaseCondition
  exact hx.boundary.src.regularBackground.comp
    (f := fun z : P.X × (infiniteCylinder Y).X => (z.1, z.2.1))
    (continuous_fst.prodMk continuous_snd.fst).continuousOn (fun _ => id)

namespace DisjointPlacementsFamily
variable {f : P.X → DisjointPlacements X Y}
variable {a : P.X → ∀ i, Cylinder.Boundary h (X i)}

omit [Finite ι] in
theorem rect (hf : DisjointPlacementsFamily P s f) (i) :
    RectFamily P s (fun p => (f p).rect i) := ⟨hf i, .const _⟩

variable [T2Space P.X]

theorem boundary (hf : DisjointPlacementsFamily P s f) (hs : IsCompact s)
    (ha : ∀ i, Cylinder.BoundaryFamily P s (fun p => a p i)) :
    Cylinder.BoundaryFamily P s (fun p => (f p).boundary (a p)) :=
  ⟨hf.markedPoint hs (fun i => (ha i).src), hf.markedPoint hs (fun i => (ha i).tgt)⟩

theorem interpolate (hf : DisjointPlacementsFamily P s f) (hs : IsCompact s)
    {x : ∀ p i, ExtendedDecoration (a p i)}
    (hx : ∀ i, ExtendedDecorationFamily P s (fun p => x p i)) :
    AdmissibleMarks P s (fun p => (f p).boundary (a p))
      (fun p => (f p).interpolate (a p) (fun i => (x p i).field)) := by
  let b p := (f p).boundary (a p)
  let u p i := (x p i).field
  let v p := (f p).interpolate (a p) (u p)
  change AdmissibleMarks P s b v
  have hg : ControlledOffImage P s f (fun p y => (b p).src.phases y = 1 ∧ ∀ t, v p (y, t) = 0) := by
    refine hf.controlledOffImage hs _ (fun p _ _ hy =>
      ⟨(DisjointPlacements.markedPoint_off _ hy).2, fun _ => DisjointPlacements.interpolate_off _ _ _ hy⟩) ?_
    intro i
    filter_upwards [(hx i).small, (hx i).boundary.src.trivialAtInfinity]
      with y hy hy' p hp
    exact ⟨((f p).boundary_background (a p) i y).trans (hy' p hp).1,
      fun t => DisjointPlacements.interpolate_zero (f p) (a p) (u p) i (x := (y, t)) (hy p hp t)⟩
  refine ⟨?_, hg.tail.mono (fun _ h p hp => (h p hp).2), ?_⟩
  · apply PhasedOn.phaseCondition
    rintro ⟨p, y, t⟩ hp
    by_cases hy : y ∈ (f p).images
    · obtain ⟨i, h⟩ := mem_iUnion.mp hy
      obtain ⟨z, ez⟩ := (((f p).rect i).post_range (y, t)).mpr h

      let F (w : P.X × (infiniteCylinder (X i)).X) := ((f w.1).rect i).post.f w.2
      have hfib : FiberwiseDiffeoAt P (infiniteCylinder (X i)) (infiniteCylinder Y) F s (p, z) :=
        ⟨hp, (hf.rect i).post _ hp, ((f p).rect i).post.smoothAt _⟩
      rw [← ez]
      refine (extendedDecoration_phased (hx i) (p, z) hp).pushforward hfib
        (funext fun _ => (f _).boundary_background _ i _) (funext fun q => ?_)
      exact (gaugePull_one ((f q).rect i).post.f (v q)).trans ((f q).pick_interpolate (a q) (u q) i)
    · have tnd : Tendsto (fun w : P.X × (infiniteCylinder Y).X => (w.1, w.2.1))
          (fiberNhds s (p, y, t)) (fiberNhds s (p, y)) :=
        (continuous_fst.prodMk continuous_snd.fst).continuousWithinAt.tendsto_nhdsWithin
          (fun _ => id)
      have he := tnd.eventually (hg.off hy)
      refine (phased_zero (G := infiniteCylinder Y) (p, y, t) hp).congr hp ?_ ?_
      · exact he.mono fun _ h => h.1.symm
      · exact he.mono fun _ h => (h.2 _).symm
  · obtain ⟨d, d₀, d₁, hd⟩ := common_collar
      (fun i d => ∀ p ∈ s, ConstantEnds (a p i) (u p i) d)
      (fun i => let ⟨_, _, h₁, h⟩ := (hx i).constantEnds
                ⟨_, h₁, fun _ e _ hp => (h _ hp).mono e⟩)
    exact ⟨d, d₀, d₁, fun p hp => (f p).interpolate_constantEnds _ fun i => hd i p hp⟩

end DisjointPlacementsFamily

theorem DisjointPlacementsFamily.respectsSupports {f : P.X → DisjointPlacements X Y}
    (hf : DisjointPlacementsFamily P s f)
    (a : P.X → ∀ i, Cylinder.Boundary h (X i)) :
    RespectsSupports P s a (fun p => (f p).boundary (a p)) (fun p => (f p).rect) 0 :=
  fun hg hs _ hx => DisjointPlacementsFamily.interpolate (fun i => (hf i).reparam hg) hs hx

namespace DisjointPlacements

variable (f : DisjointPlacements X Y) (a : ∀ i, Cylinder.Boundary h (X i))

theorem gluingData : GluingData a (f.boundary a) f.rect 0 1 where
  disjointImages i j hij := disjoint_left.mpr (by
    rintro y ⟨x, rfl⟩ ⟨z, h⟩
    exact disjoint_left.mp (f.disjointImages hij) ⟨_, rfl⟩
      ⟨z.1, show _ = ((f.rect i).placement.f x).1 from congrArg Prod.fst h⟩)
  phaseCompat i := by
    rw [show (f.boundary a).signature.phases ∘ (f.rect i).placement.f = (a i).signature.phases
      from funext fun _ => f.boundary_background ..]
    exact GaugeOn.refl
  fixedEnds hu := f.interpolate_constantEnds a hu
  read {u} _ i := (gaugePull_one _ _).trans
    ((pick_rect _ _).trans (congrArg restrictBand (f.pick_interpolate a u i)))
  realize x := AdmissibleMarks.point (DisjointPlacementsFamily.interpolate
    (f := fun _ => f) (fun i => PlacementFamily.const (f.e i))
    isCompact_singleton (x := fun _ => x) (fun i => .const _))

def op : Insertion (fun i => (a i).signature) (f.boundary a).signature :=
  (f.gluingData a).op (f.gluingData (fun i => (a i).forget)) (map_zero _)

theorem realizes : Realizes f.rect 0 (f.op a) :=
  (f.gluingData a).op_realizes (f.gluingData (fun i => (a i).forget)) (map_zero _)

theorem op_placement (i) : ((f.op a).placements i).f = Prod.map (f.e i).f id := f.rect_placement i

theorem act_interpolate (x : ∀ i, DecoratedTangle (a i).signature) :
    ((f.op a).insert x).flat.field = f.interpolate a (fun i => (x i).flat.field) :=
  (f.realizes a).act x

theorem act_off (x : ∀ i, DecoratedTangle (a i).signature) (y : (cylinder Y).X)
    (hy : y.1 ∉ f.images) :
    ((f.op a).insert x).field y = 0 := by
  rw [← restrictBand_act, act_interpolate]
  exact pull_zero (interpolate_off _ _ _ hy)

end DisjointPlacements

omit [Finite ι] in
theorem Realizes.forget {a : ∀ i, Cylinder.Boundary h (X i)} {b : Cylinder.Boundary h Y}
    {r : ∀ i, Rect (X i) Y} {K}
    {F : Insertion (fun i => (a i).signature) b.signature} (hF : Realizes r K F) :
    Realizes (a := fun i => (a i).forget) (b := b.forget) r 0 F.forget :=
  ⟨hF.bare, hF.bare⟩

theorem DisjointPlacements.op_forget (f : DisjointPlacements X Y)
    (a : ∀ i, Cylinder.Boundary h (X i)) :
    (f.op a).forget = f.op (fun i => (a i).forget) :=
  (f.realizes a).forget.unique (f.realizes _)

theorem DisjointPlacements.raw_off (f : DisjointPlacements X Y) (a : ∀ i, Cylinder.Boundary h (X i))
    (x : ∀ i, Undecorated (a i).signature) (y : (cylinder Y).X) (hy : y.1 ∉ f.images) :
    ((f.op a).insertRaw x).w y = 0 := by
  let u := fun i => unphasedDecoratedTangle (a i).signature.forget (x i)
  have H : ((f.op a).forget.insert u).field y = 0 := by
    rw [f.op_forget]
    exact DisjointPlacements.act_off _ _ _ y hy
  exact congrArg Fiber.frame H

theorem DisjointPlacementsFamily.op [T2Space P.X] {f : P.X → DisjointPlacements X Y}
    (hf : DisjointPlacementsFamily P s f) (hs : IsCompact s)
    {a : P.X → ∀ i, Cylinder.Boundary h (X i)}
    (ha : ∀ i, Cylinder.BoundaryFamily P s (fun p => a p i)) :
    InsertionFamilyOn P s (fun p => (f p).op (a p)) := by
  refine Realizes.family (fun p => (f p).realizes (a p)) ha (hf.boundary hs ha)
    hf.rect ?_ (hf.respectsSupports a) (hf.respectsSupports (fun p i => (a p i).forget))
  intro i
  rw [show (fun z : P.X × (cylinder (X i)).X =>
      ((f z.1).boundary (a z.1)).signature.phases (((f z.1).rect i).placement.f z.2)) =
    fun z => (a z.1 i).signature.phases z.2 from funext fun _ => DisjointPlacements.boundary_background ..]
  exact GaugeOn.refl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {D : Set E} {f : D → DisjointPlacements X Y} {a : D → ∀ i, Cylinder.Boundary h (X i)}

theorem DisjointPlacementsPiecewiseSmooth.op (hf : DisjointPlacementsPiecewiseSmooth f)
    (ha : ∀ i, BoundaryPiecewiseSmooth (fun p => a p i)) :
    InsertionPlot (fun p => (f p).op (a p)) := by
  rw [op_plotFilter]
  filter_upwards [disjointPlacements_plotFilter.mp hf, eventually_all.mpr
      (fun i => boundary_plotFilter.mp (ha i))]
    with q hf ha
  exact hf.op q.cp ha

namespace DisjointPlacements
variable (f : DisjointPlacements X Y)

theorem markedPoint_field (p : ∀ i, Endpoint h (X i)) :
    (f.markedPoint p).field = ∑ᶠ i, (OpenInclusion.place (f.e i)).push (p i).field := by
  let := Fintype.ofFinite ι
  funext y
  rw [finsum_eq_sum_of_fintype, Finset.sum_apply]
  by_cases hy : y ∈ f.images
  · obtain ⟨i, x, rfl⟩ := mem_iUnion.mp hy
    rw [Fintype.sum_eq_single i]
    · refine (pull_cancel ((OpenInclusion.place (f.e i)).smoothAt x).bij.2).mp ?_
      rw [OpenInclusion.pull_push]
      exact congrFun ((gaugePull_one _ _).symm.trans (f.markedPoint_read p i)) x
    · intro j h
      exact OpenInclusion.push_off _ _ (fun hy => disjoint_left.mp (f.disjointImages h) hy ⟨_, rfl⟩)
  · rw [(markedPoint_off p hy).1]
    exact (Finset.sum_eq_zero fun i _ => OpenInclusion.push_off _ _
        (fun e => hy (mem_iUnion.mpr ⟨i, e⟩))).symm

variable {κ : Type} {Z : κ → Manifold.Collars.OrientedManifold 2} {J : κ → Type} {k : ∀ j, J j → ι}

omit [Finite ι] in
theorem spread_subst (g : DisjointPlacements Z Y)
    (e : ∀ j, DisjointPlacements (fun x => X (k j x)) (Z j))
    (hk : InputPartition k)
    (he : ∀ j x, f.e (k j x) = ((e j).e x).comp (g.e j))
    {α : Type} (z : α) (p : ∀ i, (X i).X → α) :
    f.spread z p = g.spread z (fun j => (e j).spread z (fun x => p (k j x))) := by
  funext y
  by_cases hy : y ∈ f.images
  · obtain ⟨i, u, rfl⟩ := mem_iUnion.mp hy
    obtain ⟨j, x, rfl⟩ := hk.cover i
    rw [spread_read, he]
    exact ((g.spread_read _ _ _ _).trans ((e j).spread_read ..)).symm
  rw [spread_off hy]
  by_cases h : y ∈ g.images
  · obtain ⟨j, u, rfl⟩ := mem_iUnion.mp h
    rw [spread_read]
    refine (spread_off (?_ : u ∉ (e j).images) _ _).symm
    intro hu
    obtain ⟨x, a, rfl⟩ := mem_iUnion.mp hu
    exact hy (mem_iUnion.mpr ⟨k j x, a, by rw [he]; rfl⟩)
  · rw [spread_off h]

variable [Finite κ] [∀ j, Finite (J j)]

theorem markedPoint_subst (g : DisjointPlacements Z Y)
    (e : ∀ j, DisjointPlacements (fun x => X (k j x)) (Z j))
    (hk : InputPartition k)
    (he : ∀ j x, f.e (k j x) = ((e j).e x).comp (g.e j))
    (p : ∀ i, Endpoint h (X i)) :
    f.markedPoint p = g.markedPoint (fun j => (e j).markedPoint (fun x => p (k j x))) := by
  let := Fintype.ofFinite κ
  let := Fintype.ofFinite ι
  let : ∀ j, Fintype (J j) := fun _ => Fintype.ofFinite _
  apply PhasedTangle.Boundary.ext
  · simp only [markedPoint_field, finsum_eq_sum_of_fintype, map_sum]
    rw [← Fintype.sum_sigma']
    symm
    refine Fintype.sum_equiv (Equiv.ofBijective _ hk) _ _ ?_
    rintro ⟨j, x⟩
    change _ = (OpenInclusion.place (f.e (k j x))).push _
    rw [he]
    exact (OpenInclusion.push_seq _ _ _).symm
  · rw [(markedPoint_eqs f _).2, (markedPoint_eqs g _).2, spread_subst f g e hk he]
    exact congrArg (g.spread 1) (funext fun j => ((markedPoint_eqs (e j) _).2).symm)

theorem boundary_subst (g : DisjointPlacements Z Y)
    (e : ∀ j, DisjointPlacements (fun x => X (k j x)) (Z j))
    (hk : InputPartition k)
    (he : ∀ j x, f.e (k j x) = ((e j).e x).comp (g.e j))
    (a : ∀ i, Cylinder.Boundary h (X i)) :
    f.boundary a = g.boundary (fun j => (e j).boundary (fun x => a (k j x))) :=
  Cylinder.Boundary.ext
    (markedPoint_subst f g e hk he (fun i => (a i).src))
    (markedPoint_subst f g e hk he (fun i => (a i).tgt))

end DisjointPlacements

end

end OAI.Geometry.Skein.Cylinder

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {ι : Type} {X : ι → Manifold.Collars.OrientedManifold 2}
  {Y : Manifold.Collars.OrientedManifold 2} {h : PhaseMode}
variable {m : DisjointPlacements X Y}

namespace DisjointPlacements

lemma embedded (m : DisjointPlacements X Y) (i) : IsOpenEmbedding (m.e i).f :=
  .of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr fun x => (place_here (m.e i) x).continuous)
    (m.e i).inj
    (IsOpenMap.of_nhds_le (fun x => (place_here (m.e i) x).map.symm.le))

lemma total_closed (t : DiskDensity.Total m) (i) : IsClosed (range (m.e i).f) := by
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr (fun y hy => ?_))
  obtain ⟨j, x, rfl⟩ := t y
  have ne : j ≠ i := by rintro rfl; exact hy ⟨x,rfl⟩
  exact mem_of_superset ((m.embedded j).isOpen_range.mem_nhds (mem_range_self x))
    (fun _ h => disjoint_left.mp (m.disjointImages ne) h)

lemma total_tends (t : DiskDensity.Total m) (i) :
    Tendsto (m.e i).f (cocompact _) (cocompact _) :=
  (show IsClosedEmbedding (m.e i).f from
    ⟨(m.embedded i).isEmbedding, total_closed t i⟩).tendsto_cocompact

lemma read_L [Finite ι] (m : DisjointPlacements X Y) (d : ∀ i, Endpoint h (X i)) (i) :
    (m.markedPoint d).phases ∘ (m.e i).f = (d i).phases := by
  rw [(m.markedPoint_eqs d).2]
  exact funext fun _ => m.spread_read ..

lemma markedPoint_injective [Finite ι] (m : DisjointPlacements X Y) :
    Injective (m.markedPoint (h := h)) := by
  intro c d e
  exact funext fun i => PhasedTangle.Boundary.ext
    ((m.markedPoint_read c i).symm.trans (e.symm ▸ m.markedPoint_read d i))
    ((m.read_L c i).symm.trans (e.symm ▸ m.read_L d i))

private lemma extracted (t : DiskDensity.Total m) (d : Endpoint h Y) (i) :
    ∃ c : Endpoint h (X i), c.field = gaugePull (X i).toOpenManifold (m.e i).f 1 d.field ∧
      c.phases = d.phases ∘ (m.e i).f := by
  let cw := BoundaryFamilyOn.const (P := straightR) (s := univ) d
  refine PhasedOn.mkMarkedPoint (P := straightR) (s := univ)
    (a := fun _ => gaugePull (X i).toOpenManifold (m.e i).f 1 d.field)
    (L := fun _ => d.phases ∘ (m.e i).f)
    (PhasedOn.mk (?_) (fun z hz =>
      phaseAt_fixed cw.compatible hz (place_here (m.e i) z.2).smoothAt
        (place_here (m.e i) z.2).bij.2))
    ?_ (0 : ℝ) trivial
  · exact d.regularBackground.comp (((m.embedded i).continuous.comp continuous_snd).continuousOn)
      (mapsTo_univ ..)
  · exact ((total_tends t i).eventually d.trivialAtInfinity).mono (fun _ hx _ _ =>
      ⟨hx.1, pullField_blank hx.2⟩)

variable [Finite ι]

lemma markedPoint_bijective (t : DiskDensity.Total m) :
    Bijective (m.markedPoint (h := h)) := by
  refine ⟨m.markedPoint_injective, fun d => ?_⟩
  choose c e l using extracted t d
  refine ⟨c, PhasedTangle.Boundary.ext (funext (fun y => ?_)) (funext (fun y => ?_))⟩
  · obtain ⟨i, x, rfl⟩ := t y
    exact (gaugePull_cancel (place_here (m.e i) x).bij.2).mp
      (congrFun ((m.markedPoint_read c i).trans (e i)) x)
  · obtain ⟨i, x, rfl⟩ := t y
    exact congrFun ((m.read_L c i).trans (l i)) x

lemma boundary_injective (m : DisjointPlacements X Y) : Injective (m.boundary (h := h)) :=
  fun _ _ e => funext fun i => Cylinder.Boundary.ext
    (congrFun (m.markedPoint_injective (congrArg Boundary.src e)) i)
    (congrFun (m.markedPoint_injective (congrArg Boundary.tgt e)) i)

lemma boundary_bijective (t : DiskDensity.Total m) :
    Bijective (m.boundary (h := h)) := by
  refine ⟨m.boundary_injective, fun b => ?_⟩
  obtain ⟨c, ec⟩ := (markedPoint_bijective t).2 b.src
  obtain ⟨d, ed⟩ := (markedPoint_bijective t).2 b.tgt
  exact ⟨(fun i => ⟨c i, d i, by
    rw [← m.read_L d i, ← m.read_L c i, ec, ed, b.same]⟩), Cylinder.Boundary.ext ec ed⟩

variable {a : ∀ i, Cylinder.Boundary h (X i)}

private lemma post_L (m : DisjointPlacements X Y) (a : ∀ i, Cylinder.Boundary h (X i)) (i) :
    ((m.boundary a).src.phases ∘ Prod.fst) ∘ (m.rect i).post.f = (a i).src.phases ∘ Prod.fst :=
  funext fun _ => m.boundary_background ..

private def extract (t : DiskDensity.Total m) (F : ExtendedDecoration (m.boundary a)) (i) :
    ExtendedDecoration (a i) where
  field := pull _ (m.rect i).post.f F.field
  phaseCondition z := by
    rw [← m.post_L a i, ← gaugePull_one]
    exact (F.phaseCondition _).pull ((m.rect i).post.smoothAt z).smoothAt
      (.of_forall fun _ => trivial)
      .refl (fun hy => ((F.phaseCondition _).regularFrame.surjective hy).comp ((m.rect i).post.smoothAt z).bij.2)
  small := ((total_tends t i).eventually F.small).mono
    (fun _ hx r => pull_zero (hx _))
  constantEnds := by
    obtain ⟨d, h, k, s⟩ := F.constantEnds
    have r (z) : ((m.rect i).post.f z).2 = z.2 := by rw [m.rect_post]; rfl
    refine ⟨d, h, k, ?_, ?_⟩
    · intro z hz
      have q := s.west ((m.rect i).post.f z) (by rw [r]; exact hz)
      rw [gaugePull_one] at q ⊢
      exact (pull_mono q).trans (congrFun (m.pick_markedPoint (fun j => (a j).src) i) z)
    · intro z hz
      have q := s.east ((m.rect i).post.f z) (by rw [r]; exact hz)
      rw [gaugePull_one] at q ⊢
      exact (pull_mono q).trans (congrFun (m.pick_markedPoint (fun j => (a j).tgt) i) z)

private lemma total_interpolate (t : DiskDensity.Total m) (F : ExtendedDecoration (m.boundary a)) :
    m.interpolate a (fun i => (extract t F i).field) = F.field := by
  funext z
  obtain ⟨i, k⟩ := t z.1
  obtain ⟨x, rfl⟩ := ((m.rect i).post_range z).mpr k
  rw [← pull_cancel ((m.rect i).post.smoothAt x).bij.2, m.pick_interpolate]
  rfl

lemma act_bijective (t : DiskDensity.Total m) (a : ∀ i, Cylinder.Boundary h (X i)) :
    Bijective (m.op a).insert := by
  constructor
  · intro x y e
    exact funext fun i => DecoratedTangle.ext
      (by rw [← (m.op a).pull_insert, ← (m.op a).pull_insert, e])
  · intro x
    refine ⟨(fun i => (extract t x.flat i).act), (ExtendedDecoration.equiv _).symm.injective
      (ExtendedDecoration.ext (?_))⟩
    refine (m.act_interpolate ..).trans ?_
    simp only [ExtendedDecoration.act_extendedDecoration]
    exact total_interpolate t _

end DisjointPlacements

end

end OAI.Geometry.Skein.Cylinder

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle CylinderReparam

variable {h : PhaseMode} {ι : Type} {X : ι → Manifold.Collars.OrientedManifold 2}
  {Y : Manifold.Collars.OrientedManifold 2}
variable {a : ∀ i, Cylinder.Boundary h (X i)} {b : Cylinder.Boundary h Y}
variable {r : ∀ i, Rect (X i) Y} {K : Field (infiniteCylinder Y)}
variable {F : Insertion (fun i => (a i).signature) b.signature}

private theorem push_same_outer {Z : Manifold.Collars.OrientedManifold 2} (j : Rect Z Y)
    {p q : Field (infiniteCylinder Z)} (h : ∀ z, z.2 ∉ Band → p z = q z)
    {y : (infiniteCylinder Y).X} (hy : y.2 ∉ Band) :
    j.push p y = j.push q y := by
  by_cases e : y ∈ range j.post.f
  · obtain ⟨z, rfl⟩ := e
    exact j.post.push_mono (h z fun hz =>
      hy (j.placement.f (z.1, ⟨_, hz⟩)).2.prop)
  · exact (j.post.push_off _ e).trans (j.post.push_off _ e).symm

variable [Finite ι]
variable {u v : ∀ i, Field (infiniteCylinder (X i))}

theorem glueMarks_fixedEnds_transfer
    (hu : ∀ i, FixedEnds (a i) (u i)) (hv : ∀ i, FixedEnds (a i) (v i))
    (h : FixedEnds b (glueMarks a b r K v)) :
    FixedEnds b (glueMarks a b r K u) := by
  let := Fintype.ofFinite ι
  have same (y : (infiniteCylinder Y).X) (hy : y.2 ∉ Band) :
      glueMarks a b r K u y = glueMarks a b r K v y := by
    simp only [glueMarks, finsum_eq_sum_of_fintype, Pi.add_apply, Finset.sum_apply]
    refine congrArg (fun t => b.sourceMark y + (K y + t)) (Finset.sum_congr rfl ?_)
    intro i _
    apply push_same_outer _ _ hy
    intro z hz
    rw [Pi.sub_apply, Pi.sub_apply, same_fixedEnds (hu i) (hv i) z hz]
  exact ⟨fun y hy => (same y fun hz => hz.1.not_ge hy).trans (h.west y hy),
    fun y hy => (same y fun hz => hz.2.not_ge hy).trans (h.east y hy)⟩

theorem glueMarks_read_transfer
    (hp : ∀ i, F.placements i = (r i).placement)
    (hu : ∀ i, FixedEnds (a i) (u i)) (hv : ∀ i, FixedEnds (a i) (v i)) (i : ι)
    (h : gaugePull (cylinder (X i)) (F.placements i).f (F.gauges i)
        (restrictBand (glueMarks a b r K v)) = restrictBand (v i)) :
    gaugePull (cylinder (X i)) (F.placements i).f (F.gauges i)
      (restrictBand (glueMarks a b r K u)) = restrictBand (u i) := by
  let := Fintype.ofFinite ι
  apply sub_left_inj (a := restrictBand (v i)) |>.mp
  nth_rw 1 [← h]
  rw [gaugePull_sub, hp, ← map_sub restrictBand (glueMarks a b r K u)]
  rw [glueMarks, glueMarks, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
  simp only [finsum_eq_sum_of_fintype]
  rw [← Finset.sum_sub_distrib, map_sum, map_sum, Fintype.sum_eq_single i]
  · rw [pick_rect, Rect.push, map_sub (pull _ _), OpenInclusion.pull_push, OpenInclusion.pull_push,
        sub_sub_sub_cancel_right, map_sub]
  · intro j hj
    funext z
    apply pull_zero
    apply pull_zero
    rw [Pi.sub_apply, sub_eq_zero]
    apply Rect.push_same
    · intro w hw; rw [Pi.sub_apply, Pi.sub_apply, same_fixedEnds (hu j) (hv j) w hw]
    rw [← hp j, ← hp i]
    exact fun h => disjoint_left.mp (F.disjoint_ranges hj) h ⟨_, rfl⟩

theorem GluingFormula.of_sample
    (hp : ∀ i, F.placements i = (r i).placement)
    (x : ∀ i, DecoratedTangle (a i).signature)
    (hx : (F.insert x).flat.field = glueMarks a b r K (fun i => (x i).flat.field)) :
    GluingFormula r K F := by
  have rx i := (x i).flat.fixedEnds
  have rr : FixedEnds b (glueMarks a b r K (fun i => (x i).flat.field)) := by
    rw [← hx]; exact (F.insert x).flat.fixedEnds
  have RD (u : ∀ i, Field (infiniteCylinder (X i))) (hu : ∀ i, FixedEnds (a i) (u i)) (i : ι) :
      gaugePull (cylinder (X i)) (F.placements i).f (F.gauges i) (restrictBand (glueMarks a b r K u)) = restrictBand (u i) :=
    glueMarks_read_transfer hp hu rx i (by rw [← hx, restrictBand_act, restrictBand_act]; exact F.pull_insert x i)
  refine ⟨hp, fun y => ?_, fun hu => glueMarks_fixedEnds_transfer hu rx rr, RD _⟩
  have ry i := (y i).flat.fixedEnds
  refine fixedEnds_ext ?_ (glueMarks_fixedEnds_transfer ry rx rr) ?_
  · exact (F.insert y).flat.fixedEnds
  rw [restrictBand_act]
  funext z
  by_cases hz : z ∈ ⋃ i, range (F.placements i).f
  · obtain ⟨i, w, rfl⟩ := mem_iUnion.mp hz
    apply (gaugePull_cancel (g := F.gauges i) ((place_here (F.placements i) w).bij.2)).mp
    exact congrFun ((F.pull_insert y i).trans ((RD _ ry i).trans (restrictBand_act _)).symm) w
  · rw [F.insert_eq_off y x hz, ← restrictBand_act, hx]
    simp only [hp] at hz
    exact glueMarks_off rx ry hz

theorem Realizes.of_sample
    (hp : ∀ i, F.placements i = (r i).placement)
    (x : ∀ i, DecoratedTangle (a i).signature)
    (hx : (F.insert x).flat.field = glueMarks a b r K (fun i => (x i).flat.field))
    (hk : forgetPhase K = 0) :
    Realizes r K F := by
  refine ⟨GluingFormula.of_sample hp x hx,
    GluingFormula.of_sample hp (fun i => (x i).forget) ?_⟩
  rw [Insertion.forget_decoratedTangle]
  simp only [← extendedDecoration_forget, ExtendedDecoration.forget_field]
  rw [hx, forgetPhase_glueMarks, hk]

end

end OAI.Geometry.Skein.Cylinder
