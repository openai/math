import OAI.Geometry.Skein.Projection.Subdivision
import OAI.Geometry.Skein.TangleMovie.RegularEndTransfer

/-!
Regular projections outside a bounded strip and compactness on bounded strips suffice for the local
tiling and deformation lemmas.
-/

namespace OAI.Geometry.Skein.TangleMovie.RegularEnds

noncomputable section

open Set Filter
open scoped _root_.Topology ContDiff

open Projection

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

/-- Solid at p,t for long-range tangles. -/
structure RegularSlice (σ : J→FramedSurface) (p : J) (t : ℝ) : Prop where
  upperCompactFiber (x : ℝ) : UpperCompactFiberAt (framedSlices σ) (p, t) x
  rank (v : Space) (e : (t, v) ∈ (σ p).support) : Function.Surjective ((σ p).conormal (t, v))
  implicitSurface (v : Space) (e : (t, v) ∈ (σ p).support) : locallyImplicitSurface σ p (t, v)
  regular_ends : ∃ M, ∀ᶠ u in 𝓝 (p,t), ∀ x:ℝ, M ≤ |x| →
    RegularFiber ((σ u.1).slice u.2).curve x

open scoped RegularEndTransfer
regular_end_substitution Projection.RegularSlice => RegularEnds.RegularSlice
regular_end_substitution Projection.RegularSlice.rank => RegularEnds.RegularSlice.rank
regular_end_substitution Projection.RegularSlice.implicitSurface =>
  RegularEnds.RegularSlice.implicitSurface
regular_end_substitution Projection.RegularSlice.upperCompactFiber =>
  RegularEnds.RegularSlice.upperCompactFiber

transfer_to_regular_ends Projection.RegularSlice.genericFiberAt => RegularSlice.genericFiberAt
transfer_to_regular_ends Projection.RegularSlice.exists_stableGraphs =>
  RegularSlice.exists_stableGraphs
transfer_to_regular_ends Projection.RegularSlice.continuousAt_orderedPoint =>
  RegularSlice.continuousAt_orderedPoint

transfer_to_regular_ends Projection.RegularSlab => RegularSlab
transfer_to_regular_ends Projection.RegularSlab.exists_boundaryStrands =>
  RegularSlab.exists_boundaryStrands

variable {σ : J→FramedSurface} {p : J} {t a b l r : ℝ}

lemma RegularSlice.locallyCompact_strip (h : RegularEnds.RegularSlice σ p t) (l r : ℝ) :
    UpperCompactAt (fun q=>{v:Space|v.1∈ Icc l r ∧ v ∈ (framedSlices σ q).support}) (p,t) :=
  UpperCompactAt.around isCompact_Icc (h := fun x _ => h.upperCompactFiber x)

lemma RegularSlab.compact_rectangle (h : RegularEnds.RegularSlab σ p a b) :
    UpperCompactAt (fun q => (σ q).rectangle a b l r) p := by
  convert UpperCompactAt.around isCompact_Icc (h := fun t u => (h t u).locallyCompact_strip l r)
    using 1
  ext q v
  simp [FramedSurface.rectangle, FramedSurface.slab, framedSlices, FramedSurface.slice]
  tauto

regular_end_substitution Projection.RegularSlab.compact_rectangle =>
  RegularEnds.RegularSlab.compact_rectangle

lemma RegularSlice.of_compact (h : Projection.RegularSlice σ p t) :
    RegularEnds.RegularSlice σ p t := by
   refine ⟨h.upperCompactFiber, h.rank, h.implicitSurface, ?_⟩
   obtain ⟨M, k⟩ := (Metric.isBounded_iff_subset_ball (0 : ℝ)).mp
     (h.upperCompact.compact.image continuous_fst).isBounded
   refine ⟨M, (h.upperCompact.eventually_subset (Metric.isOpen_ball.preimage continuous_fst)
     (image_subset_iff.mp k)).mono fun z m x e => ?_⟩
   let A : Lee.Diagram.OrientedBoundary := ⟨0, Fin.elim0⟩
   refine ⟨A, Fin.elim0, Set.ext fun v => iff_of_false ?_ (by rintro ⟨i, -⟩;exact Fin.elim0 i), fun {i} => Fin.elim0 i, fun i => Fin.elim0 i⟩
   intro u
   have k := m (a := (x, v)) u
   rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at k
   exact e.not_gt k

lemma RegularSlab.of_compact (h : Projection.RegularSlab σ p a b) :
    RegularEnds.RegularSlab σ p a b :=
   fun _ i => .of_compact (h _ i)

end

end OAI.Geometry.Skein.TangleMovie.RegularEnds

namespace OAI.Geometry.Skein.TangleMovie.RegularEnds

open Set Filter
open scoped _root_.Topology ContDiff

open Projection

open scoped RegularEndTransfer

noncomputable section

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    {σ : J→FramedSurface} {p : J} {a b l r t x : ℝ}

lemma RegularSlice.locallyCompact_verticalFiber (s : RegularEnds.RegularSlice σ p t) (x : ℝ) :
    UpperCompactAt (fun y : TransversePlane => (σ p).support∩timeX ⁻¹' {y}) (t, x) := by

    let e : (TransversePlane×TransversePlane)→SpaceTime := fun w => (w.1.1, w.1.2, w.2)
    have E (y : TransversePlane) : (σ p).support∩timeX ⁻¹' {y} =
        (fun z => e (y, z)) '' (σ p).fiber y.1 y.2 := by
      apply le_antisymm
      · rintro ⟨u, v, z⟩ ⟨m, r⟩
        have : (u, v) = y := r
        subst y;exact ⟨z, m, rfl⟩
      rintro _ ⟨z, m, rfl⟩
      exact ⟨m, rfl⟩

    have c : Continuous e := continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
    have F : UpperCompactAt (fun y : TransversePlane => (σ p).fiber y.1 y.2) (t, x) :=
      UpperCompactAt.back (s := fun _v : ((J×ℝ)×ℝ) => (σ _v.1.1).fiber _v.1.2 _v.2) (d := (t, x)) (fun y : TransversePlane => ((p, y.1), y.2))
         ((continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd) (s.upperCompactFiber x)

    constructor
    · exact E (t, x) ▸ F.compact.image (c.comp (continuous_const.prodMk continuous_id))
    intro U o k
    rw [E, image_subset_iff] at k
    exact (F.through (P := fun y z => e (y, z) ∈ U)
      (fun z i => (c.continuousAt.eventually (o.eventually_mem (k i))).mono
        fun _ m _ => m)).mono fun y d => E y ▸ image_subset_iff.mpr d

lemma locally_thin [FiniteDimensional ℝ J] {σ : J→FramedSurface} {p : J} {t x : ℝ}
    (h : RegularEnds.RegularSlice σ p t) (n : ((σ p).fiber t x).Countable)
   (v : ∀z ∈ (σ p).fiber t x, Visible ((σ p).conormal (t, x, z))) :
   ∃U∈𝓝 t, ∃V∈𝓝 x, ∀ a b l r, Icc a b ⊆ U → Icc l r ⊆ V →
       AdmitsProjection (σ p) a b l r := by
    let S := fun y : TransversePlane => timeX ⁻¹' {y}
    let K := (σ p).support ∩ S (t, x)
    have e {w : SpaceTime} (i : w ∈ K) : (t, x, w.2.2) = w :=
      (Prod.ext (x := (t, (x, w.2.2))) (show t = w.1 from congrArg Prod.fst (show (w.1, w.2.1) = (t, x) from i.2).symm)
        (Prod.ext (congrArg Prod.snd (show (w.1, w.2.1) = (t, x) from i.2).symm) rfl))

    have m {w:SpaceTime} (i:w∈K) : (t,x,w.2.2)∈(σ p).support:=by rw [e i]; exact i.1
    have r : K.Countable :=
       (n.image fun y : TransversePlane => (t, x, y)).mono (show K ⊆ (fun y : TransversePlane => (t, x, y)) '' (σ p).fiber t x from fun _ a => ⟨_, m a, e a⟩)
    obtain ⟨d, q, g⟩ := exists_projection (K := K) (fun z => (σ p).conormal z.1)
      (fun i => by rw [←e i.prop];exact h.rank _ (m i.prop))
      r (fun i => by rw [←e i.prop];exact v _ (m i.prop))

    obtain ⟨A, g, j, k⟩ := eventually_embeds (σ := σ) continuousAt_const
      (h.locallyCompact_verticalFiber x)
      (fun _ i => show locallyImplicitSurface _ _ _ by rw [←e i];exact h.implicitSurface _ (m i))
      (show EmbedsOn (σ p) _ d.projection from ⟨fun _ m => q ⟨_, m⟩, g⟩)
    obtain ⟨B, u, C, o, b⟩ := mem_nhds_prod_iff.mp g
    refine ⟨B, u, C, o, fun a s l r w h => ⟨d, ?_, ?_⟩⟩
    · exact fun y m => j _ (b ⟨w m.2.1, h m.2.2⟩) y ⟨m.1, rfl⟩
    exact fun y m z p => k _ (b ⟨w m.2.1, h m.2.2⟩) y ⟨m.1, rfl⟩
          _ (b ⟨w p.2.1, h p.2.2⟩) z ⟨p.1, rfl⟩ rfl

regular_end_substitution Projection.locally_thin => RegularEnds.locally_thin

lemma RegularSlice.eventually_timeTransverse {l r t : ℝ} {σ : J→FramedSurface} {p : J}
    (n : RegularEnds.RegularSlice σ p t)
     (k : (σ p).timeTransverse t l r) : ∀ᶠ q in 𝓝 p, (σ q).timeTransverse t l r := by
  have g :=
    (n.locallyCompact_strip l r).back (fun y => (y, t)) (continuousAt_id.prodMk continuousAt_const)
      (d := p)
  let R := fun (w : J×Space) (v : SurfaceFrame) => Transverse ((σ w.1).conormal (t, w.2)) v
  have f := g.through (P := fun q v => R (q, v) timeX ∨ R (q, v) timeY) (by
    intro v y
    have w (s : SurfaceFrame) (j : R (p, v) s) :
        ∀ᶠ z in 𝓝 (p, v), (t, z.2) ∈ (σ z.1).support → R z s :=
       (continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd)).eventually
          (eventually_transverse y.2 (n.implicitSurface _ y.2) j)
    exact (k _ y.2 y.1).elim
      (fun h => (w _ h).mono fun _ e i => .inl (e i.2))
      (fun h => (w _ h).mono fun _ e i => .inr (e i.2)))
  exact f.mono fun _ b _ i m => b _ ⟨m, i⟩

regular_end_substitution Projection.RegularSlice.eventually_timeTransverse =>
  RegularEnds.RegularSlice.eventually_timeTransverse

end

/- Lifting to `RegularEnds.RegularSlice`. -/
transfer_to_regular_ends Projection.eventually_thin => eventually_thin
transfer_to_regular_ends Projection.exists_convexChart => exists_convexChart
transfer_to_regular_ends Projection.mem_interior_image => mem_interior_image
transfer_to_regular_ends Projection.closure_interior_image => closure_interior_image
transfer_to_regular_ends Projection.frontier_image => frontier_image
transfer_to_regular_ends Projection.finite_color_representatives => finite_color_representatives
transfer_to_regular_ends Projection.rectangleEulerCount => rectangleEulerCount

transfer_to_regular_ends Projection.RegularSlice.locally_coloredSlice =>
  RegularSlice.locally_coloredSlice
transfer_to_regular_ends Projection.eventually_coloredSlice => eventually_coloredSlice
transfer_to_regular_ends Projection.eventually_horizontalReading => eventually_horizontalReading
transfer_to_regular_ends Projection.BoundaryReadings.eventually_boundaryReadings =>
  BoundaryReadings.eventually_boundaryReadings
transfer_to_regular_ends Projection.BoundaryReadings.eventually_extendsPair_eq =>
  BoundaryReadings.eventually_extendsPair_eq
transfer_to_regular_ends Projection.RealizesMap.eventually_realizesMap =>
  RealizesMap.eventually_realizesMap
transfer_to_regular_ends Projection.RegularSlab.part => RegularSlab.part
transfer_to_regular_ends Projection.TiledMap.locally_constant => TiledMap.locally_constant
transfer_to_regular_ends Projection.TiledMap.exists_single => TiledMap.exists_single
transfer_to_regular_ends Projection.TiledMap.split_horizontal => TiledMap.split_horizontal
transfer_to_regular_ends Projection.TiledMap.split_vertical => TiledMap.split_vertical
transfer_to_regular_ends Projection.TiledMap.unique => TiledMap.unique
transfer_to_regular_ends Projection.exists_tiling_of_thin => exists_tiling_of_thin
transfer_to_regular_ends Projection.RegularSlice.eventually_regularFiber =>
  RegularSlice.eventually_regularFiber
transfer_to_regular_ends Projection.locally_tileable => locally_tileable
transfer_to_regular_ends Projection.exists_tiling => exists_tiling

end OAI.Geometry.Skein.TangleMovie.RegularEnds

/-! ## Perturbing `RegularEnds.RegularSlice` -/

namespace OAI.Geometry.Skein.TangleMovie.RegularEnds

noncomputable section
open Projection
open Set Filter Function
open scoped Classical _root_.Topology ContDiff

open scoped RegularEndTransfer

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {σ : J→FramedSurface} {p : J} {t a b : ℝ}

lemma RegularSlice.framedLocus {p : J} {t : ℝ} {σ : J→FramedSurface}
    (h : RegularEnds.RegularSlice σ p t) (v : Space) :
    FramedLocus.RegularAt (framedLocus ∘ σ) p (t, v) := by
  refine ⟨fun i => ?_, h.rank v, h.implicitSurface v⟩
  exact ((((continuousAt_fst.prodMk continuousAt_snd.fst).prodMk continuousAt_snd.snd.fst).prodMk
    continuousAt_snd.snd.snd (x := (p, t, v)))).eventually
    ((h.upperCompactFiber _).absent (x := v.2) i)

regular_end_substitution Projection.RegularSlice.framedLocus => RegularEnds.RegularSlice.framedLocus

lemma RegularSlice.pull {p : Y} {r : Y→J} (c : SmoothNear r p)
    (s : RegularEnds.RegularSlice σ (r p) t) : RegularEnds.RegularSlice (σ ∘ r) p t := by
  have u := fun v : Space => (s.framedLocus v).pull c
  have w : ContinuousAt (fun x : Y×ℝ => (r x.1, x.2)) (p, t) :=
    (c.self_of_nhds.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
  exact ⟨fun x => (s.upperCompactFiber x).back
    (fun z : (Y×ℝ)×ℝ => ((r z.1.1, z.1.2), z.2)) ((w.comp (x := ((p, t), x)) continuousAt_fst).prodMk continuousAt_snd (x := ((p, t), x))),
    fun v => (u v).rank, fun v => (u v).form,
    s.regular_ends.elim fun M e => ⟨M, w.eventually e⟩⟩

regular_end_substitution Projection.RegularSlice.pull => RegularEnds.RegularSlice.pull

lemma RegularSlice.germ {τ : J→FramedSurface} (h : RegularEnds.RegularSlice σ p t)
    (s : σ=ᶠ[𝓝 p] τ) :
    RegularEnds.RegularSlice τ p t := by
  refine ⟨fun x => ⟨?_, fun {U} o i => ?_⟩, by simpa only [s.self_of_nhds] using h.rank, ?_, ?_⟩
  · simpa only [framedSlices, s.self_of_nhds] using (h.upperCompactFiber x).compact
  · exact ((continuousAt_fst.fst (x := ((p, t), x))|>.eventually s).and
        ((h.upperCompactFiber x).eventually_subset o (by simpa only [framedSlices,s.self_of_nhds] using i))).mono
     fun z ⟨w,l⟩=>by simpa only [framedSlices,w] using l
  · intro v x
    obtain ⟨g, n, o, m⟩ := h.implicitSurface _ (s.self_of_nhds.symm ▸ x)
    have q : ∀ᶠ z in 𝓝 (p, t, v), σ z.1 = τ z.1 := (continuousAt_fst (p := (p, t, v))).eventually s
    exact ⟨g, n, (q.and o).mono fun _ e => e.1 ▸ e.2,
          (q.and m).mono fun _ e => e.1 ▸ e.2⟩
  obtain ⟨M, e⟩ := h.regular_ends
  exact ⟨M, ((continuousAt_fst (p := (p, t))|>.eventually s).and e).mono fun _ ⟨w, k⟩ => w ▸ k⟩

regular_end_substitution Projection.RegularSlice.germ => RegularEnds.RegularSlice.germ

structure RegularMovie (σ : J→FramedSurface) (p : J) (a b : ℝ) : Prop where
  regularSlab : RegularEnds.RegularSlab σ p a b
  time_lt : a < b
  regular_start : (σ p).genericSlice a
  regular_end : (σ p).genericSlice b

regular_end_substitution Projection.RegularMovie => RegularEnds.RegularMovie
regular_end_substitution Projection.RegularMovie.mk => RegularEnds.RegularMovie.mk
regular_end_substitution Projection.RegularMovie.regularSlab => RegularEnds.RegularMovie.regularSlab
regular_end_substitution Projection.RegularMovie.span => RegularEnds.RegularMovie.time_lt
regular_end_substitution Projection.RegularMovie.begin => RegularEnds.RegularMovie.regular_start
regular_end_substitution Projection.RegularMovie.end_ => RegularEnds.RegularMovie.regular_end

transfer_to_regular_ends Projection.RegularMovie.pull => RegularMovie.pull
def movieCondition (a b : ℝ) : PathCondition FramedSurface where
  valid σ p := RegularEnds.RegularMovie σ p a b
  germ e t := ⟨fun i j => (t.regularSlab i j).germ e, t.time_lt, e.self_of_nhds ▸ t.regular_start, e.self_of_nhds ▸ t.regular_end⟩
  reparam c v := v.pull c
regular_end_substitution Projection.movieCondition => RegularEnds.movieCondition
abbrev AdmissibleMovie (W : FramedSurface) (a b : ℝ) :=
  (RegularEnds.movieCondition a b).Admissible W
regular_end_substitution Projection.AdmissibleMovie => RegularEnds.AdmissibleMovie

lemma RegularSlice.of_framedLocus (s : ∀v, FramedLocus.RegularAt (Projection.framedLocus ∘ σ) p (t, v))
    (b : ∀x : ℝ, ∃K : Set TransversePlane, IsCompact K ∧ ∀ᶠ z in 𝓝 ((p, t), x),
                           (σ z.1.1).fiber z.1.2 z.2 ⊆ K)
    (e:∃ M, ∀ᶠ u in 𝓝 (p,t), ∀ x:ℝ, M ≤ |x| →
      RegularFiber ((σ u.1).slice u.2).curve x) :
    RegularEnds.RegularSlice σ p t := by
   refine ⟨fun x => UpperCompactAt.of_local_bound (b x) ?_, fun v => (s v).rank,
       fun v => (s v).form, e⟩
   intro y i
   exact (continuousAt_fst.fst.fst.prodMk (continuousAt_fst.fst.snd.prodMk
       (continuousAt_fst.snd.prodMk continuousAt_snd)) (x := (((p, t), x), y))).eventually
      ((s (x, y)).away i)

lemma regularFiber_of_fixed {W : FramedSurface} {g : SpaceTime→SpaceTime} {x : ℝ}
    (v : RegularFiber (W.slice t).curve x)
    (e : ∀ q : TransversePlane, g (t, x, q) = (t, x, q) ∧ fderiv ℝ g (t, x, q) = .id ℝ SpaceTime) :
    RegularFiber ((W.pullback g).slice t).curve x := by
  obtain ⟨D, p, h⟩ := v
  refine ⟨D, p, ?_, h.strictMono_y, ?_⟩
  · rw [←h.range_eq_fiber]
    exact Set.ext fun q=>show g (t,x,q)∈W.support↔(t,x,q)∈W.support from by rw [(e _).1]
  intro j
  apply Eq.trans _ (h.directions j)
  change signOption (vx (((W.conormal (g _) ∘L fderiv ℝ g (t, x, p j)) ∘L _))) = _
  rw [(e _).1, (e _).2]
  rfl

lemma RegularMovie.of_compact (g : Projection.RegularMovie σ p a b) :
    RegularEnds.RegularMovie σ p a b where
 regularSlab := .of_compact g.regularSlab
 time_lt := g.span
 regular_start := g.begin
 regular_end := g.end_

lemma RegularMovie.pullback_spatial {σ : J→FramedSurface} {a b : ℝ} {p : J}
    {f : J→SpaceTime→SpaceTime}
 (h : RegularEnds.RegularMovie σ p a b) (n : ContDiff ℝ ∞ (uncurry f)) (m : SmoothInvertible (f p))
 (s : ∀e : SpaceTime, e.1 ∉ Ioo a b→ f p e = e)
 (c : ∃K, IsCompact K ∧ ∀ᶠ q in 𝓝 p, ∀e : SpaceTime, e.2 ∉ K→ f q e = e) :
 RegularEnds.RegularMovie (fun j => (σ j).pullback (f j)) p a b := by
 have w (e : SpaceTime) (d : e.1 ∈ Icc a b) : (f p e).1 ∈ Icc a b := by
   by_contra b
   have z := s (f p e) (fun i => b (Ioo_subset_Icc_self i))
   exact b ((m.bijective.1 z).symm ▸ d)
 refine ⟨fun t g => (RegularEnds.RegularSlice.of_framedLocus ?_ ?_ ?_), h.time_lt, ?_, ?_⟩
 · intro v
   exact ((h.regularSlab _ (w (t, v) g)).framedLocus _).pullback
      (Eventually.of_forall fun _ => contDiffAt_id) (Eventually.of_forall fun _ => n.contDiffAt) (m.surjective_fderiv _)
 · obtain ⟨K, k, l⟩ := c
   intro x
   obtain ⟨H, u, r⟩ := ((h.regularSlab t g).upperCompactFiber x).locally_compact_bound
   refine ⟨_∪H, (k.image continuous_snd).union u,
        ((continuousAt_fst.fst (x := ((p, t), x))|>.eventually l).and r).mono ?_⟩
   rintro ⟨⟨z, v⟩, y⟩ ⟨q, e⟩ w i
   by_cases d : (y, w) ∈ K
   · exact .inl ⟨_, d, rfl⟩
   exact Or.inr (e (by
      change f z (v, y, w) ∈ (σ z).support at i
      rwa [q _ d] at i))
 · obtain ⟨K, k, l⟩ := c
   obtain ⟨M, d⟩ := (h.regularSlab t g).regular_ends
   obtain ⟨R, a⟩ := (Metric.isBounded_iff_subset_ball (0 : ℝ)).mp (k.image continuous_fst).isBounded
   refine ⟨max M R, ((continuousAt_fst (p := (p, t))|>.eventually l).and d).mono ?_⟩
   intro u r x e
   apply regularFiber_of_fixed (r.2 x (le_trans (le_max_left ..) e))
   intro y
   have w : (x, y) ∉ K := fun z =>
     have q:|x| < R:=by simpa using Metric.mem_ball.mp (a ⟨_,z,rfl⟩)
     e.not_gt (q.trans_le (le_max_right ..))
   have q :=
     (continuousAt_snd (p := (u.2, x, y))|>.eventually (k.isClosed.isOpen_compl.eventually_mem w)
            : ∀ᶠ z in 𝓝 (u.2, x, y), z.2 ∉ K)
   rw [EventuallyEq.fderiv_eq (𝕜 := ℝ) (q.mono (fun z i => r.1 z i) : f u.1 =ᶠ[𝓝 (u.2, x, y)] id),
       fderiv_id]
   exact ⟨r.1 _ w, rfl⟩
 · rw [FramedSurface.genericSlice, slice_pullback_eq _ n (fun _ => s _ left_notMem_Ioo)]
   exact h.regular_start
 rw [FramedSurface.genericSlice, slice_pullback_eq _ n (fun _ => s _ right_notMem_Ioo)]
 exact h.regular_end

regular_end_substitution Projection.RegularMovie.pullback_spatial =>
  RegularEnds.RegularMovie.pullback_spatial

end

end OAI.Geometry.Skein.TangleMovie.RegularEnds
