import OAI.Geometry.Skein.TangleMovie.GenericProjection

/-!
A movie with regular sides admits an isotopy and a subdivision into elementary tiles. Local chart
estimates ensure that each tile has disk components.
-/

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

open OAI.Topology.AlexanderSpanier

variable {W : FramedSurface} (c : GenericProjection.SurfaceChart W) {q : TransversePlane}
  {H K : Set TransversePlane} {a b : ℝ}

lemma BoundedGap.time_bounds (d : BoundedGap K H) (m : H ⊆ c.domain)
    (edge : ∀x ∈ frontier K, c.time x ∈ Icc a b)
    (crit : ∀x ∈ c.domain, TimeCritical (W.conormal (c.parametrization x)) → c.time x ∈ Icc a b) :
    ∀x ∈ H, c.time x ∈ Icc a b := by
  have p : ContinuousOn c.time H := fun _ i =>
    (c.smooth_time (m i)).continuousAt.continuousWithinAt
  have h (x : TransversePlane) (i : x ∈ H) (e : IsExtrOn c.time H x) : c.time x ∈ Icc a b := by
    by_cases s : x ∈ interior H
    · have z := e.isLocalExtr (mem_interior_iff_mem_nhds.mp s)
      refine crit _ (m i) ((c.timeCritical_iff (m i)).mpr ?_)
      simp [d₁, d₂, dAlong, z.fderiv_eq_zero]
    exact edge _ (d.frontier_subset ⟨subset_closure i, s⟩)
  obtain ⟨_, u, p'⟩ := d.compact.exists_isMinOn d.nonempty p
  obtain ⟨_, v, q'⟩ := d.compact.exists_isMaxOn d.nonempty p
  intro y j
  exact ⟨(h _ u (.inl p')).1.trans (p' j), (q' j).trans (h _ v (.inr q')).2⟩

lemma BoundedGap.interior_time_bounds (k : IsCompact K)
    (h : H ⊆ c.domain) (d : BoundedGap K H)
    (kn : ∀x ∈ K, c.time x ∈ Icc a b)
    (crit : ∀x ∈ c.domain, TimeCritical (W.conormal (c.parametrization x)) → c.time x ∈ Icc a b)
    (no : ∀x ∈ K∩c.domain, c.time x ∉ Ioo a b → ¬TimeCritical (W.conormal (c.parametrization x))) :
    ∀x ∈ H∩K, c.time x ∈ Ioo a b := by
  have w := BoundedGap.time_bounds c d h (fun _ y => kn _ (k.isClosed.frontier_subset y)) crit
  intro x g
  by_contra i
  have l : ∀ᶠ y in 𝓝 x, c.time y ∈ Icc a b := by
    filter_upwards [d.relatively_open x g.1] with y v
    by_cases j : y ∈ interior K
    · exact kn y (interior_subset j)
    exact w _ (v j)
  have e : IsLocalExtr c.time x :=
    if p : c.time x ≤ a then .inl (l.mono fun _ z => p.trans z.1)
    else .inr (l.mono fun _ z => z.2.trans (le_of_not_gt (fun u => i ⟨lt_of_not_ge p, u⟩)))
  exact no x ⟨g.2, h g.1⟩ i
    ((c.timeCritical_iff (h g.1)).mpr (by simp [d₁, d₂, dAlong, e.fderiv_eq_zero]))

lemma timeRegular_of_transverse {s : SurfaceFrame} {L : Covector} (y : Transverse s (dt.prod L)) :
    ¬ TimeCritical s := by
  intro d
  obtain ⟨_, e, f, x⟩ := exists_common_kernel s L
  exact x (y _ e (Prod.ext (d _ e) f))

variable {c} {l r : ℝ}

structure BoxChart (W : FramedSurface) (a b l r : ℝ) where
  projection : SurfaceFrame
  regularProjection : EmbedsOn W (cube a b l r) projection
  chart : GenericProjection.SurfaceChart W
  contains (x : SpaceTime) (i : x ∈ W.rectangle a b l r) : projection x ∈ chart.domain ∧ chart.parametrization (projection x) = x ∧ RegularPoint W x
  coord_eq : chart.coord = projection
  critical_values_mem (q : TransversePlane) (i : q ∈ chart.domain) : TimeCritical (W.conormal (chart.parametrization q)) → chart.time q ∈ Icc a b
  covers_segments {x y : ℝ} {p s : ℝ} (h : (p, y) ∈ projection '' W.rectangle a b l r)
      (k : (s, y) ∈ projection '' W.rectangle a b l r) (i : p ≤ x) (j : x ≤ s) : (x, y) ∈ chart.domain

namespace BoxChart
variable (v : BoxChart W a b l r)

theorem no_boundedGap
    (f : RegularBoundary W a b l r)
    (k : IsCompact (v.projection '' W.rectangle a b l r))
    (border : frontier (v.projection '' W.rectangle a b l r) = v.projection '' W.border a b l r)
    (H : Set TransversePlane) : ¬BoundedGap (v.projection '' W.rectangle a b l r) H := by
  let K := v.projection '' W.rectangle a b l r
  intro gap
  have h : H ⊆ v.chart.domain := by
    rintro ⟨x, y⟩ i
    obtain ⟨_, _, u, w, b, d⟩ := gap.exists_horizontal_bounds i
    exact v.covers_segments (k.isClosed.frontier_subset u.2) (k.isClosed.frontier_subset w.2) b d
  have u(q : SpaceTime)(m : q ∈ W.rectangle a b l r) : v.chart.time (v.projection q) = q.1 :=
    congrArg dt (v.contains _ m).2.1
  have e := gap.interior_time_bounds v.chart k h (by rintro _ ⟨_, m, rfl⟩; rw [u _ m];exact m.1.1)
     v.critical_values_mem (by
       rintro _ ⟨⟨⟨t, x⟩, m, rfl⟩, _⟩
       rw [u _ m, (v.contains _ m).2.1]
       rintro n
       suffices Transverse (W.conormal (t, x)) timeX ∨ Transverse (W.conormal (t, x)) timeY from
         this.elim timeRegular_of_transverse timeRegular_of_transverse
       rcases m.1.1 with ⟨b, d⟩
       dsimp at n b d
       rcases eq_or_lt_of_le b with i|i
       · subst t;exact f.base _ m.1.2 m.2
       rcases eq_or_lt_of_le d with j|j
       · subst t;exact f.cap _ m.1.2 m.2
       exact (n ⟨i, j⟩).elim)
  have ne : (H∩K).Nonempty := by
    rcases gap.nonempty with ⟨⟨_, _⟩, i⟩
    obtain ⟨_, _, t, _⟩ := gap.exists_horizontal_bounds i
    exact ⟨_, t.1, k.isClosed.frontier_subset t.2⟩
  obtain ⟨q, m, max⟩ := (gap.compact.inter k).exists_isMaxOn ne
      (f := v.chart.time) (fun _ i => (v.chart.smooth_time (h i.1)).continuousAt.continuousWithinAt)
  obtain ⟨p, g, rfl⟩ : q ∈ v.projection '' W.border a b l r :=
    border ▸ (show q ∈ frontier _ from ⟨subset_closure m.2, gap.disjoint_interior m.1⟩)
  have inner := e _ m
  rw [u _ g.1] at inner
  have i : p.2.1 = l ∨ p.2.1 = r := by
    obtain ⟨w, j⟩ := g.1.2
    by_contra! t
    exact g.2 ⟨inner, lt_of_le_of_ne w (Ne.symm t.1), lt_of_le_of_ne j t.2⟩
  have y : Transverse (W.conormal p) timeX := i.elim (f.left.point g.1.1) (f.right.point g.1.1)
  obtain ⟨B, bx, j, o⟩ := (v.contains p g.1).2.2.exists_chart y
  have t : Tendsto (fun s => (s, p.2.1)) (𝓝[>] p.1) (𝓝 (timeX p)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨s, n, w, x, z⟩ := (((v.projection.continuous.continuousAt (x := p)).tendsto.comp
    ((((B.smooth_parametrization _ bx).continuousAt.tendsto.mono_right (le_of_eq (congrArg nhds j))) :
      Tendsto B.parametrization (𝓝 (timeX p)) (𝓝 p)).comp t)).eventually (gap.relatively_open _ m.1)
    |>.and ((t.eventually (B.isOpen_domain.eventually_mem bx)).and
       (Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds inner))))
    |>.exists)
  let m' := B.parametrization (s, p.2.1)
  have val : timeX m' = (s, p.2.1) := o ▸ B.left_inv _ w
  have s' : m'.1 = s := congrArg Prod.fst val
  have v' : m'.2.1 = p.2.1 := congrArg Prod.snd val
  have g' : m' ∈ W.rectangle a b l r := ⟨⟨s'.symm ▸ Ioo_subset_Icc_self z, B.mapsTo _ w⟩,
     by change _∈Icc l r; rw [v'];exact g.1.2⟩
  have fr : v.projection m' ∈ frontier K := by
    rw [show K = _ from rfl, border]
    refine ⟨_, ⟨g', fun e => ?_⟩, rfl⟩
    have h : p.2.1 ∈ Ioo l r := v' ▸ e.2
    exact i.elim (Ne.symm h.1.ne) h.2.ne
  specialize max (show v.projection m' ∈ H∩K from ⟨n fr.2, mem_image_of_mem _ g'⟩)
  change v.chart.time _ ≤ _ at max
  rw [u _ g', u _ g.1, s'] at max
  exact x.not_ge max

def projectionHomeomorph {X : Set SpaceTime} (c : IsCompact X) (i : InjOn v.projection X) :
    X≃ₜ(v.projection '' X) :=
   letI := isCompact_iff_compactSpace.mp c
   (v.projection.continuous.continuousOn.domRestrict.isClosedEmbedding
       i.injective).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (by ext; simp [image]))

theorem disks {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
    {σ : J → FramedSurface} {p : J}
    (v : BoxChart (σ p) a b l r)
    (h : RegularSlab σ p a b) (f : RegularBoundary (σ p) a b l r)
    (e : EulerBound ((σ p).border a b l r) 2 0) :
    b0 ((σ p).rectangle a b l r) = b0 ((σ p).border a b l r) := by
  have t := frontier_image h f v.regularProjection
  have k := (h.compact_rectangle (l := l) (r := r)).compact.image v.projection.continuous
  let i : InjOn v.projection ((σ p).rectangle a b l r) :=
    InjOn.mono (show _ ⊆ (σ p).support∩cube a b l r from fun _ y => ⟨y.1.2, y.1.1, y.2⟩) v.regularProjection.2
  let j :=
    (v.projectionHomeomorph e.compact (i.mono sdiff_subset)).trans (Homeomorph.setCongr t.symm)
  let q := finiteBelow_homeomorph j e.finiteBelow
  exact (betti_homeomorph (v.projectionHomeomorph h.compact_rectangle.compact i) 0).trans
     ((b0_eq_frontier k q (v.no_boundedGap f k t)).trans (betti_homeomorph j 0).symm)

end BoxChart

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

variable {W : FramedSurface} {p : SpaceTime}

lemma RegularPoint.eventually_regular (a : RegularPoint W p) :
    ∀ᶠ q in 𝓝 p, q ∈ W.support → RegularPoint W q := by
  obtain ⟨f, h, b⟩ := a.localEquation
  obtain ⟨_, d⟩ := exists_transverse_projection a.rank
  filter_upwards [a.eventually_transverse d, h.eventually_nhds, b.eventually_nhds] with _ y j k i
  exact ⟨i, ⟨_, j, k⟩, (y i).2⟩

lemma exists_chart (W : FramedSurface) (S : Set SpaceTime) (o : IsOpen S) (u : SurfaceFrame)
    (t : EmbedsOn W S u) (a : ∀p ∈ W.support ∩ S, RegularPoint W p) :
    ∃ c : GenericProjection.SurfaceChart W, c.coord = u ∧ (∀q ∈ c.domain, c.parametrization q ∈ S) ∧
      ∀p ∈ W.support ∩ S, u p ∈ c.domain ∧ c.parametrization (u p) = p := by
  let U := u '' (W.support∩S)
  let g := invFunOn u (W.support∩S)
  have j : ∀p ∈ _, g (u p) = p := fun _ e => t.2.leftInvOn_invFunOn e
  have k(x : TransversePlane)(e : x ∈ U) : g x ∈ W.support∩S ∧ u (g x) = x := by
    rcases e with ⟨_, m, rfl⟩; rw [j _ m];exact ⟨m, rfl⟩

  have n (x : TransversePlane) (e : x ∈ U) :
      ∃ c : GenericProjection.SurfaceChart W, x ∈ c.domain ∧ (∀ᶠ y in 𝓝 x, y ∈ U) ∧ g =ᶠ[𝓝 x] c.parametrization := by
    rcases e with ⟨p, m, rfl⟩
    obtain ⟨c, y, z, i⟩ := (a _ m).exists_chart (t.1 _ m)
    refine ⟨c, y, eventually_and.mp ?_⟩
    filter_upwards [c.isOpen_domain.eventually_mem y,
        (c.smooth_parametrization _ y).continuousAt.eventually
      (o.eventually_mem (z.symm ▸ m.2))] with w h r
    have d : u (c.parametrization w) = w := i ▸ c.left_inv _ h
    exact ⟨⟨_, ⟨c.mapsTo _ h, r⟩, d⟩, (congrArg g d.symm).trans (j _ ⟨c.mapsTo _ h, r⟩)⟩
  let b : GenericProjection.SurfaceChart W :=
    ⟨U, g, u, isOpen_iff_mem_nhds.mpr fun _ e => (n _ e).choose_spec.2.1,
      fun _ e => ((n _ e).choose.smooth_parametrization _ (n _ e).choose_spec.1).congr_of_eventuallyEq (n _ e).choose_spec.2.2,
      fun _ _ => u.contDiff.contDiffAt, fun _ e => (k _ e).1.1, fun _ e => (k _ e).2,
      fun _ e => (o.eventually_mem (k _ e).1.2).mono fun _ d l => j _ ⟨l, d⟩,
      fun _ e => (a _ (k _ e).1).rank, by
        intro x e m
        obtain ⟨c, w, _, v⟩ := n x e
        rw [v.self_of_nhds, dAlong, v.fderiv_eq]
        exact c.tangent _ w _⟩
  exact ⟨b, rfl, fun x h => (k _ h).1.2, fun x i => ⟨mem_image_of_mem _ i, j _ i⟩⟩

abbrev verticalFiber (W:FramedSurface) (y:TransversePlane):Set SpaceTime:=W.support∩{p|timeX p=y}

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
    {σ : J→FramedSurface} {b : J} {t x : ℝ}

omit [FiniteDimensional ℝ J] in
lemma locallyCompact_verticalFiber (h : RegularSlice σ b t) :
    UpperCompactAt (verticalFiber (σ b)) (t, x) := by
  have i := h.upperCompactFiber x|>.back (fun w : TransversePlane => ((b, w.1), w.2))
     (d := (t, x)) ((continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd)
  let emb (p : TransversePlane) (w : TransversePlane) : SpaceTime := (p.1, p.2, w)
  have q(p : TransversePlane) : verticalFiber (σ b) p = emb p '' (σ b).fiber p.1 p.2 := by
    rcases p with ⟨_, _⟩
    refine le_antisymm ?_ ?_
    · rintro ⟨_, _, j⟩ ⟨k, r⟩; injection show (_, _) = (_, _) from r;subst_vars; exact ⟨j, k, rfl⟩
    rintro _ ⟨m, d, rfl⟩;exact ⟨d, rfl⟩
  refine ⟨(q _).symm ▸ show IsCompact (emb (t, x) '' (σ b).fiber t x)
    from i.compact.image (continuous_const.prodMk (continuous_const.prodMk continuous_id)), ?_⟩
  intro U o m; rw [q, Set.image_subset_iff] at m
  refine (i.through (P := fun z y => emb z y ∈ U) ?_).mono fun y d => ?_
  exacts [fun z j => (((continuousAt_fst (p := ((t, x), z))).fst.prodMk (continuousAt_fst.snd.prodMk continuousAt_snd)).eventually
              (o.eventually_mem (show emb _ _ ∈ _ from m j))).mono fun _ h _ => h, q y ▸ image_subset_iff.mpr d]

theorem exists_disk_box (h : RegularSlice σ b t)
    (c : GenericEvents (σ b) (timeSlice (σ b) t))
    (n : ((σ b).fiber t x).Countable) :
    ∃U∈𝓝 t, ∃V∈𝓝 x, ∀s z l r : ℝ,
      Icc s z ⊆ U → Icc l r ⊆ V → t ∈ Icc s z →
        AdmitsProjection (σ b) s z l r ∧ Nonempty (BoxChart (σ b) s z l r) := by
  let W := σ b
  obtain ⟨A, k, B, j, e⟩ := locally_thin h n (fun _ h => visible_of_generic
    fun y => (c.morse _ ⟨h, rfl⟩ y).1)
  obtain ⟨s, z, _, g, u⟩ := exists_Icc_mem_subset_of_mem_nhds k
  obtain ⟨l, r, _, m, d⟩ := exists_Icc_mem_subset_of_mem_nhds j
  obtain ⟨o, y⟩ := e _ _ _ _ u d

  let S:Set SpaceTime:=interior {p∈cube s z l r | p∈W.support → RegularPoint W p ∧ (TimeCritical (W.conormal p) → p.1=t)}
  have a : EmbedsOn W S o.projection :=
    ⟨fun p i => y.1 _ ⟨i.1, (interior_subset i.2).1⟩,
     InjOn.mono (show W.support∩S ⊆ W.support∩cube s z l r from fun _ i => ⟨i.1, (interior_subset i.2).1⟩) y.2⟩
  obtain ⟨C, kC, sw, Ck⟩ := exists_chart W S isOpen_interior o.projection a
    fun p i => ((interior_subset i.2).2 i.1).1

  have F : UpperCompactAt (verticalFiber W) (t, x) := locallyCompact_verticalFiber h
  have G : verticalFiber W (t, x) ⊆ S := by
    rintro ⟨u, v⟩ ⟨i, b⟩; change (u, v.1) = _ at b;injection b;subst u
    rename_i w
    have act : RegularPoint W (t, v) := regularPoint h i
    refine mem_interior_iff_mem_nhds.mpr ?_
    have l : ∀ᶠ q in 𝓝 (t, v), q ∈ W.support→TimeCritical (W.conormal q)→ q = (t, v) := by
      by_cases k : TimeCritical (W.conormal (t, v))
      · exact isolated_of_morse k (c.morse _ ⟨i, rfl⟩ k).2
      exact (act.eventually_timeRegular k).mono fun _ d j e => (d j e).elim
    filter_upwards [(show Tendsto dt (𝓝 (t, v)) (𝓝 t) from dt.continuous.continuousAt).eventually g,
       (show Tendsto dx (𝓝 (t,v)) (𝓝 x) from by rw [← w];exact dx.continuous.continuousAt.tendsto).eventually m,l,act.eventually_regular]
        with p k j f r
    exact ⟨⟨k, j⟩, fun i => ⟨r i, fun e => congrArg Prod.fst (f i e)⟩⟩

  -- Ensure every convex combination in the first coordinate lies over S.
  have eq {p q} (i : p ∈ verticalFiber W (t, x))(j : q ∈ verticalFiber W (t, x)) :
      (o.projection p).1 = (o.projection q).1 := by
    have d := i.2.trans j.2.symm
    exact congrArg (fun z : TransversePlane => z.1+o.timeTilt*z.2) d
  have dfg :=
    F.test_near F (P := fun p q => ∀w ∈ Icc (o.projection p.2).1 (o.projection q.2).1,
        (w, (o.projection p.2).2) ∈ C.domain)
    (fun p i q j => by
      have v := C.isOpen_domain.mem_nhds (Ck p ⟨i.1, G i⟩).1
      obtain ⟨U, y, V, b, k⟩ := mem_nhds_prod_iff.mp v
      obtain ⟨l, u, pi, z⟩ := mem_nhds_iff_exists_Ioo_subset.mp y
      have qi : (o.projection q).1∈Ioo l u :=by rw [← eq i j];exact pi
      filter_upwards [
        ((o.projection.continuous.comp continuous_fst.snd).fst.continuousAt).eventually (isOpen_Ioo.eventually_mem pi),
        ((o.projection.continuous.comp continuous_snd.snd).fst.continuousAt).eventually (isOpen_Ioo.eventually_mem qi),
        ((o.projection.continuous.comp continuous_fst.snd).snd.continuousAt).tendsto b
      ] with w h₁ h₂ h₃
      exact fun _ _ r m => k ⟨z ⟨lt_of_lt_of_le h₁.1 m.1, lt_of_le_of_lt m.2 h₂.2⟩, h₃⟩)
  obtain ⟨U, u, Y, w, b⟩ := mem_nhds_prod_iff.mp dfg
  obtain ⟨H, f, I, g, q⟩ :=
    mem_nhds_prod_iff.mp ((F.eventually_subset isOpen_interior G).and (inter_mem u w))
  refine ⟨H, f, I, g, fun s' z' l' r' d e t₀ => ?_⟩
  have n {p}(i : p ∈ W.rectangle s' z' l' r') : timeX p ∈ (H×ˢI) :=
    ⟨d i.1.1, e i.2⟩
  have u {p}(i : p ∈ W.rectangle s' z' l' r') : p ∈ W.support∩S := ⟨i.1.2,
    (q (n i)).1 ⟨i.1.2, rfl⟩⟩
  have k : W.support ∩ cube s' z' l' r' ⊆ W.support∩S := fun _ i => u ⟨⟨i.2.1, i.1⟩, i.2.2⟩
  let wash : EmbedsOn W (cube s' z' l' r') o.projection :=
    ⟨fun _ i => a.1 _ (k i), InjOn.mono k a.2⟩
  refine ⟨⟨_, wash⟩, ⟨o.projection, wash, C, fun p i => ⟨(Ck _ (u i)).1, (Ck _ (u i)).2,
       ((interior_subset (u i).2).2 (u i).1).1⟩, kC,
       fun p i g => show (C.parametrization p).1 ∈ _ from
         (((interior_subset (sw _ i)).2 (C.mapsTo _ i)).2 g).symm ▸ t₀, ?_⟩⟩
  rintro h Z L R ⟨p, m, hp⟩ ⟨p', m', hp'⟩ n₁ n₂
  have j :=
    b (a := (timeX p, timeX p')) ⟨(q (n m)).2.1, (q (n m')).2.2⟩ p ⟨m.1.2, rfl⟩ p' ⟨m'.1.2, rfl⟩
  dsimp at j hp hp'
  rw [hp, hp'] at j
  exact j h ⟨n₁, n₂⟩

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

open OAI.Topology.AlexanderSpanier Lee.Diagram
open Projection.RectangleMap

/-- Hypotheses on a given smooth movie, sufficient for cutting. -/
structure SeparatedEvents (W : FramedSurface) (a b : ℝ) :
    Prop extends FramedSurface.GenericMovie W a b where
  genericEvents (t : ℝ) (i : t ∈ Icc a b) : GenericEvents W (timeSlice W t)
  unique_event (t : ℝ) (i : t ∈ Icc a b) : (events W (timeSlice W t)).Subsingleton
  separated_morse (t : ℝ) (i : t ∈ Icc a b) (v : SpaceTime) (h : v ∈ timeSlice W t) :
    TimeCritical (W.conormal v) → InjOn projectedEvent (verticalFiber W (t, dx v))

namespace SeparatedEvents
variable {W : FramedSurface} {a b t l r s z : ℝ} (p : SeparatedEvents W a b)
include p
lemma genericEvents_slab : GenericEvents W (W.slab a b) := .of_slices p.genericEvents

theorem event_time_isolated (h : RegularSlab (fun _ : ℝ => W) 0 a b) (t : ℝ) :
    ∀ᶠ u in 𝓝 t, ∀ v ∈ events W (W.slab a b), v.1 = u → u = t := by
  have f :=
    p.genericEvents_slab.events_finite (fun _ e => regularPoint (h _ e.1) e.2)
      h.compact_slab.compact
  have g : IsClosed (Prod.fst '' events W (W.slab a b) \ {t}) :=
    ((f.image Prod.fst).subset sdiff_subset).isClosed
  exact (g.isOpen_compl.eventually_mem (show t ∉ _ from fun j => j.2 rfl)).mono fun u e v y b =>
    by_contra fun i => e ⟨⟨v, y, b⟩, i⟩

omit p in
lemma event_in_slice {K : Set SpaceTime} {v : Space} {W : FramedSurface} (d : K ⊆ W.support)
    (e : v ∈ events W K) :
    v ∈ events W (timeSlice W v.1) := by
  obtain ⟨_, ⟨m, y⟩, rfl⟩ := e
  refine ⟨_, ⟨⟨d m, rfl⟩, ?_⟩, rfl⟩
  rcases y with j|⟨q,g,r,w⟩|⟨q,g,l,i,r,f,w⟩
  · exact .inl j
  · exact .inr <| .inl ⟨q,⟨d g,r.time_eq.symm⟩,r,w⟩
  · exact .inr <| .inr ⟨q,⟨d g,r.time_eq.symm⟩,l,⟨d i,f.time_eq.symm⟩,r,f,w⟩

theorem elementary (i : t ∈ Icc a b)
    (ct : ∀u ∈ Icc s z, ∀v ∈ events W (W.slab a b), v.1 = u → u = t)
    (k : a ≤ s)(j : z ≤ b) : Elementary W s z l r := by
  have τ : W.rectangle s z l r ⊆ W.slab a b := fun _ e => ⟨Icc_subset_Icc k j e.1.1, e.1.2⟩
  refine ⟨p.genericEvents_slab.mono τ, (p.unique_event t i).anti ?_⟩
  rintro x e
  have m := events_mono τ e
  have y := event_in_slice (fun _ f => f.2) m
  rcases e with ⟨v, ⟨e, _⟩, rfl⟩
  change projectedEvent v ∈ events W (timeSlice W v.1) at y
  rwa [ct v.1 e.1.1 _ m rfl] at y

theorem eventually_separatedMorse (h : RegularSlab (fun _ : ℝ => W) 0 a b) (i : t ∈ Icc a b)
    (x : ℝ) :
    ∃U∈𝓝 (t, x), SeparatedMorse W (W.support ∩ timeX ⁻¹' U) := by
  have μ (p : SpaceTime) (e : p ∈ verticalFiber W (t, x)) : p ∈ timeSlice W t :=
    ⟨e.1, congrArg Prod.fst e.2⟩
  have act := fun p e => regularPoint (h p.1 ((μ p e).2.symm ▸ i)) (μ p e).1
  have sn := locallyCompact_verticalFiber (x := x) (h t i)
  by_cases m : ∃ v ∈ verticalFiber W (t, x), TimeCritical (W.conormal v)
  · obtain ⟨v, r, f⟩ := m
    have inj : InjOn projectedEvent (verticalFiber W (t, x)) := by
      convert p.separated_morse t i v (μ _ r) f
      exact (congrArg Prod.snd r.2).symm
    have diag (q : SpaceTime) (e : q ∈ verticalFiber W (t, x)) :
        Transverse (W.conormal q) planeProjection ∨ projectedTangent (W.conormal q) ≠ 0 := by
      refine (em _).imp ?_ id
      intro g
      have d : projectedEvent v = projectedEvent q := p.unique_event t i
        ⟨_, ⟨μ _ r, .inl (show projectedTangent (W.conormal v) = 0 by rw [projectedTangent, sliceTangent_eq_zero f, map_zero])⟩, rfl⟩
        ⟨_, ⟨μ _ e, .inl g⟩, rfl⟩
      have := inj r e d;subst q

      exact (p.genericEvents t i |>.morse _ (μ _ e) f).1
    have d := sn.test_near sn (P := fun v w=>¬Coincide v.2 w.2) (by
      intro q a r b
      by_cases f : q = r
      · subst r
        have y := (act _ a).locally_injective (diag q a)
        exact ((continuousAt_fst.snd.prodMk continuousAt_snd.snd).eventually y).mono
          fun _ t l r => t l.1 r.1
      have d : projectedEvent q ≠ projectedEvent r := fun u => f (inj a b u)
      filter_upwards [ ( ((projectedEvent.continuous.comp continuous_fst.snd).prodMk
        (projectedEvent.continuous.comp continuous_snd.snd)).continuousAt.eventually
           ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.eventually_mem d))]
      exact fun _ h _ _ e => h e.2)
    obtain ⟨U, u, V, w, e⟩ := mem_nhds_prod_iff.mp d
    exact ⟨_, inter_mem u w, fun _ _ _ s m t j y =>
      by_contra fun k => e (a := (timeX s, timeX t)) ⟨m.2.1, j.2.2⟩ s ⟨m.1, rfl⟩ t ⟨j.1, rfl⟩ ⟨k, y⟩⟩
  have f := sn.through (P := fun _ v=>¬TimeCritical (W.conormal v)) (by
    intro q a
    exact (continuousAt_snd.eventually
      ((act _ a).eventually_timeRegular (fun d => m ⟨_, a, d⟩))).mono fun _ y h => y h.1)
  exact ⟨_, f, fun q a i => False.elim (a.2 q ⟨a.1, rfl⟩ i)⟩

omit p in
lemma subdivision_of_elementary (h : RegularSlab (fun _ : ℝ => W) 0 s z) (span : s < z)
    (wide : l < r)
    (left : W.regularSide s z l) (right : W.regularSide s z r)
    (enter : W.genericOn s l r) (exit : W.genericOn z l r)
    (el : Elementary W s z l r) (thin : AdmitsProjection W s z l r)
    (d : Nonempty (BoxChart W s z l r))
    (cm : SeparatedMorse W (W.rectangle s z l r)) : HasTightSubdivision W s z l r := by
  have p := (h.exists_boundaryStrands span.le left).choose_spec.self_of_nhds
  have q := (h.exists_boundaryStrands span.le right).choose_spec.self_of_nhds
  have a' := left_mem_Icc.mpr span.le
  have b' := right_mem_Icc.mpr span.le
  obtain ⟨u, _, cu⟩ :=
    (h _ a').locally_coloredSlice enter (p.all _ a') (q.all _ a') wide (fun _ => false)
      (fun _ _ => continuousAt_const)
  obtain ⟨v, _, cv⟩ :=
    (h _ b').locally_coloredSlice exit (p.all _ b') (q.all _ b') wide (fun _ => false)
      (fun _ _ => continuousAt_const)
  let out : BoundaryReadings W s z l r u v :=
    ⟨span, p, q, cu.self_of_nhds.1.read, cv.self_of_nhds.1.read, enter.ten, exit.ten⟩
  let e : RegularTile _ _ u v := ⟨⟨W, s, z, l, r⟩, out, h, thin⟩
  exact ⟨Subdivision.tile e ⟨el, ⟨enter, exit⟩, d.some.disks (σ := fun _ :
          ℝ => W) h out.regularBoundary out.eulerCount_boundary⟩, cm⟩

def LocallySubdivisible (W : FramedSurface) (a b t l r : ℝ) :=
  ∃U∈𝓝 t, ∀s z, Icc s z ⊆ U → a ≤ s → z ≤ b → s < z → t ∈ Icc s z →
    W.genericOn s l r → W.genericOn z l r → HasTightSubdivision W s z l r

lemma locallySubdivisible (h : RegularSlab (fun _ : ℝ => W) 0 a b)
    (i : t ∈ Icc a b) (lt : l < r)
    (left : RegularFiber (W.slice t).curve l) (right : RegularFiber (W.slice t).curve r) :
    LocallySubdivisible W a b t l r := by
  apply interval_induction (P := LocallySubdivisible W a b t) _ _ lt left right
  · rintro _ _ c g d _ ⟨U, u, m⟩ ⟨V, v, n⟩
    refine ⟨_, inter_mem u v, fun s z sub a b w k p q => HasTightSubdivision.horizontal
      (m s z (sub.trans inter_subset_left) a b w k (p.part le_rfl g.le) (q.part le_rfl g.le)) ?_⟩
    exact n s z (sub.trans inter_subset_right) a b w k (p.part c.le le_rfl) (q.part c.le le_rfl)
  · exact p.all _ i l r|>.frequently_regular
  intro x j
  obtain ⟨F, f, m⟩ := p.eventually_separatedMorse h i x
  obtain ⟨U, u, P', p', e⟩ := mem_nhds_prod_iff.mp f
  obtain ⟨A, g, S, k, w⟩ :=
    exists_disk_box (x := x) (h t i) (p.genericEvents _ i) ((p.all t i l r).countable x j)
  obtain ⟨_, _, _, H, B⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem p' k)
  refine ⟨_, H, fun y l z r _ hz _ v y' => ?_⟩
  let ti : ∀ᶠ s in 𝓝 t, s ∈ U∩A ∧
      (RegularFiber (W.slice s).curve y ∧ RegularFiber (W.slice s).curve z) ∧
      (∀v ∈ events W (W.slab a b), v.1 = s → s = t) :=
    Eventually.and (inter_mem u g) (((h t i).eventually_regularFiber v |>.and ((h t i).eventually_regularFiber y')).and
        (p.event_time_isolated h t))
  have j : Icc y z ⊆ P'∩S := (Icc_subset_Icc l.1 r.2).trans B

  refine ⟨_, ti, fun a b sub a' b' lt htime x₁ x₂ => ?_⟩
  have ma := w a b y z (fun _ q => (sub q).1.2) (j.trans inter_subset_right) htime
  refine subdivision_of_elementary (h.part a' b') lt hz (fun _ i => (sub i).2.1.1)
     (fun _ i => (sub i).2.1.2) x₁ x₂
     (p.elementary i (fun _ q => (sub q).2.2) a' b') ma.1 ma.2 ?_
  have q : W.rectangle a b y z ⊆ W.support ∩ timeX ⁻¹' F :=
    fun _ u => ⟨u.1.2, e ⟨(sub u.1.1).1.1, (j u.2).1⟩⟩
  exact fun _ k n => InjOn.mono q (m _ (q k) n)

omit p in
private lemma of_local_intervals {C : ℝ→Prop} {P : ℝ→ℝ→Prop} (l r : ℝ) (e : l < r) (a : C l)
    (b : C r)
   (comb : ∀{c d}, l < c→ c < d→ d ≤ r→ C c→P l c→P c d→P l d)
   (many : ∀z ∈ Ico l r, ∃ᶠ u in 𝓝[>] z, C u)
   (localP : ∀ z ∈ Icc l r, ∃ U ∈ 𝓝 z, ∀ i, ∀ j, Icc i j ⊆ U → z ∈ Icc i j→ l ≤ i → i < j → j ≤ r →
       C i → C j → P i j) : P l r := by
 let X:= {u∈Icc l r | C u ∧ (l<u → P l u)}
 have hx : l ∈ X := ⟨⟨le_rfl, e.le⟩, a, fun h => (lt_irrefl _ h).elim⟩
 have bdd : BddAbove X := ⟨r, fun _ m => m.1.2⟩
 let z := sSup X
 have rz : z ∈ Icc l r := ⟨le_csSup bdd hx, csSup_le ⟨_, hx⟩ (fun _ h => h.1.2)⟩
 obtain ⟨V, n, How⟩ := localP z rz
 obtain ⟨a₀, b₀, _, m, k⟩ := exists_Icc_mem_subset_of_mem_nhds n
 let U := Icc a₀ b₀
 have k' : ∃i ∈ U, i ∈ X := by
   have h := csSup_mem_closure (s := X) ⟨_, hx⟩ bdd
   obtain ⟨u, a, b⟩ := ((mem_closure_iff_frequently.mp h).and_eventually (eventually_mem_set.mpr m)).exists; exact ⟨_, b, a⟩
 obtain ⟨i, y, h⟩ := k'
 have w : i ≤ z := le_csSup bdd h
 have go (j) (u : j ∈ U)(le : z ≤ j) (d : i < j) (v : j ≤ r) (t : C j) : P l j := by
    have h' := How i j ((Icc_subset_Icc y.1 u.2).trans k) ⟨w, le⟩ h.1.1 d v h.2.1 t
    rcases lt_or_eq_of_le h.1.1 with g|rfl
    exacts [comb g d v h.2.1 (h.2.2 g) h', h']
 have t : z = r := by
    apply le_antisymm rz.2; by_contra! q
    obtain ⟨j, c, u, t, v⟩ : ∃ j, C j ∧ j ∈ U ∧ z < j ∧ j < r := by
      exact ((many z ⟨rz.1, q⟩).and_eventually
        (((eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds m))).and
        ((eventually_mem_set.mpr (self_mem_nhdsWithin (s := Ioi z))).and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds q))))).exists
    exact t.not_ge (le_csSup bdd ⟨⟨le_trans rz.1 t.le, v.le⟩, c, fun _ => go j u t.le
          (w.trans_lt t) v.le c⟩)
 rcases lt_or_eq_of_le (w.trans t.le) with v|rfl
 · exact go _ (t ▸ mem_of_mem_nhds m) t.le v le_rfl b
 exact h.2.2 e

theorem hasTightSubdivision (h : RegularSlab (fun _ : ℝ => W) 0 a b) (lt : l < r)
    (left : W.regularSide a b l) (right : W.regularSide a b r) :
    HasTightSubdivision W a b l r := by
  apply of_local_intervals (C := W.genericSlice) (P := fun a b => HasTightSubdivision W a b l r)
    a b p.span p.first p.last (fun _ _ _ _=>HasTightSubdivision.vertical) p.often
  intro t i
  obtain ⟨U, u, w⟩ := p.locallySubdivisible h i lt (left _ i) (right _ i)
  exact ⟨_, u, fun _ _ f g a y b d e => w _ _ f a b y g (fun _ _ => d _) (fun _ _ => e _)⟩

end SeparatedEvents

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection

/-! ## Main generic-movie theorem -/

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

variable {W : FramedSurface} {a b : ℝ} {A : PerturbationRegion}

lemma GenericAtlas.separatedEvents {C : Set (GenericProjection.SurfaceChart W)}
    (v : GenericAtlas A C) :
    SeparatedEvents W A.a A.b where
  span := RegularMovie.span v.regularOutside.movie
  first:=RegularMovie.begin v.regularOutside.movie
  last := RegularMovie.end_ v.regularOutside.movie
  often t e := ((v.frequently_regularTime t).and_eventually
    (Icc_mem_nhdsGT_of_mem (show t ∈ Ico A.a A.b from e))).mono fun y h =>
      if d : y ∈ A.times then v.regular_slice d h.1.1 h.1.2 else v.regularOutside.regular_slice _ h.2 d
  all t e := if d : t ∈ A.times then v.countable_singularities d else
    (RegularMovie.regularSlab v.regularOutside.movie _ e).projectableSlice (v.regularOutside.regular_slice _ e d)
  genericEvents t e := if d : t ∈ A.times then v.genericEvents d else genericEvents_of_regular (v.regularOutside.regular_slice _ e d)

  unique_event t e := if d : t ∈ A.times then v.events_subsingleton d else by
    have h := v.regularOutside.regular_slice _ e d
    rintro _ ⟨p, ⟨x, k⟩, rfl⟩
    rcases k with m|⟨q,y,a,b⟩|⟨q,y,r,z,a,b,k⟩
    · exact (projectedTangent_ne_zero h x m).elim
    · exact (not_tangent h x y a b).elim
    exact (k (no_triple h x y z a b)).elim
  separated_morse t e p x j := by
    have i := v.regularOutside.timeCritical_mem (p := p) ⟨x.2.symm ▸ e, x.1⟩ j
    have d : t ∈ A.times := x.2 ▸ i.1
    exact fun q y r k f => by_contra fun w => v.critical_separate_crossings d x j
      ⟨y.1, congrArg Prod.fst y.2⟩ ⟨k.1, congrArg Prod.fst k.2⟩ (congrArg Prod.snd y.2)
      ⟨w, f⟩

theorem exists_generic_movie (h : RegularOutside W A) :
    ∃ (f : ℝ→SpaceTime→SpaceTime), SupportedIsotopy A f ∧ SeparatedEvents
      (W.pullback (f 1)) A.a A.b := by
  obtain ⟨_, r, z⟩ := exists_morseTime h
  obtain ⟨_, s, D, v⟩ := exists_genericAtlas (r.inverse.regularOutside h 1) z
  exact ⟨_, r.inverse.comp s.inverse, r.inverse.pullback_comp s.inverse 1 ▸ v.separatedEvents⟩

def PerturbationRegion.unrestricted (a b : ℝ) : PerturbationRegion where
  a := a
  b := b
  times := Ioo a b
  positions := univ
  times_subset := subset_rfl
  isOpen_times := isOpen_Ioo
  isOpen_positions := isOpen_univ

lemma RegularOutside.unrestricted (h : AdmissibleMovie W a b) :
    RegularOutside W (.unrestricted a b) where
  movie := h
  regular_slice := fun t e d => by
    obtain f|g: t=a∨t=b:=by
      change t ∈ Icc a b at e
      change t ∉ Ioo a b at d
      simp only [mem_Icc, mem_Ioo] at *
      grind
    · exact f.symm ▸ RegularMovie.begin h
    exact g.symm ▸ RegularMovie.end_ h
  regular_seam := fun _ g => (g trivial).elim

/-- In particular if we require the smooth isotopy to fix the vertical planes at the ends of an
open tangle, take those planes out of the field's `positions`. -/
theorem exists_subdivided_isotopy (h : RegularOutside W A) {l r : ℝ} (e : l < r)
    (m : l ∉ A.positions) (n : r ∉ A.positions) :
    ∃ (f : ℝ→SpaceTime→SpaceTime), SupportedIsotopy A f ∧ HasTightSubdivision
      (W.pullback (f 1)) A.a A.b l r := by
  obtain ⟨f, g, w⟩ := exists_generic_movie h
  exact ⟨f, g, w.hasTightSubdivision (RegularMovie.regularSlab (g.regularOutside h 1).movie) e
    (g.regular_seam h 1 _ m) (g.regular_seam h 1 _ n)⟩

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection
