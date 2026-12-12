import OAI.Geometry.Skein.Lee.SimpleGenerators
import OAI.Geometry.Skein.Projection.MovingLinks

/-!
Construct the normalized map of a regular rectangle and obtain identity maps for constant movies.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set _root_.Topology Filter
open scoped Classical ContDiff

variable {J : Type} [NormedAddCommGroup J]
variable [NormedSpace ℝ J] [FiniteDimensional ℝ J]
variable {σ : J→FramedSurface} {p : J} {a b l r t x : ℝ}

structure RegularRectangle (σ : J→FramedSurface) (p : J) (a b l r : ℝ) : Prop where
 upperCompactFiber (t : ℝ) (h : t ∈ Icc a b) (x : ℝ) (h' : x ∈ Icc l r) : UpperCompactFiberAt (framedSlices σ) (p, t) x
 rank (v : SpaceTime) (e : v ∈ (σ p).rectangle a b l r) : Function.Surjective ((σ p).conormal v)
 implicitSurface (v : SpaceTime) (e : v ∈ (σ p).rectangle a b l r) : locallyImplicitSurface σ p v

omit [FiniteDimensional ℝ J]

lemma RegularRectangle.part {a' b' l' r' : ℝ} (h : RegularRectangle σ p a b l r)
    (u : a ≤ a') (v : b' ≤ b) (w : l ≤ l') (y : r' ≤ r) : RegularRectangle σ p a' b' l' r' where
 upperCompactFiber t ht x hx := h.upperCompactFiber t (Icc_subset_Icc u v ht) x (Icc_subset_Icc w y hx)
 rank t e := h.rank t ⟨⟨Icc_subset_Icc u v e.1.1, e.1.2⟩, Icc_subset_Icc w y e.2⟩
 implicitSurface t e := h.implicitSurface t ⟨⟨Icc_subset_Icc u v e.1.1, e.1.2⟩, Icc_subset_Icc w y e.2⟩

lemma RegularRectangle.compact_slice (h : RegularRectangle σ p a b l r) (ht : t ∈ Icc a b) :
   UpperCompactAt (fun y:J×ℝ=> {v:Space | v.1∈Icc l r ∧ v∈(framedSlices σ y).support}) (p,t) :=
     UpperCompactAt.around (s := fun q => (framedSlices σ q.1).fiber q.2) isCompact_Icc
       (h.upperCompactFiber t ht)

lemma RegularRectangle.compact_rectangle (h : RegularRectangle σ p a b l r) :
    UpperCompactAt (fun y => (σ y).rectangle a b l r) p := by
  have m (y) : {v:SpaceTime| v.1∈Icc a b ∧ v.2.1∈Icc l r ∧ v.2∈(framedSlices σ (y,v.1)).support }=(σ y).rectangle a b l r := by
    ext x; exact ⟨fun k => ⟨⟨k.1, k.2.2⟩, k.2.1⟩, fun k => ⟨k.1.1, k.2, k.1.2⟩⟩
  simp_rw [←m]
  exact UpperCompactAt.around isCompact_Icc fun _ ht => h.compact_slice ht

lemma RegularRectangle.genericFiberAt (s : RegularRectangle σ p a b l r) (ht : t ∈ Icc a b)
    (hx : x ∈ Icc l r)
    (k : FramedCurve.GenericAt ((σ p).slice t) x) : GenericFiberAt (framedSlices σ) (p, t) x where
  generic := k
  upperCompact := s.upperCompactFiber _ ht _ hx
  locallyImplicit v j := by
    obtain ⟨f, c, u, y⟩ := s.implicitSurface _ ⟨⟨ht, j⟩, hx⟩
    let k : (J × ℝ) × Space → J × SpaceTime := fun z => (z.1.1, z.1.2, z.2)
    have d : ContDiff ℝ ∞ k := contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)
    have e : Tendsto k (𝓝 ((p, t), x, v)) (𝓝 (p, t, x, v)) := d.continuous.continuousAt
    refine ⟨f ∘ k, (e.eventually c).mono fun _ h => h.comp _ d.contDiffAt, e.eventually u, ?_⟩
    filter_upwards [e.eventually y, e.eventually c] with z h b a
    have g := hasFiberDeriv (b.differentiableAt (by simp))
    rw [h a] at g
    exact (g.comp z.2 ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection.RegularRectangle

noncomputable section

open Set Function TopologicalSpace _root_.Topology Filter
open scoped Classical ContDiff
open OAI.Topology.AlexanderSpanier
open Lee.Diagram
variable {J : Type} [NormedAddCommGroup J]
variable [NormedSpace ℝ J] [FiniteDimensional ℝ J]
variable {σ : J→FramedSurface} {p : J} {a b l r t x : ℝ} {v : SpaceTime}

lemma exists_convexChart_rectangle {M₁ : SurfaceFrame} (n : RegularRectangle σ p a b l r)
    (s : RegularBoundary (σ p) a b l r)
    (d : EmbedsOn (σ p) (cube a b l r) M₁)
    (e : v ∈ (σ p).rectangle a b l r) :
    ∃M g K K₀, ConvexChart σ p v a b l r M g K K₀ := by
 have w := n.implicitSurface _ e
 by_cases h : v ∈ core a b l r
 · obtain ⟨g, z⟩ := exists_surfaceChart e.1.2 w (d.1 _ ⟨e.1.2, e.1.1, e.2⟩)
   exact ⟨_, _, univ, univ, ⟨z, trivial, isClosed_univ, convex_univ, interior_univ.symm,
       closure_univ, (z.chart_cOne.continuousAt.eventually (core_open.eventually_mem
          (show g (p,M₁ v)∈core a b l r from by rw [z.base];exact h))).mono fun _ m=>
           ⟨iff_of_true trivial (core_cube m), iff_of_true trivial m⟩⟩⟩
 have x : Transverse ((σ p).conormal v) timeX ∨
   Transverse ((σ p).conormal v) timeY ∧ v.2.1 ∈ Ioo l r := by
      rcases eq_or_lt_of_le e.2.1 with b|b
      · exact .inl (s.left.point e.1 b.symm)
      rcases eq_or_lt_of_le e.2.2 with c|c
      · exact .inl (s.right.point e.1 c)
      have j : Transverse ((σ p).conormal v) timeX ∨ Transverse ((σ p).conormal v) timeY := by
        rcases eq_or_lt_of_le e.1.1.1 with u|u
        · let m := s.base;rw [u] at m;exact m _ e.1.2 e.2
        rcases eq_or_lt_of_le e.1.1.2 with y|y
        · let m := s.cap; rw [←y] at m; exact m _ e.1.2 e.2
        exact (h ⟨⟨u, y⟩, b, c⟩).elim
      exact j.imp id fun m => ⟨m, b, c⟩
 have i : closure (Ioo a b) = Icc a b := closure_Ioo s.span.ne
 rcases x with j|⟨j,k⟩
 · obtain ⟨g, z⟩ := exists_surfaceChart e.1.2 w j
   refine ⟨timeX, g, Icc a b ×ˢ Icc l r, Ioo a b ×ˢ Ioo l r,
        ⟨z,⟨e.1.1,e.2⟩,isClosed_Icc.prod isClosed_Icc,(convex_Icc ..).prod (convex_Icc ..),by rw [interior_prod_eq];simp,by
             rw [closure_prod_eq, i, closure_Ioo s.wide.ne], ?_⟩⟩
   filter_upwards [z.right_inv] with t y
   exact ⟨Iff.of_eq (congrArg _ y.2.symm), Iff.of_eq (congrArg _ y.2.symm)⟩
 obtain ⟨g, z⟩ := exists_surfaceChart e.1.2 w j
 refine ⟨timeY, g, Icc a b ×ˢ univ, Ioo a b ×ˢ univ,
        ⟨z,⟨e.1.1,trivial⟩,isClosed_Icc.prod isClosed_univ,(convex_Icc ..).prod convex_univ,by rw [interior_prod_eq];simp,by
             rw [closure_prod_eq, i, closure_univ], ?_⟩⟩
 filter_upwards [z.right_inv, z.chart_cOne.continuousAt.eventually
      ((isOpen_Ioo.preimage continuous_snd.fst).eventually_mem
        (by rw [z.base]; exact k))] with t y k
 have x : (g t).2.1 ∈ Ioo l r := k
 have n : (g t).1 = t.2.1 := congrArg Prod.fst y.2
 exact ⟨⟨fun h => ⟨n.symm ▸ h.1, x.1.le, x.2.le⟩, fun h => ⟨n ▸ h.1, trivial⟩⟩,
      ⟨fun h => ⟨n.symm ▸ h.1, x⟩, fun h => ⟨n ▸ h.1, trivial⟩⟩⟩

variable {M₁ : SurfaceFrame}

lemma pack_core (h : RegularRectangle σ p a b l r) (d : EmbedsOn (σ p) (cube a b l r) M₁)
    (e : v ∈ (σ p).rectangle a b l r) (j : v ∈ core a b l r) :
    M₁ v ∈ interior (M₁ '' (σ p).rectangle a b l r) := by
 obtain ⟨g, s⟩ := exists_surfaceChart e.1.2 (h.implicitSurface _ e) (d.1 _ ⟨e.1.2, e.1.1, e.2⟩)
 rw [mem_interior_iff_mem_nhds]
 have m := s.chart_cOne.continuousAt.eventually
     (core_open.eventually_mem (show g (p, M₁ v) ∈ core a b l r by rw [s.base]; exact j))
 exact ((continuousAt_const.prodMk continuousAt_id).eventually (s.right_inv.and m)).mono
       fun _ y => ⟨_, ⟨⟨(core_cube y.2).1, y.1.1⟩, (core_cube y.2).2⟩, y.1.2⟩

lemma pack_full (h : RegularRectangle σ p a b l r) (s : RegularBoundary (σ p) a b l r)
    (d : EmbedsOn (σ p) (cube a b l r) M₁) :
    closure (interior (M₁ '' (σ p).rectangle a b l r)) = M₁ '' (σ p).rectangle a b l r := by
 refine le_antisymm (closure_minimal interior_subset
   (h.compact_rectangle.compact.image M₁.continuous).isClosed) ?_
 rintro _ ⟨x, e, rfl⟩
 obtain ⟨M, g, K, S, j⟩ := exists_convexChart_rectangle h s d e
 rw [mem_closure_iff_frequently]
 have c : Tendsto (fun w => M₁ (g (p, w))) (𝓝 (M x)) (𝓝 (M₁ x)) := by
    simpa [Function.comp_def, j.base] using
      (M₁.continuous.continuousAt.comp (j.chart_cOne.continuousAt.comp
       (f := fun w => (p, w)) (continuousAt_const.prodMk continuousAt_id))).tendsto
 have f : ∃ᶠ y in 𝓝 (M x), y ∈ S := mem_closure_iff_frequently.mp (j.closure_eq.symm ▸ j.mem)
 exact c.frequently <| (f.and_eventually ((continuousAt_const.prodMk continuousAt_id).eventually
     (j.right_inv.and j.keep))).mono fun _ w =>
      pack_core h d
       ⟨⟨(w.2.2.1.mp ((j.interior_eq ▸ interior_subset) w.1)).1, w.2.1.1⟩,
           (w.2.2.1.mp ((j.interior_eq ▸ interior_subset) w.1)).2⟩
       (w.2.2.2.mp w.1)

lemma pack_border (h : RegularRectangle σ p a b l r) (s : RegularBoundary (σ p) a b l r)
    (d : EmbedsOn (σ p) (cube a b l r) M₁) :
    frontier (M₁ '' (σ p).rectangle a b l r) = M₁ '' (σ p).border a b l r := by
 rw [(h.compact_rectangle.compact.image M₁.continuous).isClosed.frontier_eq]
 apply le_antisymm
 · rintro _ ⟨⟨x, m, rfl⟩, u⟩; exact ⟨_, ⟨m, fun i => u (pack_core h d m i)⟩, rfl⟩
 rintro _ ⟨x, ⟨e, j⟩, rfl⟩
 refine ⟨mem_image_of_mem _ e, fun i => ?_⟩
 obtain ⟨M, g, K, U, m⟩ := exists_convexChart_rectangle h s d e
 suffices m' : ∀ᶠ y in 𝓝 x, y ∈ (σ p).support → y ∈ cube a b l r by
    apply j; rw [←m.base]
    apply m.keep.self_of_nhds.2.mp
    rw [m.interior_eq, mem_interior_iff_mem_nhds]
    have t : Tendsto (fun y => g (p, y)) (𝓝 (M x)) (𝓝 x) := by
       simpa [Function.comp_def, m.base] using (m.chart_cOne.continuousAt.comp
          (f := fun y => (p, y)) (continuousAt_const.prodMk continuousAt_id)).tendsto
    exact ((t.eventually m').and
           ((continuousAt_const.prodMk continuousAt_id).eventually (m.right_inv.and m.keep))).mono
       fun _ y => y.2.2.1.mpr (y.1 y.2.1.1)
 obtain ⟨c, n⟩ := exists_surfaceChart e.1.2 (h.implicitSurface _ e) (d.1 _ ⟨e.1.2, e.1.1, e.2⟩)
 let O:=interior {y|(y∈(σ p).support → c (p,M₁ y)=y)}
 have A : x ∈ O :=
   mem_interior_iff_mem_nhds.mpr ((continuousAt_const.prodMk continuousAt_id).eventually n.left_inv)
 have C := (h.compact_rectangle).compact
 let S := M₁ '' ((σ p).rectangle a b l r \ O)
 have b : M₁ x ∉ S := by
   rintro ⟨z, ⟨g, k⟩, v⟩
   exact k ((d.2 ⟨g.1.2, g.1.1, g.2⟩ ⟨e.1.2, e.1.1, e.2⟩ v).symm ▸ A)
 filter_upwards [M₁.continuous.continuousAt.eventually (mem_interior_iff_mem_nhds.mp i),
    M₁.continuous.continuousAt.eventually (((C.diff isOpen_interior).image M₁.continuous).isClosed.isOpen_compl.eventually_mem b),
    isOpen_interior.eventually_mem A] with y u l k r
 obtain ⟨w, e, v⟩ := u
 have f:w∈O:=by by_contra q; exact l ⟨_,⟨e,q⟩,v⟩
 have g := interior_subset f e.1.2
 rw [v, interior_subset k r] at g
 rw [g]
 exact ⟨e.1.1, e.2⟩

lemma rectangleEulerCount (h : RegularRectangle σ p a b l r)
    (s : RegularBoundary (σ p) a b l r)
    (m : AdmitsProjection (σ p) a b l r)
    (bnd : EulerBound ((σ p).border a b l r) 2 0) :
    RectangleEulerCount ((σ p).rectangle a b l r) ((σ p).border a b l r) := by
 obtain ⟨d, e⟩ := m

 let S := (σ p).rectangle a b l r;let T := (σ p).border a b l r
 let K := d.projection '' S
 have j : InjOn d.projection S := fun _ i _ k v => e.2 ⟨i.1.2, i.1.1, i.2⟩ ⟨k.1.2, k.1.1, k.2⟩ v
 have c : IsCompact S := h.compact_rectangle.compact
 have δ : frontier K = d.projection '' T := pack_border h s e
 have b : T ⊆ S := sdiff_subset
 have f : EulerBound (frontier K) 2 0 :=
   δ.symm ▸ bnd.image d.projection.continuous.continuousOn (j.mono b)
 let A : RegularRegion K := ⟨c.image d.projection.continuous, pack_full h s e, f.finiteBelow⟩
 have h := A.eulerBound_of_frontier_eq_zero f.euler_eq
 let eq {U : Set SpaceTime} (u : IsCompact U) (i : InjOn d.projection U) :
     U≃ₜ (d.projection '' U) :=
   letI := isCompact_iff_compactSpace.mp u
   (d.projection.continuous.continuousOn.domRestrict.isClosedEmbedding i.injective).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (by ext; simp [image]))
 let w : S≃ₜK := eq c j
 have l := finiteBelow_homeomorph w.symm h.finiteBelow
 change RectangleEulerCount S T
 refine ⟨⟨c, l, ?_⟩, BoolMap.card c l, BoolMap.card bnd.compact bnd.finiteBelow, ?_⟩
 · unfold b0
   rw [betti_homeomorph w, betti_homeomorph ((eq bnd.compact (j.mono b)).trans
         (Homeomorph.setCongr δ.symm))]
   exact (hasEuler_homeomorph w.symm ⟨h.finiteBelow.finiteCohomology, h.euler_eq⟩).2
 intro g g' t t' m
 let k : BoolMap K := ⟨_, t.domRestrict.comp w.symm.continuous⟩
 let k' : BoolMap K := ⟨_, t'.domRestrict.comp w.symm.continuous⟩
 have q : k = k' := by
    apply RegularRegion.eq_of_eqOn_frontier A.compact
    rw [δ]
    rintro _ ⟨x, z, rfl⟩
    show k.extend (w ⟨x, b z⟩).val = k'.extend (w ⟨x, b z⟩).val
    rw [BoolMap.extend_apply _ (w ⟨x, b z⟩).prop,
        BoolMap.extend_apply _ (w ⟨x, b z⟩).prop]
    simp [k, k', m z]
 intro x j
 simpa [k, k'] using DFunLike.congr_fun q (w ⟨x, j⟩)

end

end OAI.Geometry.Skein.Projection.RegularRectangle

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter _root_.Topology
open scoped Matrix Classical ContDiff
open Lee.BasedTangle Lee.Diagram
open OAI.Topology.AlexanderSpanier
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedSurface} {t₀ : J}
variable {W : FramedSurface} {a b l r x c t : ℝ} {A B C : OrientedBoundary} {f g : SurfaceColoring}

namespace RegularRectangle
variable {d d' : Bool} {p p' : MovieMap A B}

theorem little_exists {u v : Word A B}
   (e : BoundaryReadings (σ t₀) a b l r u v) (mh : AdmitsProjection (σ t₀) a b l r)
     (k : RegularRectangle σ t₀ a b l r)
   (g : d = true → (σ t₀).genericOn a l r ∧ (σ t₀).genericOn b l r) :
    ∃p : MovieMap A B, p.source = u ∧ p.target = v ∧ TiledMap d (σ t₀) a b l r p := by
   obtain ⟨_, x, y, z⟩ :=
     e.exists_realizingMap (k.rectangleEulerCount e.regularBoundary mh e.eulerCount_boundary) mh
   exact ⟨_, x, y, .single z mh g⟩

end RegularRectangle

end

end OAI.Geometry.Skein.Projection

/-! ## Local regularity & existence for open tangles -/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter _root_.Topology
open scoped Matrix Classical ContDiff
open Lee.BasedTangle Lee.Diagram
open OAI.Topology.AlexanderSpanier
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedSurface} {t₀ p : J}
variable {W : FramedSurface} {a b l r x t : ℝ} {A B C : OrientedBoundary} {f g : SurfaceColoring}

namespace RegularRectangle

lemma edge (h : RegularRectangle σ p a b l r) (ht : t ∈ Icc a b) (hx : x ∈ Icc l r)
    (c : RegularFiber ((σ p).slice t).curve x) :
      ∃ A v, StableGraphs (framedSlices σ) (p, t) x A v := by
 have ⟨d, e⟩ := regularFiber_params c
 exact (h.genericFiberAt ht hx (FramedCurve.generic_of_regular _ _ d e)).regular_branches d e

lemma continuousAt_orderedPoint {A : OrientedBoundary} (h : RegularRectangle σ p a b l r)
    (ht : t ∈ Icc a b) (hx : x ∈ Icc l r) {v}
   (c : OrderedFiber ((σ p).slice t).curve x A v) :
  ∀ᶠ z in 𝓝 (p, t), OrderedFiber ((σ z.1).slice z.2).curve x A
    (orderedPoint ((σ z.1).slice z.2).curve x A) ∧
       ∀i, ContinuousAt (fun y : J×ℝ => orderedPoint ((σ y.1).slice y.2).curve x A i) z := by
 obtain ⟨B, w, n⟩ := h.edge ht hx ⟨_, _, c⟩
 cases c.boundary_eq n.eventually_sorted.self_of_nhds.1
 have e := (continuousAt_id.prodMk (continuousAt_const (y := x)) |>.eventually n.eventually_sorted)
 filter_upwards [e.eventually_nhds] with z d
 have l := d.self_of_nhds
 exact ⟨l.1.orderedPoint_eq ▸ l.1, fun i =>
    ((l.2 i).comp (f := fun y => (y, x)) (continuousAt_id.prodMk continuousAt_const)).congr_of_eventuallyEq
       (d.mono fun _ h => congrFun h.1.orderedPoint_eq i)⟩

lemma exists_boundaryStrands (h : RegularRectangle σ p a b l r) (d : a ≤ b) (hx : x ∈ Icc l r)
     (k : (σ p).regularSide a b x) : ∃A, ∀ᶠ q in 𝓝 p, BoundaryStrands (σ q) a b x A := by
 obtain ⟨A, I⟩ := k _ (left_mem_Icc.mpr d)
 choose B w l using k
 let f : ℝ→Bool := fun t => decide (∃v, OrderedFiber ((σ p).slice t).curve x A v)
 have b' : ∀t ∈ Icc a b, f =ᶠ[𝓝 t] fun _ => f t := by
   intro t m
   have s : ∀z : ℝ, ∀ {w}, OrderedFiber ((σ p).slice z).curve x (B t m) w →
             f z = decide (A = B t m) := by
     intro z w s
     unfold f; simp; exact ⟨by rintro ⟨_, k⟩; exact k.boundary_eq s, fun e => e.symm ▸ ⟨_, s⟩⟩
   exact ((continuousAt_const.prodMk continuousAt_id).eventually
      (h.continuousAt_orderedPoint m hx (l t m))).mono fun z g => (s z g.1).trans (s t (l _ m)).symm

 have c : ∀t ∈ Icc a b, ∃v, OrderedFiber ((σ p).slice t).curve x A v := by
    intro t e
    exact of_decide_eq_true ((locally_constant f b' isPreconnected_Icc e (left_mem_Icc.mpr d)).trans
      (decide_eq_true I))

 have e :=
   UpperCompactAt.near_uniform (p := p) (P := fun q z => OrderedFiber ((σ q).slice z).curve x A
       (boundaryPoint (σ q) x A z) ∧
       ∀i, ContinuousAt (fun y : J×ℝ => boundaryPoint (σ y.1) x A y.2 i) (q, z))
       isCompact_Icc fun t m => h.continuousAt_orderedPoint m hx (c t m).choose_spec
 exact ⟨_, e.mono fun q l =>
      ⟨fun _ m => (l _ m).1, fun _ _ m => (((l _ m).2 _).comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt⟩⟩

lemma locally_thin {t x : ℝ} (h : RegularRectangle σ p a b l r) (ht : t ∈ Icc a b)
    (hx : x ∈ Icc l r) (n : ((σ p).fiber t x).Countable)
   (v : ∀z ∈ (σ p).fiber t x, Visible ((σ p).conormal (t, x, z))) :
   ∃U∈𝓝 t, ∃V∈𝓝 x, ∀ a b l r, Icc a b ⊆ U → Icc l r ⊆ V →
       AdmitsProjection (σ p) a b l r := by
 let K:=fun z:TransversePlane=> {w:SpaceTime|w.1=z.1 ∧ w.2.1=z.2}
 have e (w : SpaceTime) (m : w ∈ K (t, x)) : w = (t, x, w.2.2) := Prod.ext m.1 (Prod.ext m.2 rfl)
 have f : ((σ p).support∩K (t, x)).Countable := by
   refine (n.image fun z => (t, x, z)).mono ?_
   intro w m; exact ⟨w.2.2,
     show (t,x,w.2.2)∈(σ p).support by rw [←e _ m.2]; exact m.1,(e _ m.2).symm⟩
 obtain ⟨d, g, z⟩ := exists_projection (fun w => (σ p).conormal w.1) (fun w => by
    rw [e w.1 w.2.2]
    have s: (t,x,w.1.2.2)∈(σ p).support:= by rw [←e w.1 w.2.2];exact w.2.1
    exact h.rank _ ⟨⟨ht,s⟩,hx⟩) f (fun w=>by
    rw [e w.1 w.2.2]
    have s: (t,x,w.1.2.2)∈(σ p).support:= by rw [←e w.1 w.2.2];exact w.2.1
    exact v _ s)

 have v : UpperCompactAt (fun y => (σ p).fiber y.1 y.2) (t, x) :=
   UpperCompactAt.back (s := fun q : (J×ℝ)×ℝ => (framedSlices σ q.1).fiber q.2) (d := (t, x))
     (fun y : TransversePlane => ((p, y.1), y.2))
     ((continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd)
     (h.upperCompactFiber _ ht _ hx)
 have k : UpperCompactAt (fun z => (σ p).support ∩ K z) (t, x) := by
    let L := fun y : TransversePlane => (σ p).fiber y.1 y.2
    have i (z : TransversePlane) :
        (σ p).support ∩ K z = (fun w : TransversePlane => (z.1, z.2, w)) '' (L z) := by
       apply Set.ext
       rintro ⟨j, x, y⟩
       constructor
       · rintro ⟨f, o⟩
         refine ⟨y, ?_, Prod.ext o.1.symm (Prod.ext o.2.symm rfl)⟩
         change (z.1, z.2, y) ∈ (σ p).support
         have g : j = z.1 := o.1
         have b : x = z.2 := o.2
         rwa [←g, ←b]
       · rintro ⟨w, a, v⟩
         have g : z.1 = j := congrArg Prod.fst v
         have b : z.2 = x := congrArg (Prod.fst ∘ Prod.snd) v
         exact ⟨v ▸ a, g.symm, b.symm⟩
    simp_rw [i]
    refine ⟨v.compact.image (continuous_const.prodMk (continuous_const.prodMk continuous_id)),
        fun o j => ?_⟩
    rename_i O
    refine (v.through (P := fun z w => (z.1, z.2, w) ∈ O) ?_).mono fun y j => image_subset_iff.mpr
      fun w e => j w e
    intro w e
    have c :
        ContinuousAt (fun y : TransversePlane×TransversePlane => (y.1.1, y.1.2, y.2)) ((t, x), w) :=
      continuousAt_fst.fst.prodMk (continuousAt_fst.snd.prodMk continuousAt_snd)
    exact (c.eventually (o.eventually_mem (j (mem_image_of_mem _ e)))).mono fun _ j _ => j
 obtain ⟨E, w, c, a⟩ := eventually_embeds (σ := σ) (a := (t, x))
    (continuousAt_const (y := p)) k (fun u m => by
      rcases u with ⟨_, _, _⟩;rcases m with ⟨s, ⟨α, β⟩⟩; change _ = t at α; change _ = x at β; exact h.implicitSurface _ ⟨⟨α.symm ▸ ht, s⟩, show Prod.fst _ ∈ Icc l r from β.symm ▸ hx⟩)
      (show EmbedsOn (σ p) (K (t, x)) d.projection from ⟨fun _ y => g ⟨_, y⟩, z⟩)
 obtain ⟨U, u, Y, y, m⟩ := mem_nhds_prod_iff.mp w
 exact ⟨_, u, _, y, fun j l r g s t => ⟨d, fun _ b => c (_, _) (m ⟨s b.2.1, t b.2.2⟩) _
       ⟨b.1, rfl, rfl⟩,
   fun _ b _ e => a (_, _) (m ⟨s b.2.1, t b.2.2⟩) _ ⟨b.1, rfl, rfl⟩ (_, _) (m ⟨s e.2.1, t e.2.2⟩) _ ⟨e.1, rfl, rfl⟩ rfl⟩⟩

lemma here (u : RegularRectangle σ p a b l r) (ht : t ∈ Icc a b)
     (o : (σ p).genericOn t l r)
     {g h}(k : OrderedFiber ((σ p).slice t).curve l A g)
     (j : OrderedFiber ((σ p).slice t).curve r B h)
     (b : l < r)
     (f : J×SpaceTime→Bool)
     (v : ∀w ∈ (σ p).horizontalSide t l r, ContinuousAt f (p, w)) :
     ∃(x : Word A B) (i : x.basedComplex.IsolatedState),
       ∀ᶠ z : J×ℝ in 𝓝 (p, t), ColoredSlice (σ z.1) z.2 l r x (fun y => f (z.1, y)) i := by
  obtain ⟨_, _, x, i, d⟩ := stable_coloredReading (p := (p, t)) (curves (framedSlices σ)) b
    (show RegularFiber ((σ p).slice t).curve l from ⟨_, _, k⟩)
    (show RegularFiber ((σ p).slice t).curve r from ⟨_, _, j⟩)
    (fun x h => (u.genericFiberAt ht h (o _ h)).generic_event)
    (fun z => f (z.1.1, z.1.2, z.2))
    (fun w h => (v (t, w) ((mem_horizontalSide_iff b.le).mp h)).comp (f := fun y : (J×ℝ)×Space => (y.1.1, y.1.2, y.2))
      (continuousAt_fst.fst.prodMk (continuousAt_fst.snd.prodMk continuousAt_snd)))
  cases k.boundary_eq d.self_of_nhds.1.ends.2.1.choose_spec
  cases j.boundary_eq d.self_of_nhds.1.ends.2.2.choose_spec
  exact ⟨_, _, d⟩

lemma lay_small (h : RegularRectangle σ t₀ a b l r) (m : a < b) (d : l < r)
    (p : AdmitsProjection (σ t₀) a b l r)
    (s : (σ t₀).regularSide a b l) (t : (σ t₀).regularSide a b r)
    (e : (σ t₀).genericOn a l r) (f : (σ t₀).genericOn b l r) : HasTiling (σ t₀) a b l r := by
  let A := (h.exists_boundaryStrands m.le ⟨le_rfl, d.le⟩ s).choose_spec.self_of_nhds
  let B := (h.exists_boundaryStrands m.le ⟨d.le, le_rfl⟩ t).choose_spec.self_of_nhds

  have U := left_mem_Icc.mpr m.le
  have V := right_mem_Icc.mpr m.le
  obtain ⟨_, _, a⟩ := h.here U e (A.all _ U) (B.all _ U) d (fun _ => false)
      (fun _ _ => continuousAt_const)
  obtain ⟨_, _, b⟩ := h.here V f (A.all _ V) (B.all _ V) d (fun _ => false)
      (fun _ _ => continuousAt_const)
  obtain ⟨p, _, _, k⟩ := little_exists (d := true)
     ⟨m, A, B, a.self_of_nhds.1.read, b.self_of_nhds.1.read, e.ten, f.ten⟩ p h fun _ => ⟨e, f⟩
  exact ⟨_, _, _, k⟩

lemma seg (d : RegularRectangle σ p a b l r) (ht : t ∈ Icc a b) (hx : x ∈ Icc l r)
     (k : RegularFiber ((σ p).slice t).curve x) :
     ∀ᶠ s in 𝓝 t, RegularFiber ((σ p).slice s).curve x := by
   obtain ⟨_, _, w⟩ := k
   exact ((continuousAt_const.prodMk continuousAt_id).eventually
       (d.continuousAt_orderedPoint ht hx w)).mono fun _ u => ⟨_, _, u.1⟩

lemma locally (u : l < r) (m : t ∈ Icc a b)
    (p : RegularFiber ((σ t₀).slice t).curve l)
    (q : RegularFiber ((σ t₀).slice t).curve r)
    (h : RegularRectangle σ t₀ a b l r) (e : LocallyProjectable (σ t₀) t l r) :
    locallyExtends (σ t₀) a b t l r := by
  apply interval_induction (P := locallyExtends (σ t₀) a b t) l r u p q
  · rintro x y i j _ _ ⟨s, f, g, k, w⟩ ⟨s', f', g', k', w'⟩
    exact ⟨max s s', min f f', max_lt g g', lt_min k k',
      fun _ _ v z a b c p q =>
       (w _ _ (le_max_left _ _ |>.trans v) (z.trans (min_le_left ..)) a b c
          (p.part le_rfl j.le) (q.part le_rfl j.le)).row
       (w' _ _ (le_max_right _ _|>.trans v) (z.trans (min_le_right ..)) a b c
          (p.part i.le le_rfl) (q.part i.le le_rfl))⟩
  · exact e.frequently_regular
  intro z g
  obtain ⟨U, w, V, n, f⟩ := RegularRectangle.locally_thin h m g (e.countable _ g) (e.visible _ g)

  obtain ⟨x, y, d, k, o⟩ := exists_Icc_mem_subset_of_mem_nhds n
  refine ⟨_, k, ?_⟩
  intro i h₁ j h₂ li ij jr vi vj
  have sub := (Icc_subset_Icc h₁.1 h₂.2).trans o
  obtain ⟨r, s, a', b', c⟩ := exists_Icc_mem_subset_of_mem_nhds
     (inter_mem w ((h.seg m ⟨li, ij.le.trans jr⟩ vi).and (h.seg m ⟨li.trans ij.le, jr⟩ vj)))
  have hz : t ∈ interior (Icc r s) := mem_interior_iff_mem_nhds.mpr b'
  rw [interior_Icc] at hz
  refine ⟨r, s, hz.1, hz.2, fun y z i₁ j₂ l p q ui uj => ?_⟩
  have g := (Icc_subset_Icc i₁ j₂).trans c
  exact lay_small (h.part l q li jr) p ij (f _ _ _ _ (g.trans inter_subset_left) sub)
      (fun t k => (g k).2.1) (fun t k => (g k).2.2) ui uj

theorem hasTiling (h : RegularRectangle σ t₀ a b l r) (e : AdmitsSubdivision (σ t₀) a b l r) :
    HasTiling (σ t₀) a b l r := by
  apply interval_induction (C := fun t => (σ t₀).genericOn t l r) (P := fun a b => HasTiling
      (σ t₀) a b l r) a b e.span e.down e.up
  · exact fun _ _ _ _ f g => f.v g
  · exact e.frequently_generic
  intro t m
  obtain ⟨c, f, n, v, k⟩ :=
    RegularRectangle.locally e.wide m (e.left _ m) (e.right _ m) h (e.all _ m)
  exact ⟨_, Icc_mem_nhds n v, fun i p j q => k i j p.1 q.2⟩

end RegularRectangle

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection.ConstantSlices

open scoped Matrix Classical _root_.Topology ContDiff
open Function Set Filter
noncomputable section

open Lee Lee.BasedTangle Lee.Diagram Lee.Complexes Lee.Complexes.ChainComplex
  OAI.Topology.AlexanderSpanier
open FramedSurface
variable {a b l r x y : ℝ} {L : FramedCurve} {W : FramedSurface} {A B : OrientedBoundary}
variable {u : Word A B}

local notation "W0" => constantMovie L
lemma boundaryStrands {p : Fin A.n→TransversePlane} (d : OrderedFiber L.curve x A p) :
    BoundaryStrands W0 a b x A := by
 have q (t:ℝ) : boundaryPoint W0 x A t=p := by unfold boundaryPoint; rw [slice_constantMovie, d.orderedPoint_eq]
 refine ⟨fun t _ => ?_, fun i => ?_⟩
 · rw [q, slice_constantMovie]; exact d
 exact continuousOn_const.congr (fun t _ => congrFun (q t) i)

lemma horizontalReading (x : Word A B) (h : ReadsMovie L.curve l r x) (t : ℝ) :
    HorizontalReading W0 t l r x := by
  unfold HorizontalReading; rwa [slice_constantMovie]

variable {v : Word A B} (n : RegularSlab (fun _ : ℝ => constantMovie L) 0 a b)
  (h : AdmitsSubdivision (constantMovie L) a b l r)
include n h

open Lee.Diagram.Word

omit n in
lemma admitsSubdivision {l' r' : ℝ} {A B : OrientedBoundary} {U : Word A B} (u : l ≤ l')
    (v : r' ≤ r) (z : ReadsMovie L.curve l' r' U) :
    AdmitsSubdivision W0 a b l' r' := by
 refine ⟨?_, h.down.part u v, h.up.part u v, fun t m => (h.frequently_generic t m).mono fun _
     q => q.part u v, ?_⟩
 · let i := z.ends
   exact ⟨h.span, i.1, (boundaryStrands i.2.1.choose_spec).regularSide,
       (boundaryStrands i.2.2.choose_spec).regularSide, h.base.part u v, h.cap.part u v⟩
 · intro t m
   let g := h.all t m
   exact ⟨fun x k => g.frequently_regular x ⟨u.trans k.1, k.2.trans_le v⟩,
       fun _ i => g.countable _ ((Icc_subset_Icc u v) i), fun x i => g.visible x
       ((Icc_subset_Icc u v) i)⟩

end

end OAI.Geometry.Skein.Projection.ConstantSlices

namespace OAI.Geometry.Skein.Projection.IdentityMovie

open scoped Matrix Classical _root_.Topology ContDiff
open Function Set Filter
noncomputable section

open Lee Lee.BasedTangle Lee.Diagram Lee.Complexes Lee.Complexes.ChainComplex
  OAI.Topology.AlexanderSpanier ConstantSlices FramedSurface
variable {σ : ℝ→ FramedSurface} {o a b l r t x y : ℝ} {L : FramedCurve} {W : FramedSurface}
  {A B : OrientedBoundary} {u : Word A B}

variable (h : RegularRectangle σ o a b l r)

lemma surjective_conormal (z : x ∈ Icc l r) {v} (j : v ∈ (σ o).fiber t x)
    (e : (σ o).genericOn t l r) :
 Surjective (((σ o).slice t).conormal (x, v)) := by
 by_cases q : vx (((σ o).slice t).conormal (x, v)) = 0
 · exact surjective_frame ((ContinuousLinearMap.fst ..) ∘L ContinuousLinearMap.snd ..)
     (((e x z).fold _ j q).1)
 exact surjective_frame (ContinuousLinearMap.fst ..) q

include h
lemma locally_projectable (i : t ∈ Icc a b) (e : (σ o).genericOn t l r) :
    LocallyProjectable (σ o) t l r := by
 refine ⟨fun x z => (h.genericFiberAt i (Ico_subset_Icc_self z)
       (e _ (Ico_subset_Icc_self z))).generic_event.frequently_regular,
    fun x z => (h.genericFiberAt i z (e _ z)).finite_fiber.countable, fun x z u j => visible _ fun g => ?_⟩
 have j' : ((σ o).slice t).conormal (x, u) e₃ = 0 := g.1
 have v : vx (((σ o).slice t).conormal (x,u))=0:=by simp [vx,j',det]
 exact ((e x z).fold u j v).1 (by simp [vy, j', det])

/-- No projection events along t. -/
lemma admits_subdivision (i : a < b) (j : l < r) (e : (σ o).regularSide a b l)
    (p : (σ o).regularSide a b r)
  (n : ∀ t ∈ Icc a b, (σ o).genericOn t l r) : AdmitsSubdivision (σ o) a b l r := by
 have f := n a (left_mem_Icc.mpr i.le)
 have g := n b (right_mem_Icc.mpr i.le)
 refine ⟨⟨i, j, e, p, f.ten, g.ten⟩, f, g, fun t k => ?_, fun x y => locally_projectable h y
     (n _ y)⟩
 exact Eventually.frequently ((eventually_mem_set.mpr (Ioo_mem_nhdsGT k.2)).mono fun _ y => n _
     ⟨k.1.trans (le_of_lt y.1), y.2.le⟩)

omit h

lemma rectangle_eq_prod (j : l < r) :
    (constantMovie L).rectangle a b l r = Icc a b ×ˢ L.curve.band l r := by
 ext x
 change ((x.1 ∈ Icc _ _ ∧ x.2 ∈ L.support) ∧ x.2.1 ∈ Icc l r) ↔ _
 simp only [mem_prod_eq, OrientedCurve.band, OrientedCurve.restrict, mem_inter_iff, mem_preimage,
     uIcc_of_lt j, FramedCurve.curve]
 tauto

lemma euler_eq_boundaryCard (z : ReadsMovie L.curve l r u) (v : a ≤ b) :
    Topology.AlexanderSpanier.χ ((constantMovie L).rectangle a b l r) = boundaryCard A B := by
 obtain ⟨c, M, k⟩ := ReadsStates.eulerCount z
 have m := two_mul_boundaryCard u
 have : Nonempty (Icc a b) := ⟨⟨_, left_mem_Icc.mpr v⟩⟩
 have : CompactSpace (L.curve.band l r) := isCompact_iff_compactSpace.mp M.compact
 let : ContractibleSpace (Icc a b) := (convex_Icc ..).contractibleSpace ⟨_, left_mem_Icc.mpr v⟩
 convert M.euler_eq using 1
 rw [rectangle_eq_prod z.ends.1]
 calc
   _ = Topology.AlexanderSpanier.χ (Icc a b × L.curve.band l r) := Complex.euler_equiv (homeomorphEquiv (Homeomorph.Set.prod _ _))
   _ = _ := Complex.euler_equiv fun i => (LinearEquiv.ofBijective _ (bijective_snd ℚ (L.curve.band l r) (Y := Icc a b) _)).symm
 · omega

lemma unique_extension (j : AdmitsSubdivision (constantMovie L) a b l r) :
    UniqueExtension (constantMovie L) a b l r u u := by
 intro i k f g x y p m
 let R := (constantMovie L).rectangle a b l r
 have K := rectangle_eq_prod (a := a) (b := b) (L := L) j.wide
 have v : p ∈ Icc a b ×ˢ L.curve.band l r := K ▸ m
 have n (w : SurfaceColoring) (k : ContinuousOn w R) : w p = w (a, p.2) :=
    isPreconnected_Icc.constant
     (k.comp (continuous_id.prodMk continuous_const).continuousOn (fun t (u : t ∈ Icc a b) => (show (t, p.2) ∈ (constantMovie L).rectangle a b l r from K ▸ ⟨u, v.2⟩)))
     v.1 (left_mem_Icc.mpr j.span.le)
 have d : (constantMovie L).horizontalSide a l r ⊆ R := by rintro ⟨_,_,_⟩ ⟨rfl,t,r⟩; exact ⟨⟨left_mem_Icc.mpr j.span.le,t⟩,r⟩
 have δ := (x.bottom.full y.bottom (x.cont.mono d) (y.cont.mono d)).mp (rfl|>.trans (rfl : i = i))
 refine (n f x.cont).trans ((δ (?_) ).trans (n g y.cont).symm)
 apply (mem_horizontalSide_iff j.wide.le).mp
 rw [slice_constantMovie]; exact v.2

local notation "W0" => constantMovie L
variable {v : Word A B}
open Lee.Diagram.Word
-- Inputs can even vary by knot interiors.
lemma exists_tiledMap (h : RegularRectangle σ o a b l r) (e : BoundaryReadings (σ o) a b l r u v)
    (z : AdmitsSubdivision (σ o) a b l r) :
    ∃ p : MovieMap A B, p.source = u ∧ p.target = v ∧ TiledMap true (σ o) a b l r p := by
 obtain ⟨C, D, p, t⟩ := h.hasTiling z
 cases e.west.boundary_eq t.boundaryReadings.west z.span.le
 cases e.east.boundary_eq t.boundaryReadings.east z.span.le
 exact ⟨p, t.boundaryReadings.south.word_eq e.south, t.boundaryReadings.north.word_eq e.north, t⟩

variable (n : RegularRectangle (fun _ : ℝ => constantMovie L) 0 a b l r)
  (j : AdmitsSubdivision (constantMovie L) a b l r)
include n j
private lemma constant_tiledMap {u : Word A B} (w' : ReadsMovie L.curve l r u)
    (i : ThinSimple u.basedComplex) :
    TiledMap true W0 a b l r (MovieMap.identity u) := by
 let z : BoundaryReadings W0 a b l r u u :=
   ⟨j.span, boundaryStrands w'.ends.2.1.choose_spec, boundaryStrands w'.ends.2.2.choose_spec,
       horizontalReading u w' _, horizontalReading u w' _, j.base, j.cap⟩
 obtain ⟨⟨C, E, p, f, w⟩, e, d, t⟩ := IdentityMovie.exists_tiledMap n z j
 cases e; cases d
 have m := t.realizesMap.q_eq
 change p = boundaryCard A B - Topology.AlexanderSpanier.χ _ at m
 rw [euler_eq_boundaryCard w' j.span.le, sub_self] at m
 subst p
 exact t.eqv (.mk (i.simpleEndomorphisms.normalized w one_mem_hom C.basedComplex.baseState.prop
       C.basedComplex.baseState.prop (t.realizesMap.base_coeff (unique_extension j))
       (by exact Matrix.one_apply_eq _)))

theorem identity_tiledMap (x : ReadsMovie L.curve l r u) :
    TiledMap true (constantMovie L) a b l r (MovieMap.identity u) := by
 suffices p :
     ∀ {l' r' : ℝ}{A B : OrientedBoundary} {u : Word A B}{f : Space→Bool} {s},
       (ReadsStates L.curve f l' r' u s)→ (l ≤ l')→ r' ≤ r →TiledMap true W0 a b l' r'
       (MovieMap.identity u) from p x le_rfl le_rfl
 intro _ _ A B u f s m x y
 induction m with
 | box p a =>
   have z := p.reads
   apply constant_tiledMap (n.part le_rfl le_rfl x y) (admitsSubdivision j x y z) z
   cases p
   · exact Word.Simplicity.of_invertible IsBraid.home.invertible
   rename_i t d i w
   exact Word.Simplicity.singleton t
 | chain d e p q =>
   simpa only [MovieMap.horizontal_identity] using (p x (e.ends.1.le.trans y)).row
     (q (x.trans d.ends.1.le) y)

end

end OAI.Geometry.Skein.Projection.IdentityMovie
