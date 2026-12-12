import OAI.Geometry.Skein.ArityExtension.RelativeIsotopy

/-!
Arrange three slots in distinct quadrants to compare two cuts, each separating a pair of slots from
the third.
-/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

open BallIsotopy
variable {f : AmbientBall S} {A : FramedLink} (F : BallFilling f A)

def slotComplement := f.inside \ bodies F.slots

def freeRegion := slotComplement F \ F.sheet.support

lemma isOpen_slotComplement : IsOpen (slotComplement F) :=
  f.inside_open.sdiff (bodies_closed _)

lemma isOpen_freeRegion : IsOpen (freeRegion F) := by
  have i : slotComplement F ⊆ F.puncturedRegion :=
    fun _ a => ⟨f.inside_sub a.1, mt (fun y => holes_subset _ y) a.2⟩

  rw [show freeRegion F = slotComplement F \ (F.sheet.support ∩ F.puncturedRegion) from by unfold freeRegion; tauto_set]
  exact (isOpen_slotComplement F).sdiff F.bound.isClosed

lemma isPreconnected_diff_bodies {E : Set S.X} (o : IsOpen E) (p : IsPreconnected E)
    (l : List (SeparatingCut.Slot S)) (d : l.Pairwise SeparatingCut.Slot.Apart) (h : bodies l ⊆ E) :
    IsPreconnected (E\bodies l) := by
  induction l with
  | nil => simpa
  | cons s l ih =>
    rw [List.pairwise_cons] at d
    rw [bodies_cons, union_subset_iff] at h
    have v : s.port.body ⊆ E\bodies l :=
      fun x k => ⟨h.1 k, by
        intro e; obtain ⟨j, a, w⟩ := (mem_bodies _).mp e
        exact disjoint_left.mp (d.1 j a) k w⟩

    rw[bodies_cons, union_comm, ←sdiff_sdiff]
    exact s.port.isPreconnected_diff_ball v (o.sdiff (bodies_closed _)) (ih d.2 h.2)

lemma isPreconnected_freeRegion : IsPreconnected (freeRegion F) :=
  F.sheet.isPreconnected_diff_support (isOpen_slotComplement F) (isPreconnected_diff_bodies f.inside_open (by obtain ⟨B, t⟩ := exists_chart_interior f; rw[←t]; exact B.isConnected_region.2) _ F.apart F.bodies)

lemma freeRegion_nonempty : (freeRegion F).Nonempty := by
  obtain ⟨B, t⟩ := exists_chart_interior f
  have h:¬f.inside ⊆ bodies F.slots := fun k =>
    not_isCompact_region B (t ▸ ((k.antisymm F.bodies) ▸ (bodies_closed _).isCompact))
  obtain ⟨x, k, j⟩ := Set.not_subset.mp h
  obtain ⟨y, a, b⟩ := F.sheet.dense_compl.exists_mem_open (isOpen_slotComplement F) ⟨x, k, j⟩
  exact ⟨y, b, a⟩

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

private def unitBallChart :
    Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace AmbientSpace AmbientSpace where
  __ := OpenPartialHomeomorph.univUnitBall.toPartialEquiv
  open_source := isOpen_univ
  open_target := Metric.isOpen_ball
  contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
  contMDiffOn_invFun := OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn

private lemma oriented_unitBallChart : ℬ.PreservesOrientation ℬ unitBallChart := by
  apply ℬ.chart_preservesOrientation; intro x i
  apply (ℬ.positive_iff_of_isPreconnected isPreconnected_univ unitBallChart (by intro x k; exact k)
    (mem_univ (0 : AmbientSpace)) (mem_univ x)).mp
  change 0 < (unitBallChart.tangent 0).det
  let f := fun x : AmbientSpace => (√(1 + ‖x‖ ^ 2))⁻¹
  have d : DifferentiableAt ℝ f 0 := by
    have : DifferentiableAt ℝ (fun x : AmbientSpace=>‖x‖^2) 0 := differentiableAt_id.norm_sq ℝ
    unfold f; fun_prop (disch := norm_num)
  rw [tangent, mfderiv_eq_fderiv]
  exact show 0 < (fderiv ℝ (f • (id : AmbientSpace → AmbientSpace)) 0).det from by
    rw [(d.hasFDerivAt.smul (hasFDerivAt_id ..)).fderiv]
    simp [f]
    change 0 < (LinearMap.id (R := ℝ) (M := AmbientSpace)).det
    simp

variable {b f : AmbientBall S} {L : FramedLink} {F : BallFilling f L}

private lemma exists_radial_chart (b : AmbientBall S) :
    ∃ c : Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace AmbientSpace S.X, c.source = univ ∧
      c.target = b.inside ∧
      ℬ.PreservesOrientation S.orientation c ∧ ∀ q : Normal, ∀ x,
        (q x < 0 ↔ height b q (c x) < 0) ∧ (q x = 0 ↔ height b q (c x) = 0) := by

  let c := unitBallChart.trans b.chart
  have h : unitBallChart.target ⊆ b.chart.source :=
    Metric.ball_subset_closedBall.trans b.disk_subset_source
  have g (x) := h (unitBallChart.mem_target (x := x) (by trivial))
  have a : c.source = univ := eq_univ_of_forall fun x => ⟨trivial, g x⟩
  refine ⟨c, a, ?_, ℬ.preservesOrientation_comp oriented_unitBallChart b.preserves_orientation, ?_⟩
  · ext x; exact ⟨fun i => ⟨_, i.2, b.chart.apply_symm_apply i.1⟩, by
      rintro ⟨x, h, rfl⟩
      have k := b.disk_subset_source (Metric.ball_subset_closedBall h)
      exact And.intro (b.chart.mem_target k) ((b.chart.symm_apply_apply k).symm ▸
        (show x ∈ unitBallChart.target from h) : b.chart.symm (b.chart x) ∈ unitBallChart.target)⟩
  intro q x
  change (q x < 0 ↔ q (b.chart.symm (b.chart (unitBallChart x))) < 0) ∧ _
  change _ ∧ (q x = 0 ↔ q (b.chart.symm (b.chart (unitBallChart x))) = 0)
  rw [b.chart.symm_apply_apply (g x)]
  have k:0<(√(1+‖x‖^2))⁻¹ := by positivity
  rw [show unitBallChart x = (√(1+‖x‖^2))⁻¹•x from rfl, map_smul, smul_neg_iff_of_pos_left k,
      smul_eq_mul, mul_eq_zero_iff_left k.ne']
  exact ⟨Iff.rfl, Iff.rfl⟩

lemma exists_cut_aligned_both {r l : List (SeparatingCut.Slot S)} {K : Set S.X} (q t : Normal)
    (fits : b.inside ⊆ f.inside) (ex : F.slots = r++l)
    (safe : Disjoint b.inside (bodies l))
    (miss : Disjoint (wall b q∪wall b t) F.sheet.support)
    (k : IsClosed K) (p : K ⊆ b.inside) (qb : bodies r ⊆ K) :
    ∃ a : AmbientBall S, ∃ L, a.body ⊆ b.inside ∧ K ⊆ a.inside ∧ SubballCut F r l a L ∧
      Aligned q a b ∧ Aligned t a b := by
  obtain ⟨c, u, y, o, rates⟩ := exists_radial_chart b
  let D : RadialChart S (ballPiece f L) := ⟨c, u, y ▸ fits, o⟩

  obtain ⟨x₀, i⟩ := D.enclose (y ▸ p) k.isCompact
  let V : Set SphereCylinder := Icc x₀ (x₀+1) ×ˢ univ
  have a : Disjoint (D.cylinderChart '' V) (D.ball x₀).inside := by
    apply disjoint_left.mpr; rintro _ ⟨x, k, rfl⟩
    exact D.not_mem_interior_of_ge k.1.1
  have n : D.cylinderChart '' V ⊆ b.inside := by
    rintro _ ⟨z, p, rfl⟩; rw [←y]; exact D.chart.mem_target (x := RadialCoordinates.radial z) (D.source_eq.symm ▸ trivial)
  obtain ⟨τ, j, w⟩ := D.exists_straight_slice F (x := x₀) (y := x₀+1) (by
                                                           rw [ex, bodies_append]
                                                           exact disjoint_union_right.mpr
                                                             ⟨a.mono_right (qb.trans i),
                                                              safe.mono_left n⟩) (lt_add_one x₀)
  let W := wall b q∪wall b t
  let U:Set ThreeSphere := {x|q x≠0}∩{x|t x≠0}
  have ok : IsOpen U :=
    (isClosed_singleton.preimage (q.continuous.comp continuous_subtype_val)).isOpen_compl.inter
      (isClosed_singleton.preimage (t.continuous.comp continuous_subtype_val)).isOpen_compl
  have th (r : Normal) (p : SphereCylinder) : D.cylinderChart p ∈ wall b r ↔ r p.2 = 0 := by
    have k : c (Real.exp p.1 • (p.2 : AmbientSpace)) ∈ b.body :=
      b.inside_sub (y ▸ c.mem_target (u.symm ▸ trivial))
    change D.cylinderChart p ∈ _ at k
    rw [wall, mem_inter_iff, and_iff_right k]; change height b r (c (Real.exp p.1 • (p.2 : AmbientSpace))) = 0 ↔ _
    rw [← (rates _ _).2, map_smul]; simp [Real.exp_ne_zero]
  have e (p : SphereCylinder) : D.cylinderChart p ∉ W ↔ p.2 ∈ U := by
    rw [show W = _ from rfl, Set.mem_union, th, th, not_or];rfl
  have stand : w.strand.support ⊆ U := by
    intro x k
    have p :=
      (F.sheet.mem_pushforward D.cylinderChart.symm (show (τ, x) ∈
            D.cylinderChart.source by simp)).mp ((w.strand_mem _).mp k)
    exact (e (τ, x)).mp (disjoint_right.mp miss p)
  let B := Icc x₀ (x₀+1) ×ˢ U
  have qv : D.cylinderChart '' B ⊆ D.cylinderChart '' V :=
    image_mono (prod_mono Subset.rfl (subset_univ _))
  obtain ⟨γ, by', h, l, g⟩ :=
    Straightening.realize_by_isotopy (P := Euclidean 3) D.cylinderChart w (show B ⊆
        D.cylinderChart.source from D.cylinderChart_source.symm ▸ subset_univ _)
    (Icc_mem_nhds j.1 j.2) isCompact_Icc w.closed.isCompact ok stand
  have A (r : Normal) (d : wall b r ⊆ W) : γ.IsotopicIn (b.inside\wall b r) := by
    apply by'.mono
    rintro _ ⟨x, k, rfl⟩; exact ⟨n (qv (mem_image_of_mem _ k)), mt (fun t => d t) ((e _).mpr k.2)⟩
  have m:=by'.within.mono (qv.trans n)
  have s : γ.SupportedIn (ballPiece f L).freeRegion := m.mono fits
  have z := RadialChart.Straighten.aligned D F w h s l (fun i => g i (by simp))
  let f := D.ball τ
  let r := pushPort γ.symm f
  have t' : f.body ⊆ b.inside := by
    change (D.ball τ).body ⊆ _
    rw [D.body, ←y]; exact image_subset_iff.mpr fun _ _ => D.chart.mem_target (D.source_eq.symm ▸ trivial)
  have u : K ⊆ r.inside := by
    rw [pushPort_inside]
    intro x n
    refine ⟨x, (D.ball_mono j.1.le).1 (i n), (by'.mono qv).within.symm.apply
        (disjoint_right.mp a (i n))⟩
  have g : r.body ⊆ b.inside := by
    rw [pushPort_body]; exact image_subset_iff.mpr ((m.symm.mapsTo Subset.rfl).mono t' Subset.rfl)
  have aligned (v : Normal) (d : wall b v ⊆ W) : Aligned v r b := by
    have e (v : Normal) (x : AmbientSpace) : v x < 0 ↔ height b v (f.chart x) < 0 := by
      change _ ↔ height b v (c (Real.exp τ•x)) < _
      rw [←(rates _ _).1, map_smul, smul_neg_iff_of_pos_left (Real.exp_pos _)]
    exact Aligned.move (Aligned.of_chart fun x _ => ⟨e _ _, e _ _⟩) (t'.trans b.inside_sub)
      (A v d).symm
  refine ⟨r, RadialChart.Straighten.link D F w, g, u, ⟨g.trans fits, ex, qb.trans u,
        safe.mono_left g, fun x p => ?_⟩, aligned q subset_union_left, aligned t subset_union_right⟩
  let L := RadialChart.Straighten.link D F w
  have k : γ.f x ∈ f.boundary := by
    obtain ⟨t, r', rfl⟩ := p
    change γ.f (γ.f.symm _) ∈ _
    rw [γ.f.apply_symm_apply]; exact ⟨t, r', rfl⟩
  change F.frame =ᶠ[𝓝 x] (L.cone.pushforward (f.chart.trans γ.symm.chart)).frame
  rw [← FramedSubmanifold.pushforward_pushforward]
  filter_upwards [(γ.f.continuous.tendsto _).eventually (z _ k)] with y e
  change (F.sheet.pushforward γ.chart).frame (γ.f y) = (L.cone.pushforward f.chart).frame _ at e
  rw [FramedSubmanifold.pushforward_frame _ _ (show y ∈ γ.symm.chart.target from trivial)]
  change _ = ((L.cone.pushforward f.chart).frame (γ.f y)).comp (γ.chart.tangent y)
  rw [←e]; ext v : 1; exact (F.sheet.pushforward_frame_apply _ (show y ∈ γ.chart.source from trivial) _).symm

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

open BallIsotopy
variable {E : Set S.X}

private lemma isPreconnected_diff_walls (P : AmbientBall S) (d t : Normal)
    (o : IsOpen E) (p : IsPreconnected E) (z : P.body ⊆ E) :
    IsPreconnected (E\(P.chart '' modelWalls d t)) := by
  let W := P.chart '' modelWalls d t
  rcases (E\W).eq_empty_or_nonempty with h|⟨x,i⟩
  · exact h ▸ isPreconnected_empty
  apply isPreconnected_of_forall x
  intro y j
  let D := E \ {x, y}
  have r:({x,y}:Set S.X).Finite := by simp
  have u : W ⊆ D :=
    subset_sdiff.mpr ⟨(image_mono inter_subset_left).trans z, by simp[i.2, show y ∉ W from j.2]⟩
  have zero : P.chart 0 ∈ D := u (mem_image_of_mem P.chart (by simp [modelWalls, closedDisk]))
  have h : IsConnected D :=
    ⟨⟨_, zero⟩, isPreconnected_diff_finite o p r⟩
  obtain ⟨U, g, f⟩ :=
    exists_chart_covering_finite (o.sdiff r.isClosed) h (singleton_subset_iff.mpr zero)
      (finite_singleton _)
  obtain ⟨b, k, v⟩ := exists_ball_covering_compact U isCompact_singleton g
  have e := v.trans (subset_closure.trans f)
  obtain ⟨γ, c, n, -, w⟩ :=
    WallContraction.exists_contraction_into ((o.sdiff r.isClosed : IsOpen D).isClosed_compl)
    (disjoint_compl_left.mono_right u)
    (b.inside_open.mem_nhds (singleton_subset_iff.mp k))

  let m : PositiveDiffeomorph S := γ.step 1
  have a : m.SupportedIn D := (SmoothFamily.isotopicIn c n).within
  refine ⟨m.f.symm '' (E \ b.body), ?_, ⟨x, ⟨i.1, fun p => (e p).2 (mem_insert _ _)⟩,
    a.symm.apply (fun p=>p.2 (mem_insert _ _))⟩, ⟨y,⟨j.1,fun p=> (e p).2 (by simp)⟩,
    a.symm.apply (fun p=>p.2 (by simp))⟩,
    (b.isPreconnected_diff_ball (e.trans sdiff_subset) o p).image _ m.f.symm.continuous.continuousOn⟩
  rintro _ ⟨x, h, rfl⟩
  exact ⟨a.symm.mapsTo sdiff_subset h.1, fun j => h.2 (b.inside_sub (m.f.apply_symm_apply x ▸ w j))⟩

private lemma exists_related_of_forall₂ {α β} {R : α→β→Prop} {l k} (h : List.Forall₂ R l k) :
    ∀ i ∈ l, ∃ j ∈ k, R i j := by
  induction h with
  | nil =>simp
  | @cons x y _ _ r _ i =>
    intro t h
    rcases List.mem_cons.mp h with rfl|p
    · exact ⟨_, List.mem_cons_self, r⟩
    obtain ⟨y, k, r⟩ := i _ p; exact ⟨_, List.mem_cons_of_mem _ k, r⟩

lemma forall₂_imp_of_mem {α β} {R T : α→β→Prop} {x y} (w : List.Forall₂ R x y)
    (h : ∀ s t, s ∈ x→ t ∈ y → R s t → T s t) : List.Forall₂ T x y := by
  induction w with
  | nil => exact .nil
  | cons a _ i=> exact .cons (h _ _ List.mem_cons_self List.mem_cons_self a) (i fun s t v w=>h s t (List.mem_cons_of_mem _ v) (List.mem_cons_of_mem _ w))

lemma exists_move_ordered_slots (l : List (SeparatingCut.Slot S)) (k : List (Set S.X))

    (o : IsOpen E) (p : IsPreconnected E)
    (v : l.Pairwise SeparatingCut.Slot.Apart) (q : bodies l ⊆ E)
    (t : ∀ D ∈ k, IsOpen D ∧ D ⊆ E ∧ D.Nonempty)
    (a : k.Pairwise Disjoint) (e : l.length = k.length) :
    ∃ m : PositiveDiffeomorph S, m.IsotopicIn E ∧ List.Forall₂ (fun s D => MapsTo m.f s.port.body D) l k := by
  induction l generalizing k with
  | nil => have i:k=[] := List.length_eq_zero_iff.mp e.symm; subst k
           exact ⟨_, SmoothFamily.isotopicIn (γ := SmoothFamily.still (PositiveDiffeomorph.refl _))
               rfl (fun _ _ => Eventually.of_forall fun _ _ => rfl), .nil⟩
  | cons s l ih =>
    cases k with
    | nil =>simp at e
    | cons D k =>
      obtain ⟨i, y⟩ := List.pairwise_cons.mp v
      obtain ⟨d, j⟩ := List.pairwise_cons.mp a
      rw[bodies_cons, union_subset_iff] at q
      obtain ⟨m, b, w⟩ := ih k y q.2 (fun _ h => t _ (List.mem_cons_of_mem _ h)) j (Nat.succ.inj e)
      let l' := l.map (Slot.push m)
      have h : l'.Pairwise SeparatingCut.Slot.Apart :=
        List.pairwise_map.mpr (y.imp (@Slot.Apart.push _ m))
      have z : bodies l' = m.f '' bodies l := push_bodies ..
      have u : s.Apart s → False :=
        fun k => disjoint_left.mp k s.port.center_body s.port.center_body
      let s' := Slot.push m s
      have r : s'.port.body = m.f '' s.port.body := pushPort_body ..
      have x := b.within.mapsTo Subset.rfl
      obtain ⟨g, c, f⟩ := t _ List.mem_cons_self

      have P : Disjoint D (bodies l') := by
        rw[z]; apply disjoint_right.mpr
        rintro _ ⟨x, h, rfl⟩
        obtain ⟨s, t, q⟩ := (mem_bodies _).mp h
        obtain ⟨J, y, a⟩ := exists_related_of_forall₂ w _ t
        exact disjoint_right.mp (d _ y) (a q)
      obtain ⟨n, h, Q⟩ :=
        exists_move_slots_into (List.pairwise_singleton SeparatingCut.Slot.Apart s')
        (o.sdiff (bodies_closed _))
        (isPreconnected_diff_bodies o p l' h (z ▸ (image_mono q.2).trans x.image_subset)) (by
          rw [bodies_cons, bodies_nil, union_empty, r, z]
          rintro _ ⟨x, h, rfl⟩; refine ⟨b.within.mapsTo Subset.rfl (q.1 h), ?_⟩
          erw[m.f.injective.mem_set_image]
          intro e; obtain ⟨y, j, k⟩ := (mem_bodies _).mp e
          exact disjoint_left.mp (i _ j) h k) g
        (f.mono (subset_inter Subset.rfl fun _ k => ⟨c k, disjoint_left.mp P k⟩))
      · simp only [bodies_cons, bodies_nil, union_empty, r] at Q
        refine ⟨_, b.trans (h.mono sdiff_subset),
            .cons (fun x i => Q (mem_image_of_mem _ (mem_image_of_mem _ i))) (?_)⟩
        exact forall₂_imp_of_mem w fun s d j _ a x v => by
          rw [PositiveDiffeomorph.trans_apply, h.within.apply (fun i => i.2
            (z.symm ▸ (mem_image_of_mem _ ((mem_bodies _).mpr ⟨s, j, v⟩))))]
          exact a v

lemma disjoint_image_of_injOn {α β} {s t r : Set α} {f : α→β} (y : Disjoint s t) (h : InjOn f r)
    (i : s ⊆ r) (j : t ⊆ r) : Disjoint (f '' s) (f '' t) := by
  apply disjoint_left.mpr; rintro _ ⟨x, k, rfl⟩ ⟨z, w, p⟩
  exact disjoint_left.mp y k (h (j w) (i k) p ▸ w)

lemma exists_ball_with_separated_slots {f : AmbientBall S} {L : FramedLink} (F : BallFilling f L)
    (q r : Normal)
    (k : List (Set AmbientSpace))
    (t : ∀ D ∈ k, IsOpen D ∧ D ⊆ disk 4 ∧ Disjoint D (modelWalls q r) ∧ D.Nonempty)
    (a : k.Pairwise Disjoint) (e : F.slots.length = k.length) :
    ∃ b : AmbientBall S, b.body ⊆ f.inside ∧ Disjoint (wall b q∪wall b r) F.sheet.support ∧
      List.Forall₂ (fun s D => s.port.body ⊆ b.chart '' D) F.slots k := by
  obtain ⟨U, z⟩ := exists_chart_subset (isOpen_freeRegion F) (freeRegion_nonempty F)
  let b := U.ball 0
  let W := b.chart '' modelWalls q r
  have g : b.body ⊆ freeRegion F := (body_subset_region U 0).trans z
  have fit : b.body ⊆ f.inside := g.trans (sdiff_subset.trans sdiff_subset)
  have p : W ⊆ freeRegion F := (image_mono inter_subset_left).trans g

  let C := fun D => (b.chart '' D)
  have h (D) (i : D ∈ k) :=
    (t D i).2.1.trans (Metric.ball_subset_closedBall.trans b.disk_subset_source)
  have A : (k.map C).Pairwise Disjoint :=
    List.pairwise_map.mpr (a.imp_of_mem (fun i j y => disjoint_image_of_injOn y b.chart.injOn_source (h _ i) (h _ j)))

  obtain ⟨m, v, B⟩ := exists_move_ordered_slots F.slots (k.map C)
    (f.inside_open.sdiff (isClosed_image_modelWalls b q r))
    (isPreconnected_diff_walls b q r f.inside_open (by obtain ⟨U, r⟩ := exists_chart_interior f; rw[←r]; exact U.isConnected_region.2)
      fit)
    F.apart (fun x i => ⟨F.bodies i, fun w => (p w).1.2 i⟩) (by
      intro D i; obtain ⟨U, y, rfl⟩ := List.mem_map.mp i; obtain ⟨t, n, j, f⟩ := t U y
      exact ⟨b.chart.isOpen_image t (h _ y),
          fun x i => ⟨fit (image_mono (n.trans Metric.ball_subset_closedBall) i),
        disjoint_left.mp (disjoint_image_of_injOn j b.chart.injOn_source (h _ y) (inter_subset_left.trans b.disk_subset_source)) i⟩, f.image _⟩)
    A (by simp [e])
  refine ⟨pushPort m.symm b, by rw[pushPort_body]; exact image_subset_iff.mpr fun _ i => v.symm.within.mapsTo sdiff_subset (fit i), ?_, ?_⟩
  · rw [←image_modelWalls]
    apply disjoint_left.mpr; rintro _ ⟨x, i, rfl⟩
    change m.symm.f (b.chart x) ∉ _
    have y : b.chart x ∈ W := mem_image_of_mem _ i
    rw [v.within.symm.apply (fun a => a.2 y)]
    exact (p y).2
  apply (List.forall₂_map_right_iff.mp B).imp
  rintro s D h x j
  obtain ⟨y, i, w⟩ := h j
  exact ⟨y, i, (congrArg m.f.symm w).trans (m.f.symm_apply_apply _)⟩

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

structure SeparatesPair {f : AmbientBall S} {L : FramedLink} (F : BallFilling f L)
    (s t : SeparatingCut.Slot S) (b : AmbientBall S) (q : Normal) :
    Prop where
  slots_eq : F.slots=[s, t]
  first_negative : s.port.body ⊆ negativeHalf b q
  second_positive : t.port.body ⊆ negativeHalf b (-q)
  wall_disjoint : Disjoint (wall b q) F.sheet.support

abbrev SeparatedPair {f : AmbientBall S} {L : FramedLink} (F : BallFilling f L)
    (s t : SeparatingCut.Slot S) (q : Normal) :=
  SeparatesPair F s t f q

variable {f b c : AmbientBall S} {L A : FramedLink} {F : BallFilling f L}
    {s t : SeparatingCut.Slot S} {q : Normal} (p : SeparatesPair F s t b q)

include p
lemma SeparatesPair.normal_ne_zero : q ≠ 0 := fun v => lt_irrefl (0 : ℝ) (by
  have j : height b q _ < 0 := (p.first_negative s.port.center_body).2
  rwa [v, height, Function.comp_apply, zero_apply] at j)

lemma SeparatesPair.bodies_subset_slit : bodies [s, t] ⊆ b.inside\wall b q :=
  (bodies_cons ..).symm ▸ union_subset (p.first_negative.trans negativeHalf_subset_slit)
    (show bodies [t] ⊆ _ from by rw [bodies_cons, bodies_nil, union_empty]; exact p.second_positive.trans positiveHalf_subset_slit)

lemma SeparatesPair.restrict (d : c.body ⊆ b.body)
    (v : SubballCut F [s, t] [] c A) (i : Aligned q c b) : SeparatesPair F s t c q := by
  have k := v.inside_subset; rw [bodies_cons, bodies_cons, bodies_nil, union_empty, union_subset_iff] at k
  exact ⟨p.slots_eq, i.subset_negativeHalf k.1 p.first_negative,
      i.neg.subset_negativeHalf k.2 p.second_positive, p.wall_disjoint.mono_left (i.wall_subset d)⟩

omit p

lemma halfDisk_nonempty (q : Normal) (h : q ≠ 0) : (halfDisk q).Nonempty := by
  obtain ⟨x, l⟩ := DFunLike.ne_iff.mp h
  have d : ∃ y, q y < 0 := by
    change q x ≠ 0 at l
    rcases l.lt_or_gt with h | h
    · exact ⟨_, h⟩
    exact ⟨-x, by simp [h]⟩
  obtain ⟨y, h⟩ := d
  have w:Continuous (fun t:ℝ=>t•y) := by fun_prop
  obtain ⟨r, d, k⟩ :=
    (Eventually.and (show ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y from self_mem_nhdsWithin)
        ((w.continuousAt.eventually
    (Metric.isOpen_ball.mem_nhds (show (0:ℝ)•y∈ disk 4 by simp[disk]))).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0)))).exists
  exact ⟨_, k, show q (r•y) < 0 from by rw [map_smul];exact mul_neg_of_pos_of_neg d h⟩

lemma of_intersecting_halfDisks {Z : Normal→Prop} (same : ∀ (q t : Normal),
      (halfDisk q∩ halfDisk t).Nonempty → Z q → Z t)
    (q r : Normal) (k : q ≠ 0) (i : r ≠ 0) (z : Z q) : Z r := by
  let U := ({0} : Set Normal)ᶜ
  have loc (q : Normal) (h : q ≠ 0) : ∀ᶠ t in 𝓝 q, t ∈ U ∧ (Z t ↔ Z q) := by
    obtain ⟨x, u, d⟩ := halfDisk_nonempty q h
    have p:Continuous (fun t:Normal=> t x) := by fun_prop

    filter_upwards [p.continuousAt.eventually (isOpen_Iio.mem_nhds d),
        isClosed_singleton.isOpen_compl.mem_nhds (show q ∈ U from h)] with t n e
    exact ⟨e, same t q ⟨x, ⟨u, n⟩, u, d⟩, same q t ⟨x, ⟨u, d⟩, u, n⟩⟩
  have p : IsPreconnected U := by
    apply (isConnected_compl_singleton_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank ?_) 0).2
    erw [←LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap.symm.symm :
      (AmbientSpace →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Normal)]
    simp [AmbientSpace, Euclidean]
  have a:IsOpen {q| q∈U ∧ Z q} := isOpen_iff_mem_nhds.mpr fun q i=>
    (loc q i.1).mono fun _ y => ⟨y.1, y.2.mpr i.2⟩
  have b:IsOpen {q| q∈U ∧ ¬ Z q} := isOpen_iff_mem_nhds.mpr fun q i=>
    (loc q i.1).mono fun _ y => ⟨y.1, mt y.2.mp i.2⟩
  by_contra h
  obtain ⟨x, u, z, t⟩ :=
    p _ _ a b (fun _ i => or_iff_not_imp_left.mpr fun y => ⟨i, fun z => y ⟨i, z⟩⟩)
    ⟨q, k, k, z⟩ ⟨r, i, i, h⟩
  exact t.2 z.2

lemma exists_common_separation (e : F.slots=[s, t]) (q r : Normal)
    (d : (halfDisk q∩halfDisk r).Nonempty) :

    ∃ (b : AmbientBall S), ∃ A, SubballCut F [s, t] [] b A ∧ SeparatesPair F s t b q ∧ SeparatesPair F s t b r := by
  let U := halfDisk q∩halfDisk r
  let V := halfDisk (-q)∩halfDisk (-r)
  have w (q:Normal) (x):x∈halfDisk (-q) ↔ x∈disk 4 ∧ 0<q x:= by simp [halfDisk]
  obtain ⟨x, y, g⟩ := d
  obtain ⟨b, v, i, k⟩ := exists_ball_with_separated_slots F q r [U, V]
    (by intro D i; rcases List.mem_pair.mp i with rfl | rfl
        · refine ⟨isOpen_halfDisk.inter isOpen_halfDisk, fun _ h => h.1.1,
            disjoint_left.mpr fun _ a p => p.2.elim a.1.2.ne a.2.2.ne, x, y, g⟩
        refine ⟨isOpen_halfDisk.inter isOpen_halfDisk, fun _ h => h.1.1,
            disjoint_left.mpr fun _ h p =>
          p.2.elim (w q _ |>.mp h.1).2.ne' (w r _ |>.mp h.2).2.ne', -x, ?_⟩
        have a:q x<0:=y.2; have n:r x<0:=g.2; have j:-x∈disk 4:=by simpa [disk] using y.1
        exact ⟨(w _ _).mpr ⟨j,by simpa⟩,(w _ _).mpr ⟨j,by simpa⟩⟩)
    (by simpa using show Disjoint U V from disjoint_left.mpr fun _ i j => i.1.2.not_gt ((w q _).mp j.1).2)
    (e ▸ rfl)
  rw [e, List.forall₂_cons, List.forall₂_cons] at k

  have p : SeparatesPair F s t b q :=
    ⟨e, k.1.trans (negativeHalf_eq_image ▸ image_mono inter_subset_left),
    k.2.1.trans (negativeHalf_eq_image ▸ image_mono inter_subset_left), i.mono_left subset_union_left⟩
  have p' : SeparatesPair F s t b r :=
    ⟨e, k.1.trans (negativeHalf_eq_image ▸ image_mono inter_subset_right),
    k.2.1.trans (negativeHalf_eq_image ▸ image_mono inter_subset_right), i.mono_left subset_union_right⟩
  obtain ⟨a, k, d, -, g, o, y⟩ :=
    exists_cut_aligned_both q r (b.inside_sub.trans v) (show F.slots=[s, t]++[] from e)
    (by simp) i (bodies_closed _) (p.bodies_subset_slit.trans sdiff_subset) Subset.rfl
  exact ⟨_, _, g, p.restrict (d.trans b.inside_sub) g o, p'.restrict (d.trans b.inside_sub) g y⟩

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

open EuclideanSpace

namespace Quadrants

private def center (i : Fin 4) : AmbientSpace := single i (-1/4)

def ballAt (i : Fin 4) := Metric.ball (center i) (1/5)

def coordNormal (i : Fin 4) : Normal := proj i

lemma coordNormal_ne_zero (i : Fin 4) : coordNormal i ≠ 0 := fun e => by
  have := DFunLike.congr_fun e (center i)
  change (center i) i = 0 at this
  norm_num [center, PiLp.single_apply] at this

lemma closedBall_subset_halfDisk (i : Fin 4) :
    Metric.closedBall (center i) (1/5) ⊆ halfDisk (coordNormal i) := by
  intro x k
  have h := Metric.mem_closedBall.mp k
  have d:dist (x i) (-1/4) ≤ 1/5 := by simpa [center,PiLp.single_apply] using (PiLp.dist_apply_le x (center i) i).trans h
  have v : dist x (center i)+dist (center i) 0 < 1 := by
    rw [dist_zero_right, center, PiLp.norm_single, Real.norm_eq_abs]; norm_num[center] at h ⊢; linarith
  refine ⟨Metric.mem_ball.mpr ((dist_triangle ..).trans_lt v), ?_⟩
  rw [Real.dist_eq, abs_le] at d
  change x i < 0; linarith

def overlap := ballAt 0∩ballAt 1

def negPos := ballAt 0∩halfDisk (-coordNormal 1)

def posNeg := ballAt 1∩halfDisk (-coordNormal 0)

private lemma regions_nonempty : overlap.Nonempty ∧ negPos.Nonempty ∧ posNeg.Nonempty := by
  let p (a b : ℝ) : AmbientSpace := single 0 a + single 1 b

  have v (x : AmbientSpace) (i : Fin 4) (n:∑ j, ((x j)- center i j)^2 < (1/5 : ℝ)^2) :
      x ∈ ballAt i := by
    rw[ballAt, Metric.mem_ball, EuclideanSpace.dist_eq]; simp_rw [Real.dist_eq, sq_abs]; exact Real.sqrt_lt' (by norm_num) |>.mpr n
  have h : p (-1/4) (1/10) ∈ ballAt 0 :=
    v _ _
      (by norm_num [p, center, Fin.sum_univ_succ, PiLp.single_apply, show (2 : Fin 4) ≠ 1 from by decide, show Fin.succ (2 : Fin 3) ≠ 1 from by decide])
  have g : p (1/10) (-1/4) ∈ ballAt 1 :=
    v _ _
      (by norm_num [p, center, Fin.sum_univ_succ, PiLp.single_apply, show (2 : Fin 4) ≠ 1 from by decide, show Fin.succ (2 : Fin 3) ≠ 1 from by decide])
  exact ⟨⟨p (-1/8) (-1/8), And.intro
        (v _ _
          (by norm_num [p, center, Fin.sum_univ_succ, PiLp.single_apply, show (2 : Fin 4) ≠ 1 from by decide, show Fin.succ (2 : Fin 3) ≠ 1 from by decide]))
    (v _ _ (by norm_num [p,center,Fin.sum_univ_succ,PiLp.single_apply,show (2:Fin 4)≠1 from by decide,show Fin.succ (2:Fin 3) ≠ 1 from by decide]))⟩,
    ⟨_, h, (closedBall_subset_halfDisk _ (Metric.ball_subset_closedBall h)).1, by
      change -(p _ _ 1) < 0; norm_num [p, PiLp.single_apply]⟩,
    ⟨_, g, (closedBall_subset_halfDisk _ (Metric.ball_subset_closedBall g)).1, by
      change -(p _ _ 0) < 0; norm_num [p, PiLp.single_apply]⟩⟩

private def translation (i : Fin 4) :
    Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace AmbientSpace AmbientSpace :=
  Diffeomorph.toPartialDiffeomorph
    ⟨⟨fun x => x+center i, fun x => x-center i, fun _x => add_sub_cancel_right ..,
          fun _x => sub_add_cancel ..⟩,
      (contDiff_id.add contDiff_const).contMDiff, (contDiff_id.sub contDiff_const).contMDiff⟩

lemma exists_aligned_ball (b : AmbientBall S) (i j : Fin 4) (d : i ≠ j) :
    ∃ a : AmbientBall S, b.chart '' ballAt i ⊆ a.inside ∧ a.body ⊆ negativeHalf b (coordNormal i) ∧
      Aligned (coordNormal j) a b := by
  let r : ℝ := 1/5
  let t := Real.log r
  have n : Real.exp t = r := Real.exp_log (by norm_num[r])
  have p:ℬ.PreservesOrientation ℬ (translation i) := by
    apply ℬ.chart_preservesOrientation; intro x _
    change 0 < ((translation i).tangent x).det
    rw [tangent, mfderiv_eq_fderiv]
    erw [((hasFDerivAt_id (𝕜 := ℝ) x).add_const (center i)).fderiv]
    change 0 < (LinearMap.id (R := ℝ) (M := AmbientSpace)).det;simp
  let L := (roundPort t).place (translation i) p (fun _ _ => trivial)
  have h : L.body ⊆ halfDisk (coordNormal i) := by
    unfold L; erw [EmbeddedBall.place_body, body_roundPort, n]
    rintro _ ⟨x, v, rfl⟩
    exact closedBall_subset_halfDisk i (Metric.mem_closedBall.mpr (show dist (x+center i)
          (center i) ≤ r by
      simpa [dist_eq_norm] using v))
  let g :=
    L.place b.chart b.preserves_orientation (h.trans (inter_subset_left.trans
          (Metric.ball_subset_closedBall.trans b.disk_subset_source)))
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [EmbeddedBall.place_inside]; apply image_mono
    unfold L; erw [EmbeddedBall.place_inside, inside_roundPort, n]
    intro x v; exact ⟨x-center i, by simpa [ballAt, dist_eq_norm, r] using v, sub_add_cancel ..⟩
  · rw [EmbeddedBall.place_body, negativeHalf_eq_image]; exact image_mono h

  apply Aligned.of_chart
  intro x k
  have t :=
    b.disk_subset_source (Metric.ball_subset_closedBall ((h (mem_image_of_mem L.chart k)).1))
  change (coordNormal j x < 0 ↔ coordNormal j (b.chart.symm (b.chart _)) < 0) ∧
    ((_ : Normal) x < 0 ↔ (-coordNormal j) (b.chart.symm (b.chart _)) < 0)
  erw [b.chart.symm_apply_apply t]
  change (x j < 0 ↔ ((Real.exp _ • x) j + center i j) < 0) ∧
    (-x j < 0 ↔ -((Real.exp _ • x) j + center i j) < 0)
  simp [center, d.symm, Real.exp_pos,
    show ∀ t, Real.exp t * x j < 0 ↔ x j < 0 from fun _ => smul_neg_iff_of_pos_left (Real.exp_pos _) ]

variable {f : AmbientBall S} {L : FramedLink} {F : BallFilling f L} {s t u : SeparatingCut.Slot S}

lemma exists_three_slot_placement (e : F.slots=[s, t, u]) :
    ∃ b : AmbientBall S, b.body ⊆ f.inside ∧ Disjoint (wall b (coordNormal 0)∪wall b
        (coordNormal 1)) F.sheet.support ∧
      s.port.body ⊆ b.chart '' overlap ∧ t.port.body ⊆ b.chart '' negPos ∧ u.port.body ⊆
        b.chart '' posNeg := by
  let p := coordNormal 0
  let q := coordNormal 1
  have v i : ballAt i ⊆ halfDisk (coordNormal i) :=
    Metric.ball_subset_closedBall.trans (closedBall_subset_halfDisk i)
  have n (q : Normal) (x) : x ∈ halfDisk (-q)→0 < q x := fun h => neg_lt_zero.mp h.2

  have ab : Disjoint overlap negPos := disjoint_left.mpr fun _ i j => (v _ i.2).2.not_gt (n q _ j.2)
  have ah : Disjoint overlap posNeg := disjoint_left.mpr fun _ i j => (v _ i.1).2.not_gt (n p _ j.2)
  have bh : Disjoint negPos posNeg := disjoint_left.mpr fun _ i j => (v _ i.1).2.not_gt (n p _ j.2)
  obtain ⟨b, d, y, w⟩ := exists_ball_with_separated_slots F p q [overlap, negPos, posNeg] (by
    intro D h
    simp at h
    rcases h with rfl | rfl | rfl
    · exact ⟨Metric.isOpen_ball.inter Metric.isOpen_ball, fun _ i => (v _ i.1).1, disjoint_left.mpr
        fun _ i j => j.2.elim (v _ i.1).2.ne (v _ i.2).2.ne, regions_nonempty.1⟩
    · exact ⟨Metric.isOpen_ball.inter isOpen_halfDisk, inter_subset_right.trans inter_subset_left,
          disjoint_left.mpr
        fun _ i j => j.2.elim (v _ i.1).2.ne (n q _ i.2).ne', regions_nonempty.2.1⟩
    exact ⟨Metric.isOpen_ball.inter isOpen_halfDisk, inter_subset_right.trans inter_subset_left,
        disjoint_left.mpr
        (fun _ i j => j.2.elim (n p _ i.2).ne' (v _ i.1).2.ne), regions_nonempty.2.2⟩)
    (by simp [ab, ah, bh]) (e ▸ rfl)
  rw[e, List.forall₂_cons, List.forall₂_cons, List.forall₂_cons] at w
  exact ⟨b, d, y, w.1, w.2.1, w.2.2.1⟩

end Quadrants

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

open Quadrants

structure QuadrantCut {b : AmbientBall S} {B : FramedLink} {s t u : SeparatingCut.Slot S}
    {F : BallFilling b B} {a : AmbientBall S} {A : FramedLink}
    (v : SubballCut F [s, t] [u] a A) (i j : Fin 4) : Prop where
  aligned : Aligned (coordNormal j) a b
  subball_negative : a.body ⊆ negativeHalf b (coordNormal i)
  third_positive : u.port.body ⊆ negativeHalf b (-coordNormal i)
  first_negative : s.port.body ⊆ negativeHalf b (coordNormal j)
  second_positive : t.port.body ⊆ negativeHalf b (-coordNormal j)
  outerWall_disjoint : Disjoint (wall b (coordNormal i)) F.sheet.support
  innerWall_disjoint : Disjoint (wall b (coordNormal j)) F.sheet.support

variable {s t u : SeparatingCut.Slot S} {f a b : AmbientBall S} {L A : FramedLink}
  {F G : BallFilling f L} {i j : Fin 4}

lemma QuadrantCut.separated_inner {v : SubballCut F [s, t] [u] a A} (h : QuadrantCut v i j) :
    SeparatedPair v.inner s t (coordNormal j) := by
  have l := v.inside_subset; rw [bodies_cons, bodies_cons, bodies_nil, union_empty, union_subset_iff] at l
  exact ⟨rfl, h.aligned.subset_negativeHalf l.1 h.first_negative,
      h.aligned.neg.subset_negativeHalf l.2 h.second_positive,
    h.innerWall_disjoint.mono_left (h.aligned.wall_subset (v.ball_subset.trans f.inside_sub))⟩

lemma wall_disjoint_collapse {r l : List (SeparatingCut.Slot S)} (v : SubballCut F r l a A)
    (q : Normal)
    (e : a.body ⊆ negativeHalf b q) (p : Disjoint (wall b q) F.sheet.support)
    (j : Bidegree) (x : S.ballData.Label A j) :
    Disjoint (wall b q) (v.collapse j x).sheet.support := by
  apply disjoint_left.mpr
  intro z k i
  have g : z ∉ a.inside := fun h => (negativeHalf_subset_slit (e (a.inside_sub h))).2 k
  have := (v.frame_collapse_outside j x g).self_of_nhds
  exact (v.collapse j x).sheet.frame_ne.mpr i
    (this.trans (not_not.mp (mt (F.sheet.frame_ne.mp) (disjoint_left.mp p k))))

lemma QuadrantCut.separated_collapse {v : SubballCut F [s, t] [u] a A} (h : QuadrantCut v i j)
    (k : Bidegree) (x : S.ballData.Label A k) :
    SeparatedPair (v.collapse k x) (Slot.mk a _ k x) u (coordNormal i) :=
  ⟨rfl, h.subball_negative, h.third_positive, wall_disjoint_collapse v _ h.subball_negative
      h.outerWall_disjoint ..⟩

private lemma exists_aligned_cut (e : F.slots=[s, t, u])
    (p : b.body ⊆ f.inside) (d : i ≠ j)
    (k : Disjoint (wall b (coordNormal j)) F.sheet.support)
    (m : bodies [s, t] ⊆ b.chart '' ballAt i) (n : u.port.body ⊆ negativeHalf b (-coordNormal i)) :
    ∃ a A, SubballCut F [s, t] [u] a A ∧ Aligned (coordNormal j) a b ∧ a.body ⊆
      negativeHalf b (coordNormal i) := by
  obtain ⟨a, v, z, r⟩ := exists_aligned_ball b i j d
  have y := ((z.trans inter_subset_left).trans b.inside_sub)

  obtain ⟨c, A, t, -, w, o, -⟩ :=
    exists_cut_aligned_both (coordNormal j) (coordNormal j) (a.inside_sub.trans (y.trans p))
    (show F.slots=[s, t]++[u] from e)
    (by rw[bodies_cons,bodies_nil,union_empty]
        exact disjoint_left.mpr fun _ h q => (z (a.inside_sub h)).2.not_gt
          (mem_negativeHalf_neg.mp (n q)).2)
    (union_self .. ▸ k.mono_left (r.wall_subset y)) (bodies_closed _) (m.trans v) Subset.rfl
  exact ⟨_, _, w, o.trans (t.trans a.inside_sub) r, t.trans (a.inside_sub.trans z)⟩

private lemma quadrantCut_restrict
    (_u₀ : b.body ⊆ f.inside)
    (d : Disjoint (wall b (coordNormal i)) F.sheet.support)
    (h : Disjoint (wall b (coordNormal j)) F.sheet.support)
    (l : s.port.body ⊆ negativeHalf b (coordNormal j)) (q : t.port.body ⊆
        negativeHalf b (-coordNormal j))
    (n : u.port.body ⊆ negativeHalf b (-coordNormal i))
    (w : SubballCut F [s, t] [u] a A) (y : Aligned (coordNormal j) a b)
    (r : a.body ⊆ negativeHalf b (coordNormal i))
    {c : AmbientBall S} {C : FramedLink}
    (g : a.body ⊆ c.inside)
    (v : SubballCut F [s, t, u] [] c C)
    (sc : c.body ⊆ b.inside)
    (p : Aligned (coordNormal i) c b) (p' : Aligned (coordNormal j) c b) :
    QuadrantCut (restrictCut (k := [u]) (r := [s, t]) g v w) i j := by

  have k := v.inside_subset
  simp only [bodies_cons, bodies_nil, union_empty, union_subset_iff] at k
  exact ⟨y.nested p' (g.trans c.inside_sub), p.subset_negativeHalf g r,
      p.neg.subset_negativeHalf k.2.2 n,
    p'.subset_negativeHalf k.1 l, p'.neg.subset_negativeHalf k.2.1 q,
    d.mono_left (p.wall_subset (sc.trans b.inside_sub)), h.mono_left (p'.wall_subset (sc.trans b.inside_sub))⟩

lemma exists_quadrant_cuts
    (e : F.slots=[s, t, u]) (e' : G.slots=[s, u, t])
    (z : G.sheet = F.sheet) :
    ∃ c C, ∃ v : SubballCut F [s, t, u] [] c C, ∃ v' : SubballCut G [s, u, t] [] c C,
      (∃ a A, ∃ w : SubballCut v.inner [s, t] [u] a A, QuadrantCut w 0 1) ∧
      (∃ b B, ∃ w : SubballCut v'.inner [s, u] [t] b B, QuadrantCut w 1 0) := by
  obtain ⟨b, p, d, m, n, h⟩ := exists_three_slot_placement e
  obtain ⟨d₁, d₂⟩ := disjoint_union_left.mp d
  have t' : t.port.body ⊆ negativeHalf b (-coordNormal 1) :=
    n.trans (negativeHalf_eq_image ▸ image_mono inter_subset_right)
  have u' : u.port.body ⊆ negativeHalf b (-coordNormal 0) :=
    h.trans (negativeHalf_eq_image ▸ image_mono inter_subset_right)
  have r i : ballAt i ⊆ halfDisk (coordNormal i) :=
    Metric.ball_subset_closedBall.trans (closedBall_subset_halfDisk i)
  obtain ⟨a, A, v, y, i⟩ := exists_aligned_cut (i := 0) e p (by decide) d₂ (by
    rw[bodies_cons, bodies_cons, bodies_nil, union_empty]
    exact union_subset (m.trans (image_mono inter_subset_left)) (n.trans (image_mono inter_subset_left))) u'

  obtain ⟨k, B, w, x, j⟩ := exists_aligned_cut (i := 1) (j := 0) e' p (by decide) (by rw[z]; exact d₁) (by
    rw[bodies_cons, bodies_cons, bodies_nil, union_empty]
    exact union_subset (m.trans (image_mono inter_subset_right)) (h.trans (image_mono inter_subset_left))) t'
  have l := w.inside_subset; simp only [bodies_cons, bodies_nil, union_empty] at l
  obtain ⟨c, C, g, h, r', u1, d⟩ := exists_cut_aligned_both _ _ (b.inside_sub.trans p)
    (show F.slots=[s, t, u]++[] from e) (by simp) d (a.body_closed.union k.body_closed)
    (union_subset (i.trans inter_subset_left) (j.trans inter_subset_left))
    (by simpa only [bodies_append,bodies_cons,bodies_nil,union_empty,union_assoc] using
      union_subset ((v.inside_subset.trans a.inside_sub).trans (subset_union_left (t := k.body)))
            ((subset_union_right.trans (l.trans k.inside_sub)).trans (subset_union_right (s := a.body))))
  have s : SubballCut G [s, u, t] [] c C := ⟨r'.ball_subset, e',
    by simp only [bodies_cons]; rw [union_left_comm u.port.body]; simpa only [bodies_cons] using r'.inside_subset,r'.outside_disjoint,by
      intro x i; change G.sheet.frame=ᶠ[_] _; rw [z]; exact r'.matches_link x i⟩
  exact ⟨_, _, r', s, ⟨_, _, _, quadrantCut_restrict p d₁ d₂
        (m.trans (negativeHalf_eq_image ▸ image_mono (inter_subset_right.trans (r _)))) t' u'
     v y i (subset_union_left.trans h) r' g u1 d⟩,_,_,_,quadrantCut_restrict p (by rw[z];exact d₂) (by rw[z];exact d₁)

     (m.trans (negativeHalf_eq_image ▸ image_mono (inter_subset_left.trans (r _)))) u' t'
     w x j (subset_union_right.trans h) s g d u1⟩

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

structure SeparatedPairLaws (P : TruncatedEvaluation S 1) (R : LinearEvaluation S) : Prop where
  eval_unary {f : _} {L : _} {F : BallFilling f L} :
    F.slots.length ≤ 1 → R.eval F = P.eval F
  eval_swap {f : _} {L : _} {F G : BallFilling f L} {q} {s t} :
    SeparatedPair F s t q → G.slots=[t, s] → F.sheet = G.sheet → R.eval F = koszulSign s.deg.1 t.deg.1 • R.eval G
  eval_reparam {f : _} {L : _} {F G : BallFilling f L} {q} {s t} :
    SeparatedPair F s t q → F.Reparametrization G → R.eval F = R.eval G
  eval_stationary_transport {f g : _} {L : _} {F : BallFilling f L} {G : BallFilling g L} {q} {s t} :
    SeparatedPair F s t q → (c : FillingTransport F G) → c.diskIsotopy = DiskIsotopy.refl → R.eval F = R.eval G

  eval_aligned_cut {f a : _} {L A : _} {F : BallFilling f L} {q} {s t} :
    SeparatedPair F s t q → (v : SubballCut F [s, t] [] a A) → Aligned q a f →
    R.eval F = P.cutMap v (R.eval v.inner)
  eval_separated_cut {f a : _} {L A : _} {F : BallFilling f L} {q} {r} {t} :
    r.length ≤ 1 → (v : SubballCut F r [t] a A) →
    a.body ⊆ negativeHalf f q → t.port.body ⊆ negativeHalf f (-q) → Disjoint (wall f q) F.sheet.support →
    R.eval F = R.cutMap v (P.eval v.inner)

  quadrant_swap {f a b : _} {L A B : _} {F G : BallFilling f L} {s t u} :
    F.sheet = G.sheet → (v : SubballCut F [s, t] [u] a A) → (w : SubballCut G [s, u] [t] b B) →
    QuadrantCut v 0 1 → QuadrantCut w 1 0 →
    evalCut R v = koszulSign t.deg.1 u.deg.1 • evalCut R w

variable {f b : AmbientBall S} {L A : FramedLink} {s t : SeparatingCut.Slot S} {F : BallFilling f L}

lemma separated_inner (v : SubballCut F [s, t] [] b A) {q} (p : SeparatesPair F s t b q) :
    SeparatedPair v.inner s t q :=
  ⟨rfl, p.first_negative, p.second_positive, p.wall_disjoint⟩

def pairCutEval (P : TruncatedEvaluation S 1) (R : LinearEvaluation S)
    (v : SubballCut F [s, t] [] b A) :=
  P.cutMap v (R.eval v.inner)

end

end OAI.Geometry.Skein.ArityExtension
