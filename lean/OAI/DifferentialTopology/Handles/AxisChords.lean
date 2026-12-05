module

public import OAI.DifferentialTopology.Handles.FingerPath

/-! Transport relations for chords joining the coordinate axes. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

variable {U V R B P L : Set X} {T : Set (timeParameter → X)} {d : FingerRequest U R B}
 {p q : ℝ → X} {y z g : fingerCoordinates → X}

omit [SmoothRetract X] [TopologicalSpace X] in
lemma restrictToInterval_cast {p : ℝ → X} {s : ℝ} (i : s ∈ Ioo (0 : ℝ) 1)
 (d : MapsTo (restrictToInterval p) interiorTimes U) : p s ∈ U :=
 d (x := ⟨s, i.1.le, i.2.le⟩) i

lemma EndpointChart.eventually_avoids_obstacles {A : Set X} {Z : Set fingerCoordinates} {e : ℝ}
    (a : EndpointChart U A g e Z) (n : IsClosed L)
    (i : ThickeningAt g p e) (u : g (e, 0) ∉ L) (e': e = 0 ∨ e = 1) :
    ∀ᶠt in 𝓝 e, MeetsOnlyAtEnds p ((V \ U)∪L) t:=by
 filter_upwards [i.agreesOnZero, a.eventually_outside_iff_endpoint, i.immersionAt.smoothAt.continuousAt.eventually
   (n.isOpen_compl.eventually_mem (show p e∈Lᶜ from i.apply_zero ▸ u))] with t j w l m
 rcases m with m|m
 · have : t = e := w.1 (show g (t, 0) ∉ U from j.symm ▸ m.2)
   exact this.symm ▸ e'
 · exact (l m).elim

lemma FingerPath.path_mapsTo_domain (k : FingerPath d p) (m : FingerDomain U V R B P T)
   (i : p 0 ∈ d.leftRegion) (j : p 1 ∈ d.rightRegion) : MapsTo p timeInterval V := by
 intro x t
 rcases eq_or_lt_of_le t.1 with e|e
 · subst x; exact (m.firstSubset (d.leftPatch.subset i)).1
 rcases eq_or_lt_of_le t.2 with e|w
 · subst x; exact (m.secondSubset (d.rightPatch.subset j)).1
 exact m.subset (restrictToInterval_cast ⟨e, w⟩ k.chord.interiorMapsTo)

omit [SmoothRetract X] [TopologicalSpace X] in lemma interior_avoids_obstacles {M : Set X} (i :∀ t ∈ timeInterval, MeetsOnlyAtEnds p M t) (y : timeParameter) (j : y ∈ interiorTimes) : p y.val ∉ M :=
 fun z => (i _ y.prop z).elim (show y.val ≠ 0 from (show 0<y.val from j.1).ne')
    (show y.val ≠ 1 from (show y.val<1 from j.2).ne)

/-- A smooth representative of the prescribed chord. -/
lemma FingerRequest.exists_embedded_path (m : FingerDomain U V R B P T)
   (l : EndpointChart U d.leftRegion y 0 fixedPanel) (r : EndpointChart U d.rightRegion z 1 movingPanel)
   (e : y (0, 0) ≠ z (1, 0))
   (c : IsClosed L) (f : CountablyParametrized 2 L)
   (i : y (0, 0) ∉ L) (j : z (1, 0) ∉ L) :
 ∃ p : ℝ → X, FingerPath d p ∧ ThickeningAt y p 0 ∧ ThickeningAt z p 1 ∧ EmbeddingOn p timeInterval ∧
    MapsTo p timeInterval Lᶜ := by
 obtain ⟨q, u, v, w⟩ := d.exists_path_with_endpoint_frames l r
 have g := arc_position u.continuousOn v.immersionAt w.immersionAt
   (by rwa[←v.apply_zero, ←w.apply_zero]) m.dimension (by decide)
   (m.dimensionBound.union f) (by decide)
   (l.eventually_avoids_obstacles c v i (.inl rfl)) (r.eventually_avoids_obstacles c w j (.inr rfl))

 have t := compactOpenNhds_open isCompact_Icc Subset.rfl m.openOuter
          (u.path_mapsTo_domain m (v.apply_zero ▸ l.center_mem) (w.apply_zero ▸ r.center_mem))
 have s : Tendsto restrictToInterval (compactOpenNhds timeInterval q) (compactOpenNhds univ (restrictToInterval q)) := compactOpenNhds_pull _
    (by exact continuous_subtype_val.continuousOn) (fun x _ => x.prop)
 obtain ⟨p, ⟨a, b, k, d'⟩, h, n⟩ := (g.and_eventually
    (t.and (s.eventually (FingerRequest.ForcesCommutation.eventually_forcesCommutation u.imposes u.chord m.openInner)))).exists
 have B := v.first b.symm
 have D := w.first k.symm
 have P : ExteriorChord U (restrictToInterval p) :=
   ⟨a.cont.domRestrict, show p 0 ∉ U by rw[b.self_of_nhds]; exact u.chord.startOutside,
     show p 1 ∉ U by rw[k.self_of_nhds]; exact u.chord.endOutside,
     fun {x} z => by_contra fun o => interior_avoids_obstacles d' x z (.inl ⟨h x.prop, o⟩)⟩
 refine ⟨p, ⟨a.cont, ⟨P, ⟨_, show p 0 ∈ d.leftRegion from B.apply_zero ▸ l.center_mem, d.leftPatch.productPatch⟩,
         ⟨_, show p 1 ∈ d.rightRegion from D.apply_zero ▸ r.center_mem, d.rightPatch.productPatch⟩⟩,
       n P⟩, B, D, a,?_⟩
 intro x w y
 rcases d' _ w (.inr y) with rfl|rfl
 · exact i (B.apply_zero.symm ▸ y)
 · exact j (D.apply_zero.symm ▸ y)

lemma FingerPath.panel_incidence_near_axis (m : FingerDomain U V R B P T)
 (k : FingerPath d p) (l :∀ t ∈ timeInterval, p t ∉ P)
 (e :∀ t ∈ timeInterval, ThickeningAt g p t)
 (i : EndpointChart U d.leftRegion g 0 fixedPanel) (j : EndpointChart U d.rightRegion g 1 movingPanel) :
   ∀x∈fingerAxisSegment,∀ᶠz in 𝓝 x,HasPanelIncidence U V R B P g z:=by
 rintro ⟨t, w⟩ ⟨u, r⟩
 obtain rfl : w = 0 := r
 change t ∈ timeInterval at u
 have h : ContinuousAt g (t, 0) := (e _ u).localDiffeoAt.smoothAt.continuousAt
 have a:∀ᶠp:fingerCoordinates in 𝓝 (t,0),(p∈fixedPanel→t=0) ∧ (p∈movingPanel→t=1):=by
    simp only[fixedPanel, movingPanel, mem_ofPred_eq]
    have k (w:ℝ): ∀ᶠp:fingerCoordinates in 𝓝 (t,0), p.1=w→t=w:=by
       by_cases i : t = w
       · exact .of_forall fun _ _ => i
       exact (continuous_fst.continuousAt.eventually (eventually_ne_nhds i)).mono
            fun _ m n => (m n).elim
    exact ((k 0).and (k 1)).mono fun _ m => ⟨fun j => m.1 j.1, fun j => m.2 j.1⟩
 rcases u.1.eq_or_lt with y|y

 · subst t
   filter_upwards [a, i.localModel, h.eventually (d.leftPatch.productPatch.isOpen.eventually_mem i.center_mem)]
     with _ b c z
   have t := d.leftPatch.subset z
   exact ⟨m.firstSubset t, c.trans (by simp[show _ from mt b.2 zero_ne_one]),
      fun _ => t, fun w => (zero_ne_one (b.2 w)).elim⟩
 rcases u.2.eq_or_lt with z|z
 · subst t
   filter_upwards [a, j.localModel, h.eventually (d.rightPatch.productPatch.isOpen.eventually_mem j.center_mem)]
     with _ b c z
   have t := d.rightPatch.subset z
   exact ⟨m.secondSubset t, c.trans (by simp[show _ from mt b.1 one_ne_zero]),
     fun w => (one_ne_zero (b.1 w)).elim, fun _ => t⟩
 have x : g (t, 0) ∈ U\P := (e _ u).apply_zero.symm ▸ ⟨restrictToInterval_cast ⟨y, z⟩ k.chord.interiorMapsTo, l _ u⟩
 filter_upwards [a, h.eventually ((m.openInner.sdiff m.closedObstacle).eventually_mem x)] with _ v t'
 have c := mt v.1 y.ne'
 have d := mt v.2 z.ne
 exact ⟨⟨m.subset t'.1, t'.2⟩, by simp[t'.1, c, d], fun w => (c w).elim, fun w => (d w).elim⟩

lemma FingerRequest.exists_disjoint_framed_arc (d : FingerRequest U R B)
 (m : FingerDomain U V R B P T)
 (c : IsClosed L) (l : CountablyParametrized 1 L) (s : (L\U).Finite) :
 ∃ g, FramedFingerArc U V R B P g ∧ d.ForcesCommutation (axisPath g) ∧ Disjoint (arcImage g) L := by
 classical
 have a := d.leftPatch.productPatch
 have b := d.rightPatch.productPatch
 obtain ⟨x, i, r⟩ := (a.infinite_diff d.leftPatch.nonempty).exists_notMem_finset s.toFinset
 obtain ⟨x', j, t⟩ := (b.infinite_diff d.rightPatch.nonempty).exists_notMem_finset (insert x s.toFinset)
 obtain ⟨y, n, rfl⟩ := a.exists_endpointChart i.1 i.2 fixedCoordinates_endpointCoordinates
 obtain ⟨z, o, rfl⟩ := b.exists_endpointChart j.1 j.2 displacedCoordinates_endpointCoordinates
 simp only[Finset.mem_insert, Set.Finite.mem_toFinset, not_or] at r t
 obtain ⟨p, w, v, k, h, q⟩ := d.exists_embedded_path m n o (Ne.symm t.1) (m.closedObstacle.union c)
      (m.thinObstacle.union (l.mono (by decide)))
      (fun e => e.elim (m.firstSubset (d.leftPatch.subset i.1)).2 (fun u => r ⟨u, i.2⟩))
      (fun e => e.elim (m.secondSubset (d.rightPatch.subset j.1)).2 (fun u => t.2 ⟨u, j.2⟩))
 have e : HasDimension X (1+finrank ℝ normalThreeSpace) := by simpa[normalThreeSpace, coordinatePlane] using m.dimension
 obtain ⟨N, d', g, h', f, u⟩ := h.exists_framed_arc e v k negateOperator_neg

 have E : axisPath g = restrictToInterval p := funext fun t => (h' _ t.prop).apply_zero
 refine ⟨g, ⟨thickeningAt_diffeoOn h' h.injOn,
     w.panel_incidence_near_axis m (fun x z r => q z (.inl r)) h' (n.of_eventuallyEq f) ((o.tilt_terminal_chart d').of_eventuallyEq u),
     by rw[E]; exact w.chord⟩,
     by rw [E]; exact w.imposes,?_⟩
 rw[arcImage_eq_range, E, Set.disjoint_left]
 exact fun _ ⟨t, e⟩ u => q t.prop (.inr (by
   exact show restrictToInterval p t∈L from e.symm ▸ u))

end DifferentialTopology.Handles

end

end

end OAI
