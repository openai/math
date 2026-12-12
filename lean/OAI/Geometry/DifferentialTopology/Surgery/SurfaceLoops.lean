import OAI.Geometry.DifferentialTopology.Surgery.NearbyLoops
import OAI.Geometry.DifferentialTopology.Surgery.SurfaceBoundary

/-!
Deformations of the punctured tori and the planar part control nearby loops. Framed circles give
local charts along the boundary.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X Z Y : Type}
 [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
 {f : X→Y}{K : Set X}

lemma continuousOn_image [T2Space Y] (k : IsCompact K)
    (c : ContinuousOn f K){h : Y→Z}(d : ContinuousOn (h∘f) K) :
 ContinuousOn h (f '' K) := by
 rw [continuousOn_iff_isClosed] at *
 intro t b
 obtain ⟨u, w, g⟩ := d t b
 rw [←continuousOn_iff_isClosed] at c
 refine ⟨_, ((k.inter_left w).image_of_continuousOn (c.mono inter_subset_right)).isClosed, ?_⟩
 rw[←g, preimage_comp, image_preimage_inter]
 simp [inter_assoc]

lemma inv_comp [Nonempty X][T2Space Y] (k : IsCompact K) (c : ContinuousOn f K)
   (i : InjOn f K) :
   ContinuousOn (invFunOn f K) (f '' K) ∧
   MapsTo (invFunOn f K) (f '' K) K ∧
   EqOn id (f ∘ invFunOn f K) (f '' K) :=
 ⟨continuousOn_image k c (continuousOn_id.congr (fun _ a => i.leftInvOn_invFunOn a)),
   by rintro _ ⟨x,a,rfl⟩;rwa [i.leftInvOn_invFunOn a],
   by rintro _ ⟨x,a,rfl⟩; rw[comp_apply,i.leftInvOn_invFunOn a];rfl⟩

variable [SmoothRetract Y] {V : Set Y} {s : X→Y}

lemma KillsNearbyLoops.by_end [Nonempty X]
    (k : IsCompact K)(o : IsOpen V)(i : InjOn f K)
    (q : DifferentialTopology.HomotopicOn f s K V) (w : KillsNearbyLoops V (s '' K)) :
    KillsNearbyLoops V (f '' K) := by
 have l := k.image_of_continuousOn q.cont
 obtain ⟨A, a, r, u⟩ := exists_compact_between l o (image_subset_iff.mpr q.maps)
 have ⟨g, m, e⟩ := inv_comp k q.cont i
 obtain ⟨p, d, j⟩ := HomotopicOn.extend a l continuousOn_id o (f := id) u
       (e.mono inter_subset_left) (q.precomp g m)
 obtain ⟨B, b, t, _, z⟩ := w
 refine ⟨_, (d.swap.cont.mono interior_subset).isOpen_inter_preimage isOpen_interior b,
    subset_inter r (fun x n => ?_), inter_subset_left.trans (interior_subset.trans u),
    fun H h y v r => h.homotopy_invariance (p := y) (f := id) d
       (v.mono (inter_subset_left.trans interior_subset)) r
       (z _ h (v.comp_right (d.swap.cont.mono (inter_subset_left.trans interior_subset))
                inter_subset_right) (congr_arg p r))⟩
 rw[mem_preimage, j n]; exact t (mem_image_of_mem _ (m n))

omit [SmoothRetract Y] in
lemma KillsNearbyLoops.mono {W K L : Set Y} (a : KillsNearbyLoops V L) (x : K ⊆ L) (v : V ⊆ W) :
    KillsNearbyLoops W K :=
 let ⟨P, p, h, r, m⟩ := a
 ⟨P, p, x.trans h, r.trans v, m.mono v Subset.rfl⟩

lemma killsNearbyLoops_singleton {y} (o : IsOpen V) (i : y ∈ V) : KillsNearbyLoops V {y} := by
 obtain ⟨W, w, m⟩ := killsLoops_near (o.mem_nhds i)
 exact ⟨_, isOpen_interior.inter o, singleton_subset_iff.mpr ⟨mem_interior_iff_mem_nhds.mpr w, i⟩,
   inter_subset_right,
   m.mono Subset.rfl (inter_subset_left.trans interior_subset)⟩

lemma NullhomotopicOn.killsNearbyLoops [Nonempty X]
    (j : DifferentialTopology.NullhomotopicOn V f K)(k : IsCompact K)(o : IsOpen V)(i : InjOn f K) :
    KillsNearbyLoops V (f '' K) := by
 obtain ⟨u, h, w⟩ := j
 exact KillsNearbyLoops.by_end k o i w ((killsNearbyLoops_singleton o h).mono
   (image_subset_iff.mpr fun _ _ => rfl) .rfl)

lemma BoundsIn.killsNearbyLoops {a : UnitCircle→Y} (d : BoundsIn V a) (o : IsOpen V)
    (i : Injective a) :
    KillsNearbyLoops V (range a) := by
 obtain ⟨g, c⟩ := d.exists_diskFilling
 have m : DifferentialTopology.NullhomotopicOn V a univ := c.boundary_eq ▸
    NullhomotopicOn.of_homotopic_const ((closedUnitDisk_homotopicOn.swap.compWith c.continuousOn c.mapsTo).precomp continuous_subtype_val.continuousOn
       (fun x _=>circle_mem_disk x)) (c.mapsTo (by simp))
 rw [←image_univ]
 exact NullhomotopicOn.killsNearbyLoops m isCompact_univ o i.injOn

lemma KillsNearbyLoops.by_return
    {r : Y→X}
    (o : IsOpen V)
    (m : MapsTo f K V)(c : ContinuousOn f K)
    (a : ∀y ∈ f '' K, f (r y) = y ∧ ∀ᶠz in 𝓝 y, ContinuousAt r z ∧ r z ∈ K)
    (q : ∀ {G : Type}[Group G] (H : (Time→Y)→G), PathCharacter V H → TrivialOnLoops
        (fun l => H (f∘l)) K) :
    KillsNearbyLoops V (f '' K) := by
 let A:=interior {y|ContinuousAt r y∧r y∈K}
 have d : ContinuousOn (f∘r) A := c.comp
     (fun _ i => (interior_subset i).1.continuousWithinAt)
     (fun _ i => (interior_subset i).2)
 let B:=interior {y|∀t∈timeInterval, SmoothAt interpolationMap ((t,y),f (r y)) ∧ interpolationMap ((t,y),f (r y))∈V}
 let U := A∩B∩V
 have w : DifferentialTopology.HomotopicOn id (f∘r) U V :=
   HomotopicOn.intro (interpolateMaps id (f∘r))
    (by intro p i
        have j : ContinuousAt (f∘r) p.2 := d.continuousAt (isOpen_interior.mem_nhds i.2.1.1)
        exact ((interior_subset i.2.1.2 _ i.1).1.cont.comp
          (f := fun p : ℝ×Y => (p, f (r p.2)))
          (continuousAt_id.prodMk (j.comp continuousAt_snd))).continuousWithinAt
       )
    (fun _ i => (interior_subset i.2.1.2 _ i.1).2)
    (fun _ _ => interpolate_zero ..) (fun _ _ => interpolate_one ..)

 refine ⟨U, (isOpen_interior.inter isOpen_interior).inter o, ?_, inter_subset_right, ?_⟩
 · intro y i
   have v : image _ _ ⊆ _ := image_subset_iff.mpr m
   obtain ⟨e, b⟩ := a y i
   have j : y ∈ A := mem_interior_iff_mem_nhds.mpr b
   refine ⟨⟨j, mem_interior_iff_mem_nhds.mpr
         ((OAI.Topology.Compactness.eventually_forall_of_prod_nhds isCompact_Icc) ?_)⟩, v i⟩
   intro t _
   have l : ContinuousAt (fun p : Y×ℝ => (p.swap, f (r p.1))) (y, t) :=
     continuousAt_snd.prodMk continuousAt_fst
     |>.prodMk ((d.continuousAt (isOpen_interior.mem_nhds j)).comp (g := f∘r) (f := Prod.fst) continuousAt_fst)
   refine l.eventually (p := fun b => SmoothAt interpolationMap b ∧ interpolationMap b ∈ V) ?_
   simp only [e, Prod.swap_prod_mk]
   exact (interpolate_smoothAt y t).eventually.and <| (interpolate_smoothAt y t).cont.eventually (o.eventually_mem
      (show interpolationMap ((t,y),y)∈V by change interpolate t y y∈V; simp[v i]))

 intro G _ H h p i e
 refine h.homotopy_invariance (f := id) (p := p) w i e (q _ h (p := r∘p) ?_ (congr_arg r e))
 exact i.comp_right (fun _ j => (interior_subset j.1.1).1.continuousWithinAt)
     (fun _ j => (interior_subset j.1.1).2)

variable (C : PuncturedDisk) {f : C.Surface→Y}

lemma PuncturedDisk.planarChart_killsNearbyLoops
    (c : ContinuousOn f C.surfaceRegion)(m : MapsTo f C.surfaceRegion V)(o : IsOpen V)(i :
        InjOn f C.surfaceRegion)
    (a : ∀p ∈ C.patches, ∀r, BoundsIn V (f∘C.axisLoop p r)) :
    KillsNearbyLoops V (f '' (C.planarChart '' C.planarRegion)) := by
 rw[←image_comp]
 let g := f ∘ C.planarChart
 have v : MapsTo C.planarChart C.planarRegion C.surfaceRegion := fun _ => C.maps_planarRegion
 have b : ContinuousOn g C.planarRegion := c.comp C.planarRegion_cont v
 have ⟨x, d, h⟩ :=
   inv_comp C.isCompact_planarRegion b (i.comp (C.regular_planarChart.inj.mono
         C.planarRegion_subset) v)
 obtain ⟨j, r, w⟩ :=
   tietze_euclideanRetract (C.isCompact_planarRegion.image_of_continuousOn b).isClosed x
 refine KillsNearbyLoops.by_return (r := C.retractPlane ∘ j) o (m.comp v) b ?_ ?_
 · intro y u
   have n:j y∈C.planarRegion:=by rw[w u];exact d u
   refine ⟨?_, ?_⟩
   · rw[comp_apply, comp_apply, C.retractPlane_planarRegion n, w u]; exact (h u).symm
   filter_upwards[r.continuousAt.eventually (C.finite_punctures.isClosed.isOpen_compl.eventually_mem
     (C.notMem_punctures_of_closedPlane n.2 : j y ∉ C.punctures))] with z k
   exact ⟨(C.retractPlane_cont.continuousAt (C.finite_punctures.isClosed.isOpen_compl.mem_nhds
           k)).comp
      r.continuousAt, C.retractPlane_in k⟩
 intro G _ H k
 apply C.cycle_trivialTransport (k.pullback c m)
 intro p z
 change Commute (H (circleLoop (f∘ C.axisLoop p .first))) _
 rw[(a p z .first).trivialTransport _ k]
 exact Commute.one_left _

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Deform the punctured torus onto its two coordinate circles and control nearby loops. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

/-- In coordinates measured in turns, push points to the edges of the square. -/
def expandRadially (t : ℝ) (z : RealPlane) : RealPlane := ((1-t)+t*(1/2/‖z‖)) • z

def squareDeformation(t : ℝ) (x : ℂ) : ℂ := retractSquare (expandRadially t (centerCoords x))

variable {x y : ℂ} {w : TwoTorus} {s : RealPlane} {t : ℝ}

lemma expandRadially_ne_zero(h : s ≠ 0) (j : t ∈ timeInterval) : expandRadially t s ≠ 0 := by
 rw[expandRadially, ne_eq, smul_eq_zero, not_or];refine ⟨?_, h⟩
 have := norm_pos_iff.mpr h
 rcases j.1.eq_or_lt with g|g
 · simp [←g]
 exact ne_of_gt <| add_pos_of_nonneg_of_pos (sub_nonneg.mpr j.2) (by positivity)

lemma norm_expandRadially_one (h : s ≠ 0) : ‖expandRadially 1 s‖ = 1/2 := by
 rw[expandRadially, sub_self, zero_add, one_mul, norm_smul, Real.norm_of_nonneg (by positivity),
   div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

lemma expandRadially_eq_self(h : ‖s‖ = 1/2) (t : ℝ) : expandRadially t s = s := by
  simp [expandRadially, h]

lemma squareDeformation_in (h : x ∈ puncturedSquare) (j : t ∈ timeInterval) :
    squareDeformation t x ∈ puncturedSquare :=
 retractSquare_in (expandRadially_ne_zero (mt centerCoords_zero.mp (ne_squareCenter h)) j)

lemma squareDeformation_eq_self (h : x ∈ puncturedSquare) (j : x ∉ openSquare) (t : ℝ) :
    squareDeformation t x = x := by

 unfold squareDeformation
 rw [←ofCenterCoords_in x, centerCoords_out, expandRadially_eq_self
     ((mem_square_iff.mp ((ofCenterCoords_in x).symm ▸ h.1)).antisymm
     (not_lt.mp (mt mem_openSquare_iff.mpr ((ofCenterCoords_in x).symm ▸ j)))), retractSquare_at ((ofCenterCoords_in x).symm ▸ h)]

lemma squareDeformation_end (h : x ∈ puncturedSquare) : squareDeformation 1 x ∉ openSquare := by
 have n := norm_expandRadially_one (mt centerCoords_zero.mp (ne_squareCenter h))
 rw [squareDeformation, retractSquare_at (retractSquare_rectBoundary (mem_square_iff.mpr n.le)
      (mt mem_openSquare_iff.mp (not_lt.mpr n.ge)))]
 exact mt mem_openSquare_iff.mp (not_lt.mpr n.ge)

lemma expandRadially_cont_in :
    ContinuousOn (fun p => expandRadially p.1 (centerCoords p.2))
      (timeInterval×ˢpuncturedSquare) := by
  intro p i
  have a : ‖centerCoords p.2‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (mt centerCoords_zero.mp (ne_squareCenter i.2))
  unfold expandRadially
  exact ((continuousAt_const.sub continuousAt_fst).add
      (continuousAt_fst.mul (continuousAt_const.div
         ((continuous_centerCoords.comp continuous_snd).norm.continuousAt) a))
         |>.smul ((continuous_centerCoords.comp continuous_snd).continuousAt)).continuousWithinAt

lemma squareDeformation_cont :
    ContinuousOn (uncurry squareDeformation) (timeInterval×ˢpuncturedSquare) := by
 have w := ContinuousOn.comp retractSquare_cont
    (s := timeInterval×ˢpuncturedSquare) (f := fun p : ℝ× ℂ => expandRadially p.1 (centerCoords p.2))
    expandRadially_cont_in
    (fun _ i => ⟨trivial, expandRadially_ne_zero (mt centerCoords_zero.mp (ne_squareCenter i.2)) i.1⟩)
 exact w

def torusDeformation(t : ℝ) (u : TwoTorus) : TwoTorus :=
  torusParam (squareDeformation t (invFunOn torusParam puncturedSquare u))

lemma torusDeformation_eq (h : x ∈ puncturedSquare) (t) :
    torusDeformation t (torusParam x) = torusParam (squareDeformation t x) := by
 unfold torusDeformation
 let y := invFunOn torusParam puncturedSquare (torusParam x)
 have e : torusParam y = torusParam x :=
   (show SurjOn torusParam puncturedSquare
       (torusParam '' puncturedSquare) from .rfl).rightInvOn_invFunOn
   (mem_image_of_mem _ h)
 have r : y ∈ puncturedSquare := invFunOn_mem ⟨x, h, rfl⟩
 change torusParam (squareDeformation t y) = _
 by_cases q : y = x
 · rw[q]
 rw [squareDeformation_eq_self h (fun j => q (square_eq r.1 j e)), squareDeformation_eq_self r
     (fun j => q (square_eq h.1 j e.symm).symm), e]

lemma torusDeformation_mapsTo :
  DifferentialTopology.HomotopicOn id (torusDeformation 1) PuncturedTorus PuncturedTorus ∧
    MapsTo (torusDeformation 1) PuncturedTorus axes := by
 have e : PuncturedTorus = torusParam '' puncturedSquare := puncturedTorus_square.symm
 rw[e]
 refine ⟨HomotopicOn.intro (uncurry torusDeformation) ?_ ?_ ?_ (fun _ _ => rfl), ?_⟩
 · let m := fun z : ℝ× ℂ => (z.1, torusParam z.2)
   have w :
       timeInterval×ˢ(torusParam '' puncturedSquare) = m '' (timeInterval×ˢpuncturedSquare) := by
    ext p; cases p
    constructor
    · rintro ⟨t, x, a, rfl⟩; exact ⟨(_, x), ⟨t, a⟩, rfl⟩
    rintro ⟨⟨t, x⟩, h, b⟩
    injection b with p q
    exact ⟨p ▸ h.1, _, h.2, q⟩
   rw[w]
   exact continuousOn_image (isCompact_Icc.prod (isCompact_square.diff centerPatch.openDisk_open)) (by unfold m;fun_prop)
     ((cont_torusParam.comp_continuousOn squareDeformation_cont).congr (fun _ h => torusDeformation_eq h.2 _))

 · rintro ⟨_, _⟩ ⟨t, x, h, rfl⟩
   rw [uncurry_apply_pair, torusDeformation_eq h]
   exact mem_image_of_mem _ (squareDeformation_in h t)
 · rintro _ ⟨_, h, rfl⟩
   dsimp only
   rw [uncurry_apply_pair, torusDeformation_eq h, squareDeformation, expandRadially]
   simp only [zero_mul, add_zero, sub_zero, one_smul, retractSquare_centerCoords h, id_eq]

 rintro _ ⟨x, h, rfl⟩
 rw[torusDeformation_eq h]
 by_contra a
 obtain ⟨z, _, w, r⟩ := exists_torus_rep (torusParam (squareDeformation 1 x))
 have y := r a
 rw [←square_eq (squareDeformation_in h one_mem_timeInterval).1 y w.symm] at y
 exact squareDeformation_end h y

variable {X : Type} [TopologicalSpace X][SmoothRetract X] {V : Set X}

lemma puncturedTorus_killsNearbyLoops {f : TwoTorus→X}
    (o : IsOpen V)(c : ContinuousOn f PuncturedTorus)(m : MapsTo f PuncturedTorus V)
    (i : InjOn f PuncturedTorus)
    (t : ∀r : TorusAxis, BoundsIn V (f∘r.loop)) : KillsNearbyLoops V (f '' PuncturedTorus) := by
  refine KillsNearbyLoops.by_end isCompact_puncturedTorus o i
    (torusDeformation_mapsTo.1.compWith c m)
     (KillsNearbyLoops.mono (L := f '' axes) ?_ (by rw[image_comp];exact image_mono (image_subset_iff.mpr torusDeformation_mapsTo.2))
        Subset.rfl)
  rw [show axes=range TorusAxis.first.loop ∪ range TorusAxis.second.loop by
        ext;rw[mem_axes, mem_union];constructor
        · rintro ⟨_|_,k⟩;exact .inl k;exact .inr k
        rintro (k|k); exact ⟨.first,k⟩;exact ⟨.second,k⟩, image_union]
  rw [←range_comp, ←range_comp]
  apply KillsNearbyLoops.union (isCompact_range (t _).continuous) (isCompact_range (t _).continuous)
  · have :
       range (f∘TorusAxis.first.loop) ∩ range (f∘TorusAxis.second.loop) ⊆ {f (1,1)}:=by
      rintro _ ⟨⟨x, rfl⟩, y, h⟩
      rw[comp_apply, (TorusAxis.meets_at_endpoint (by decide : TorusAxis.second ≠ TorusAxis.first)
        (i (axes_sub (arc_axes ..)) (axes_sub (arc_axes ..)) h)).2]
      rfl
    exact Set.Subsingleton.isPreconnected (fun _ u _ v => subsingleton_singleton (this u) (this v))
  all_goals exact (t _).killsNearbyLoops o (fun _ _ d => TorusAxis.loop_injective _
      (i (axes_sub (arc_axes ..)) (axes_sub (arc_axes ..)) d))

namespace PuncturedDisk
variable (C : PuncturedDisk) {f : C.Surface→X}

lemma killsNearbyLoops
    (c : ContinuousOn f C.surfaceRegion)(i : InjOn f C.surfaceRegion)
    (m : MapsTo f C.surfaceRegion V)(o : IsOpen V)
    (a : ∀p ∈ C.patches, ∀r, BoundsIn V (f∘C.axisLoop p r)) : KillsNearbyLoops V
      (f '' C.surfaceRegion) := by
 suffices ∀S : Set DiskPatch, S.Finite→ S ⊆ C.patches→
    KillsNearbyLoops V (f '' (C.planarChart '' C.planarRegion∪ ⋃p ∈ S, C.torusChart p '' PuncturedTorus)) from this _ C.finite Subset.rfl
 intro S g
 induction S, g using Set.Finite.induction_on with
 | empty=> simp; exact C.planarChart_killsNearbyLoops c m o i a
 | @insert p S e g y=>
    intro h
    obtain ⟨j, k⟩ := insert_subset_iff.mp h
    rw [biUnion_insert, union_comm (C.torusChart p '' _), ←union_assoc, image_union]
    let K := C.planarChart '' C.planarRegion∪ ⋃p ∈ S, C.torusChart p '' PuncturedTorus
    have v : K ⊆ C.surfaceRegion := union_subset_union Subset.rfl
      (biUnion_mono k (fun _ _ => Subset.rfl))
    let h : MapsTo (C.torusChart p) PuncturedTorus C.surfaceRegion := C.collar_mem j
    let w := (C.regular_torusChart j).cont.mono puncturedTorus_sub

    have z : IsCompact K :=
      (C.isCompact_planarRegion.image_of_continuousOn C.planarRegion_cont).union
      (g.isCompact_biUnion (fun q t => isCompact_puncturedTorus.image_of_continuousOn ((C.regular_torusChart (k t)).cont.mono puncturedTorus_sub)))
    apply KillsNearbyLoops.union (z.image_of_continuousOn (c.mono v))
        ((isCompact_puncturedTorus.image_of_continuousOn w).image_of_continuousOn (c.mono (image_subset_iff.mpr h)))
       _ (y k)
    · rw [←image_comp]
      exact puncturedTorus_killsNearbyLoops o (c.comp w h) (m.comp h)
        (i.comp ((C.regular_torusChart j).inj.mono puncturedTorus_sub) h) (a p j)
    rw [←i.image_inter v (image_subset_iff.mpr h)]
    apply IsPreconnected.image _ _ (c.mono (inter_subset_left.trans v))
    have r :
        K∩ C.torusChart p '' PuncturedTorus = C.torusChart p '' (torusPatch '' unitCircleSet) := by
      ext x;constructor
      · rintro ⟨l, t, b, rfl⟩
        rcases l with ⟨x,r,d⟩|s
        · obtain ⟨_, u, -, rfl⟩ := C.overlap_circle j r.2 b d
          exact ⟨_, mem_image_of_mem _ u, rfl⟩
        obtain ⟨q, t', n, m, z⟩ := mem_iUnion₂.mp s
        exact (e ((C.torusChart_eq (k t') j (puncturedTorus_sub m) (puncturedTorus_sub b) z).1 ▸
              t')).elim
      rintro ⟨_, ⟨x, u, rfl⟩, rfl⟩
      exact ⟨Or.inl ⟨_, C.patch_circle_mem j u, C.agrees_on_circle j u⟩, _,
          unitCircleSet_torusPatch u, rfl⟩

    rw [r]
    exact (unitCircleSet_pre.image torusPatch cont_torusPatch.continuousOn).image _ (w.mono <|
       image_subset_iff.mpr fun _ d => unitCircleSet_torusPatch d)

end PuncturedDisk

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

structure FramedLoop where
  chart : ChartMap
  regular : InjectiveRegularOn chart rootCircle
  untwisted : Untwisted chart

def AgreesNearCircle (p q : ChartMap) : Prop := p=ᶠ[𝓝ˢ rootCircle]q

variable {f g h : ChartMap}

@[refl] lemma AgreesNearCircle.rfl : AgreesNearCircle f f := EventuallyEq.rfl

@[symm] lemma AgreesNearCircle.sym (a : AgreesNearCircle f g) : AgreesNearCircle g f :=
  EventuallyEq.symm a

@[trans] lemma AgreesNearCircle.chain (a : AgreesNearCircle f g) (b : AgreesNearCircle g h) :
    AgreesNearCircle f h :=
  EventuallyEq.trans a b

lemma AgreesNearCircle.eventuallyEq_at (a : AgreesNearCircle f g) {x} (w : x ∈ rootCircle) :
    f =ᶠ[𝓝 x] g :=
 EventuallyEq.filter_mono a (nhds_le_nhdsSet w)

lemma AgreesNearCircle.eqOn (a : AgreesNearCircle f g) : EqOn f g rootCircle :=
 fun _ x => (a.eventuallyEq_at x).eq_of_nhds

lemma AgreesNearCircle.rootParam_eq (a:AgreesNearCircle f g):f∘rootParam=g∘rootParam:=funext fun x=>a.eqOn <| rootParam_rootCircle x

lemma AgreesNearCircle.image_eq (a : AgreesNearCircle f g) : f '' rootCircle = g '' rootCircle :=
  a.eqOn.image_eq

namespace FramedLoop
variable {g p : FramedLoop}

def circle(g : FramedLoop) : UnitCircle→ComplexPlanePair := g.chart ∘ rootParam

def image(g : FramedLoop) : Set ComplexPlanePair := g.chart '' rootCircle

lemma image_eq_range(g : FramedLoop) : image g = range g.circle := (range_comp ..).symm

lemma circle_mem(g : FramedLoop) (x) : g.circle x ∈ g.image :=
  mem_image_of_mem _ (rootParam_rootCircle x)

lemma isCompact_image(g : FramedLoop) : IsCompact g.image :=
  isCompact_rootCircle.image_of_continuousOn g.regular.cont

lemma injective_circle(g : FramedLoop) : Injective g.circle :=
  fun _ _ e => inj_rootParam (g.regular.inj
 (rootParam_rootCircle _) (rootParam_rootCircle _) e)

@[fun_prop] lemma cont(g : FramedLoop) : Continuous g.circle :=
  g.regular.cont.comp_continuous cont_rootParam rootParam_rootCircle

@[fun_prop] lemma smoothAt(g : FramedLoop) (x) : SmoothAt g.circle x :=
  (smoothAt_rootParam x).compWith
 (g.regular.regularAt _ (rootParam_rootCircle x)).smoothAt

lemma pre (g : FramedLoop) : IsPreconnected g.image :=
  g.image_eq_range.symm ▸ isPreconnected_range g.cont

end FramedLoop

variable {u v : FramedLoop}

lemma AgreesNearCircle.Z_eq (a : AgreesNearCircle u.chart v.chart) : u.image = v.image := a.image_eq

lemma AgreesNearCircle.circle_eq (a : AgreesNearCircle u.chart v.chart) : u.circle = v.circle :=
  a.rootParam_eq

lemma AgreesNearCircle.left_untwisted (a : AgreesNearCircle f u.chart) : Untwisted f :=
  u.untwisted.congr a.sym

def twistNormal (a : UnitCircle→UnitCircle) (z : ComplexPlanePair) : ComplexPlanePair :=
  (z.1, rotation (a (direction z.1)) z.2)

lemma regularAt_twistNormal {a : UnitCircle→UnitCircle} (h : ∀x, SmoothAt a x)
    {z : ComplexPlanePair} (m : z.1 ≠ 0) :
   RegularAt (twistNormal a) z := by
 let b(x) := (rotation (a x)).inverse
 have s (x) : SmoothAt b x :=
   ((h _).compWith (rotation_smoothAt _)).compWith (smoothAt_inv_invertible (invertible_rotation _))
 have t : (twistNormal a z).1 ≠ 0 := m
 refine SmoothLeftInverseAt.immersionAt (f := twistNormal a) (x := z)
   (g := fun y => (y.1, b (direction y.1) y.2))
     ⟨by unfold twistNormal;fun_prop (disch:=assumption),by fun_prop (disch:=assumption),
     Eventually.of_forall fun y=>Prod.ext rfl ((invertible_rotation _).inverse_apply_self _)⟩ |>.regular_of_dim (by simp)

@[simp] lemma twistNormal_one : twistNormal 1 = id := funext fun _ => by simp [twistNormal]

@[simp] lemma twistNormal_on_base(a) (z : ℂ) : twistNormal a (z, 0) = (z, 0) := by
  simp [twistNormal]

def complexMk (a b : ℝ) : ℂ := Complex.equivRealProdCLM.symm (a, b)

@[simp] lemma complexMk_re (a b) : (complexMk a b).re = a := rfl

@[simp] lemma complexMk_im (a b) : (complexMk a b).im = b := rfl

@[simp] lemma complexMk_pair (v : ℂ) : complexMk v.re v.im = v := by apply Complex.ext<;>rfl

@[simp] lemma complexMk_zero(a) : complexMk a 0 = a := by apply Complex.ext<;>simp

@[fun_prop] lemma smoothAt_complexMk {X : Type}[TopologicalSpace X][SmoothRetract X]
    {a b : X→ℝ}{x}
    (c:SmoothAt a x)(d:SmoothAt b x):SmoothAt (fun t=>complexMk (a t) (b t)) x:=by unfold complexMk;fun_prop

namespace TorusAxis

def signed : TorusAxis→ℝ→ℝ
 | first=>id
 | second=>Neg.neg

variable (r : TorusAxis)

@[fun_prop] lemma smoothAt_signed(s) : SmoothAt r.signed s := by cases r<;>unfold signed<;>fun_prop

@[simp] lemma signed_signed(s) : r.signed (r.signed s) = s := by cases r<;>simp[signed]

lemma signed_inj : Injective r.signed :=
  (show LeftInverse r.signed r.signed from signed_signed r).injective

@[simp] lemma signed_zero : r.signed 0 = 0 := by cases r<;>simp[signed]

lemma signed_eq{q : TorusAxis} {u v : ℝ} (n : r ≠ q) : r.signed u = q.signed v ↔ u = -v := by
 cases r<;>cases q<;>simp_all [signed];exact neg_eq_iff_eq_neg

def collarChart(z : ComplexPlanePair) : TwoTorus × ℂ :=
  (r.permute (direction z.1, circleParam z.2.re), complexMk (r.signed (1-‖z.1‖)) z.2.im)

lemma collarChart_loop (x) : r.collarChart (rootParam x) = (r.loop x, 0) := by
 simp [rootParam, collarChart, loop, direction_at]

def collarCoords(p : TwoTorus × ℂ) : ComplexPlanePair :=
    ((1-r.signed p.2.re) • (r.permute p.1).1.val, complexMk (angle (-1/2) (r.permute p.1).2) p.2.im)

lemma collarCoords_left {x : ComplexPlanePair} (h : x.2.re ∈ Ico (-1/2 : ℝ) (-1/2+1)) :
    r.collarCoords (r.collarChart x) = x := by
 simp only [collarCoords, collarChart, permute_permute, complexMk_re, complexMk_im, signed_signed,
     sub_sub_cancel, scale_direction, angle_circleParam h, complexMk_pair]

lemma regularAt_collarChart(x) : RegularAt r.collarChart (rootParam x) := by
 refine SmoothLeftInverseAt.immersionAt (g := r.collarCoords) (f := r.collarChart)
   (x := rootParam x)
   ⟨?_, ?_, ?_⟩ |>.regular_of_dim (by simp[localDim_split, localDim_low, localDim_unitCircle, Complex.finrank_real_complex])
 · have : (rootParam x).1 ≠ 0 := UnitSphere.coe_ne_zero _
   unfold collarChart
   fun_prop (disch := assumption)

 · rw [collarChart_loop]
   have w : (r.permute (r.loop x)).2 ≠ circleParam (-1/2) := by
      rw[loop, permute_permute]
      exact fun v=>by have :=(circleParam_eq_of_close
        (show |0-(-1/2)|<1 by norm_num)).mp (circleParam_zero.trans v);norm_num at this
   have := smoothAt_angle w
   unfold collarCoords;fun_prop
 filter_upwards[(Complex.continuous_re.comp continuous_snd).tendsto (rootParam x)
    (Ico_mem_nhds (b := (-1 : ℝ)/2) (a := (-1 : ℝ)/2+1)
       (by norm_num [rootParam]) (by norm_num [rootParam]))] using fun _=>collarCoords_left r

end TorusAxis

end

end OAI.Geometry.DifferentialTopology.Surgery
