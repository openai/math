import OAI.Geometry.DifferentialTopology.Surgery.ResolvingDoublePoints

/-!
Resolve ordinary double points in pairs and match the framings along the inserted tori. A grope
stage has paired exits and optional disk caps.
-/

/-! Move a finite collection of marked points in dimension at least two. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

theorem ambientIsotopic_finite {X : Type}[TopologicalSpace X][SmoothRetract X]
  {n : ℕ}(k : HasDimension X n)(d : 2 ≤ n)
  {U : Set X}(o : IsOpen U)(p : IsPreconnected U)
  {I : Type}{s : Set I}(l : s.Finite){f g : I→X}
  (a : MapsTo f s U)(b : MapsTo g s U)
  (c : InjOn f s)(m : InjOn g s) : ∃e : X≃ₜX, AmbientIsotopic e U ∧ ∀i ∈ s, e (f i) = g i := by
 induction s, l using Set.Finite.induction_on with
 | empty=> exact ⟨_,AmbientIsotopic.refl _,by simp⟩
 | @insert i r j h ih=>
   have u := subset_insert i r
   have t := mem_insert i r
   obtain ⟨e, w, q⟩ := ih (a.mono_left u) (b.mono_left u) (c.mono u) (m.mono u)
   have L := h.image g
   have hxp : e (f i) ∈ U\(g '' r) := ⟨w.mapsTo (a t), fun ⟨_, z, v⟩ =>
        j (c t (u z) (e.injective (v.symm.trans (q _ z).symm)) ▸ z)⟩
   have hyp : g i ∈ U\(g '' r) := ⟨b t, fun ⟨_, z, v⟩ => j (m (u z) t v ▸ z)⟩
   obtain ⟨v, r1, h⟩ :=
     ambientIsotopic_point ((OAI.Geometry.DifferentialTopology.smoothDimLE_of_countable
           L.countable).isPathConnected_diff (t := 0) k (by omega) o
       ⟨⟨_, a t⟩, p⟩).isConnected.isPreconnected
       ((o.sdiff L.isClosed).mem_nhdsSet.mpr Subset.rfl) hxp hyp

   refine ⟨_, w.trans (r1.weaken sdiff_subset), ?_⟩
   rintro _ (rfl|s)
   · exact h
   rw [Homeomorph.trans_apply, q _ s]
   exact r1.fixed_off _ (fun m => m.2 (mem_image_of_mem _ s))

lemma DiskPatch.small_patches_subset {z : ℂ} {U} (h : U∈𝓝 z) :
   ∀ᶠr in 𝓝 (0 : ℝ), ∀q : DiskPatch, q.center = z → q.radius ≤ r → q.doubleDisk ⊆ U := by
 obtain ⟨e, i, t⟩ := Metric.mem_nhds_iff.mp h
 filter_upwards [eventually_lt_nhds (_root_.half_pos i)] with r m
 rintro q rfl s _ ⟨x, g, rfl⟩
 refine t (mem_ball.mpr ?_)
 simp[chart, dist_eq_norm]
 rw[abs_of_pos q.pos]
 nlinarith [q.pos, complexDisk_mem.mp g]

variable {I : Type}

lemma pairwise_disjoint_nhds {X : Type}
   [MetricSpace X]
   {s : Set I}(k : s.Finite){z : I→X}(i : InjOn z s) :
   ∃U : I→Set X, (∀j ∈ s, U j∈𝓝 (z j)) ∧ s.PairwiseDisjoint U := by
 refine ⟨fun j=>{x|∀l∈s,l≠j→dist x (z j)<dist x (z l)},fun j m=>(eventually_all_finite k).mpr ?_,
   fun _ _ _ _ n => ?_⟩
 · intro l p
   by_cases w : l ≠ j
   · have h : z j ≠ z l := Ne.symm fun e => w (i p m e)
     exact ((isOpen_lt (continuous_id.dist continuous_const)
       (continuous_id.dist continuous_const)).eventually_mem
        (by simpa using dist_pos.mpr h: id (z j) |> fun x => dist x (z j)<dist x (z l))).mono
        fun _ b _ => b
   filter_upwards; tauto

 refine disjoint_left.mpr fun _ a b => lt_asymm (a _ ?_ (Ne.symm n)) (b _ ?_ n)
 all_goals assumption

lemma exists_puncturedDisk {s : Set I} (k : s.Finite) {z : I→ℂ} (i : InjOn z s)
    (m : MapsTo z s (ball 0 1)) :
  ∀ᶠr in 𝓝 (0 : ℝ), ∀b : I→DiskPatch, (∀j ∈ s, (b j).center = z j ∧ (b j).radius ≤ r)→∃C :
    PuncturedDisk, C.patches = b '' s := by
 obtain ⟨U, o, v⟩ := pairwise_disjoint_nhds k i
 have h :
     ∀ᶠr in 𝓝 (0 : ℝ), ∀j ∈ s, ∀p : DiskPatch, p.center = z j→p.radius ≤ r→p.doubleDisk ⊆
       U j∩ball 0 1 :=
    (eventually_all_finite k).mpr fun j a => DiskPatch.small_patches_subset (inter_mem (o _ a) (isOpen_ball.mem_nhds (m a)))
 filter_upwards [h] with r a b y
 have q(l)(t : l ∈ s) := a l t _ (y l t).1 (y l t).2
 refine ⟨⟨_, k.image _, ?_, ?_⟩, rfl⟩
 · rintro _ ⟨l, t, rfl⟩ _ ⟨n, u, rfl⟩ w
   exact (v t u (fun e => w (congrArg b e))).mono
       (fun _ h1 => (q l t h1).1)
       (fun _ h1 => (q n u h1).1)
 rintro _ ⟨l, t, rfl⟩ _ x; exact (q l t x).2

lemma puncturedDisk_index {s : Set I} (k : s.Finite) [Nonempty I] :
   ∃C : PuncturedDisk, ∃p : DiskPatch→I, BijOn p C.patches s := by
 have T : (ball (0 : ℂ) 1).Infinite := by
   intro d
   obtain ⟨_, a, b⟩ :=
     SmoothDimLE.point (smoothDimLE_of_countable d.countable)
       (m := 2) (t := 0)
      (fun _ => by simp[localDim_low, Complex.finrank_real_complex]) (by decide)
      (isOpen_ball (x := (0 : ℂ)) (ε := 1)) ⟨_, mem_ball_self one_pos⟩
   exact b a
 have : Finite ↥s := k.to_subtype
 let g : s→ℕ := fun x => (Finite.equivFin _ x).val
 have inj : Injective g := Fin.val_injective.comp (Finite.equivFin _).injective
 classical
 let y := Set.Infinite.natEmbedding _ T
 let z : I→ℂ := fun x => if h : x ∈ s then y (g ⟨x, h⟩)|>.val else 0
 have m (x)(h : x ∈ s) : z x = (y (g ⟨x, h⟩)).val := dite_eq_left h
 have n : InjOn z s := fun _ u _ v e => by
    rw[m _ u, m _ v] at e
    exact congrArg Subtype.val (inj (y.injective (Subtype.ext e)))

 obtain ⟨r, a, t⟩ := ((show ∀ᶠr in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
    (nhdsWithin_le_nhds (exists_puncturedDisk k n (fun _ u => m _ u ▸ (y _).property)))).exists
 let f (x : I) : DiskPatch := ⟨z x, r, a⟩
 obtain ⟨C, b⟩ := t f (fun _ _ => ⟨rfl, le_rfl⟩)
 have g : BijOn f s C.patches := by
   rw[b]
   exact (show InjOn f s from fun _ p _ q e => n p q (congrArg DiskPatch.center e)).bijOn_image
 exact ⟨_, _, g.symm g.invOn_invFunOn.symm⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Matching the two points at each slit with the preimages of actual double points. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def openHemisphere : Set SphereModel := complexSplit.invStereo '' ball 0 1

lemma isOpen_hemisphere : IsOpen openHemisphere :=
   (complexSplit.injectiveRegularOn_invStereo.mono (subset_univ _)).image isOpen_ball

lemma isPreconnected_hemisphere : IsPreconnected openHemisphere :=
  (convex_ball _ _).isPreconnected.image _
   (complexSplit.injectiveRegularOn_invStereo.cont.mono (subset_univ _))

lemma localDim_sphereModel (x : SphereModel) : localDim x = 2 :=
 (modelOrientation.hasDimension _).trans Complex.finrank_real_complex

structure OrdinaryImmersion (f : SphereModel→ComplexPlanePair) : Prop where
 immersion : ∀x, ImmersionAt f x
 ordinary : ∀x y, x ≠ y→f x = f y→x ∈ openHemisphere ∧ TransverseAt f f x y ∧
          ∀z, f z = f x→z = x ∨ z = y

def multipleValues (f : SphereModel→ComplexPlanePair) : Set ComplexPlanePair :=
 {w|∃x y,x≠y∧f x=w∧f y=w}

variable {f : SphereModel→ComplexPlanePair} {w v : ComplexPlanePair}

lemma OrdinaryImmersion.finite_doubleValues (h : OrdinaryImmersion f) :
    (multipleValues f).Finite := by
 have c := transverseAt_self_finite isCompact_univ (fun x _ => h.immersion x)
   (fun x _ y _ n e => ⟨by rw[localDim_sphereModel, localDim_sphereModel, complexPlanePair_localDim], (h.ordinary x y n e).2.1⟩)
 refine (c.image (f ∘ Prod.fst)).subset ?_
 rintro _ ⟨x, y, n, rfl, u⟩
 exact ⟨(x, y), ⟨⟨trivial, trivial⟩, n, u.symm⟩, rfl⟩

def orderedPair {X : Type} (u v : X) : Bool→X := fun b => if b then u else v

variable {X : Type}

lemma orderedPair_inj {u v : X} (n : u ≠ v) : Injective (orderedPair u v) := by
 rintro (i|i) (j|j) <;> simp[orderedPair,n,Ne.symm n]

def SlitCompactification.slitEnds (l : SlitCompactification) (x : DiskPatch× Bool) : SphereModel :=
  orderedPair (l.upperChart x.1 0) (l.lowerChart x.1 0) x.2

lemma SlitCompactification.center_mem (l : SlitCompactification) {p : DiskPatch} (b : Bool) :
    l.slitEnds (p, b) ∈ complexSplit.invStereo '' p.doubleDisk := by
 cases b
 · exact mem_image_of_mem _ (p.mem_image_disk (l.near_origin.2.le.trans (by norm_num)))
 exact mem_image_of_mem _ (p.mem_image_disk (l.near_origin.1.le.trans (by norm_num)))

lemma SlitCompactification.mapsTo_centers (l : SlitCompactification) (C : PuncturedDisk) :
    MapsTo l.slitEnds (C.patches×ˢuniv) openHemisphere :=
  fun w p => image_mono (C.inside _ p.1) (l.center_mem w.2)

lemma SlitCompactification.injOn_centers (l : SlitCompactification) (C : PuncturedDisk) :
    InjOn l.slitEnds (C.patches×ˢuniv) := by
 rintro ⟨p, b⟩ ⟨i, -⟩ ⟨q, a⟩ ⟨j, -⟩ e
 cases C.disjoint.elim i j (fun h => by
    have := disjoint_image_of_injective complexSplit.invStereo_inj h
    exact disjoint_left.mp this (l.center_mem b) (e.symm ▸ l.center_mem a))
 cases orderedPair_inj (l.endpoints_ne p) e
 rfl

lemma OrdinaryImmersion.exists_sheet_pair (h : OrdinaryImmersion f) (i : w ∈ multipleValues f) :
    ∃r : Bool→SphereModel, Injective r ∧ (∀b, r b ∈ openHemisphere ∧ f (r b) = w) ∧
            ∀x, f x = w→x ∈ range r := by
  obtain ⟨x, y, n, a, b⟩ := i
  have e := a.trans b.symm
  refine ⟨orderedPair x y, orderedPair_inj n, fun z => ?_, fun j p => ?_⟩
  · cases z
    · exact ⟨(h.ordinary _ _ n.symm e.symm).1, b⟩
    exact ⟨(h.ordinary _ _ n e).1, a⟩
  rcases (h.ordinary _ _ n e).2.2 j (p.trans a.symm) with rfl|rfl
  · exact ⟨true, rfl⟩
  exact ⟨false, rfl⟩

/-- Resolution indices. -/
structure MatchedDoublePoints (f : SphereModel→ComplexPlanePair) (l : SlitCompactification)
    (C : PuncturedDisk) (k : DiskPatch→ComplexPlanePair) (e : SphereModel≃ₜSphereModel) :
    Prop where
   isotopic : AmbientIsotopic e openHemisphere
   bijOn : BijOn k C.patches (multipleValues f)
   sends_pair : ∀p ∈ C.patches, ∀b, f (e (l.slitEnds (p, b))) = k p
   fiber_eq : ∀p ∈ C.patches, ∀x, f x = k p→ ∃b, e (l.slitEnds (p, b)) = x

lemma OrdinaryImmersion.align (h : OrdinaryImmersion f) (l : SlitCompactification) :
    ∃C k e, MatchedDoublePoints f l C k e := by
 obtain ⟨C, k, d⟩ := puncturedDisk_index h.finite_doubleValues
 choose! u m n g using fun w => @OrdinaryImmersion.exists_sheet_pair f w h

 let r : DiskPatch× Bool→SphereModel := fun w => u (k w.1) w.2
 have y : InjOn r (C.patches ×ˢ univ) := by
    rintro ⟨p, b⟩ ⟨i, -⟩ ⟨q, t⟩ ⟨j, -⟩ s
    have a := d.mapsTo i
    cases d.injOn i j ((n _ a b).2.symm.trans ((congrArg f s).trans (n _ (d.mapsTo j) t).2))
    exact Prod.ext rfl (m _ a s)
 obtain ⟨e, t, o⟩ :=
   ambientIsotopic_finite localDim_sphereModel le_rfl isOpen_hemisphere isPreconnected_hemisphere
    (C.finite.prod finite_univ) (l.mapsTo_centers C)
    (fun w x => (n _ (d.mapsTo x.1) w.2).1) (l.injOn_centers C) y
 refine ⟨_, _, _, t, d, fun p i b =>
   (congrArg f (o _ (show (p, b) ∈ _ from ⟨i, trivial⟩))).trans (n _ (d.mapsTo i) b).2,
   fun p i x w => ?_⟩
 obtain ⟨b, z⟩ := g _ (d.mapsTo i) x w
 exact ⟨b, (o _ ⟨i, trivial⟩).trans z⟩

variable {l : SlitCompactification} {C : PuncturedDisk} {k : DiskPatch→ComplexPlanePair}
  {e : SphereModel≃ₜSphereModel} {U : Set ComplexPlanePair}

namespace MatchedDoublePoints
variable (a : MatchedDoublePoints f l C k e)

include a

lemma chart (h : OrdinaryImmersion f) (p : DiskPatch) (i : p ∈ C.patches) :
    ∃g : ChartMap, RegularAt g 0 ∧ g 0 = k p ∧ ∀ᶠs in 𝓝 (0 : ℝ), ∀u, s ≠ 0→
      (f ∘ e ∘ l.collapseSlits C) (C.cylinderChart p (u, s)) = g (resolvedAnnulus 0 (u, s)) := by
 obtain ⟨w, r, v, d⟩ :=
   (h.ordinary (e (l.upperChart p 0)) (e (l.lowerChart p 0))
    (fun s => l.endpoints_ne p (e.injective s)) ((a.sends_pair p i true).trans (a.sends_pair p i false).symm)).2.1.exists_common_chart
     (by rw[localDim_sphereModel, localDim_sphereModel, complexPlanePair_localDim])
 let b := Prod.map (⇑e ∘ l.upperChart p) (⇑e ∘ l.lowerChart p)
 have g : RegularAt b 0 :=
   RegularAt.prodMap ((l.upperChart_regularAt _).compWith (a.isotopic.isDiffeomorphism.regularAt _))
     ((l.lowerChart_regularAt _).compWith (a.isotopic.isDiffeomorphism.regularAt _))
 refine ⟨w ∘ b ∘ diagonalChange, (diagonalChange_regularAt 0).compWith (h := w ∘ b) ?_, ?_, ?_⟩
 · rw [diagonalChange_zero]; exact g.compWith r
 · rw[comp_apply, comp_apply, diagonalChange_zero]
   exact (v _).trans (a.sends_pair p i true)

 filter_upwards [l.collapse_on_strip C i] with s z u m
 simp only [comp_apply]
 rcases lt_or_gt_of_ne m with t|t
 · rw[(z u).2.2 t, diagonalChange_left u t.le];exact (d _).symm
 rw[(z u).2.1 t, diagonalChange_right u t.le];exact (v _).symm

lemma avoids_nodes {z : C.Surface} (n : z ∉ C.slits) {p} (i : p ∈ C.patches) :
    f (e (l.collapseSlits C z)) ≠ k p := by
 intro t
 obtain ⟨b, u⟩ := a.fiber_eq p i _ t
 cases b
 · exact (l.miss_zero C i n).2 (e.injective u.symm)
 exact (l.miss_zero C i n).1 (e.injective u.symm)

lemma injectiveImmersion_off_slits (h : OrdinaryImmersion f) :
    InjectiveImmersionOn (f∘e∘l.collapseSlits C) C.slitsᶜ := by
 refine ⟨fun x j => ImmersionAt.compWith
    (((l.injectiveRegularOn C).regularAt _ j).compWith (a.isotopic.isDiffeomorphism.regularAt _)).toImmersionAt (h.immersion _), ?_⟩
 intro x i y u w
 by_contra n
 have d : f (e (l.collapseSlits C x)) ∈ multipleValues f :=
    ⟨_, _, fun r => n ((l.injectiveRegularOn C).inj i u (e.injective r)), rfl, w.symm⟩
 obtain ⟨p, j, z⟩ := a.bijOn.surjOn d
 exact a.avoids_nodes i j z.symm

lemma exists_pinchedSurface (h : OrdinaryImmersion f)
    (b : ∀y ∈ multipleValues f, U∈𝓝 y) : ∃χ, PinchedSurface (f ∘ e ∘ l.collapseSlits C) χ U := by
 choose! g s r t using a.chart h
 exact ⟨g, a.injectiveImmersion_off_slits h, s,
   fun _ i _ j e => a.bijOn.injOn i j ((r _ i).symm.trans (e.trans (r _ j))),
   fun p j x k=> by rw [r p j];exact a.avoids_nodes k j,
   fun p i=> by rw [r p i]; exact b _ (a.bijOn.mapsTo i),t⟩

end MatchedDoublePoints

structure ResolvedImmersion (f : SphereModel→ComplexPlanePair) (U : Set ComplexPlanePair)
    {C : PuncturedDisk}
    (g : C.Surface→ComplexPlanePair)(d : DiskPatch→ℂ→ComplexPlanePair) : Prop where
 injective_immersion : InjectiveImmersionOn g univ
 cap : ∀p ∈ C.patches, InjectiveImmersionOn (d p) closedUnitDisk
 disjoint : C.patches.PairwiseDisjoint (fun p => d p '' closedUnitDisk)
 meets : ∀p∈C.patches,∀x,∀z∈closedUnitDisk,g x=d p z→∃u:UnitCircle,x=C.axisLoop p .first u ∧ z=u.val
 thickening : ∀p∈C.patches,∃j:C.Surface× ℂ→ComplexPlanePair,(∀u,ThickeningAt j g (C.axisLoop p .first u))∧
       ∀z:ℂ,j (C.axisLoop p .first (direction z), ↑(1-‖z‖))=d p z
 exterior_eq : g ∘ C.sphereChart=ᶠ[𝓝ˢ openHemisphereᶜ] f
 mapsTo_interior : MapsTo g C.interior U
 caps_subset : ∀p ∈ C.patches, MapsTo (d p) closedUnitDisk U

lemma PuncturedDisk.hemisphere_subset (C : PuncturedDisk) : openHemisphereᶜ ⊆ C.openSpherePart := by
   rintro w h

   rintro ⟨x, i, rfl⟩
   have y : x ∈ (ball 0 1)ᶜ := fun e => h (mem_image_of_mem _ e)
   exact i (C.closedPlane_subset ((mem_of_mem_nhds (nhds_le_nhdsSet y C.near_unitCircleSet))))

lemma PuncturedDisk.sphereChart_beltInclusion (C : PuncturedDisk) :
    MapsTo C.sphereChart openHemisphereᶜ C.interiorᶜ := by
   rintro w h ⟨a, n⟩
   have i := C.hemisphere_subset h
   rcases C.mem_region.mp a with ⟨x,b,e⟩|⟨p,s,t,d,e⟩
   · cases C.regular_sphereChart.inj i (C.mem_openSpherePart_iff.mpr (C.planarRegion_subset b)) e.symm
     exact h (mem_image_of_mem _ (mem_ball_zero_iff.mpr
       ((C.planarChart_Interior (C.planarRegion_subset b)).mp ⟨a, n⟩)))
   obtain ⟨x, u, rfl, _⟩ := C.overlap_coords s i (puncturedTorus_sub d)
      ((C.attach s i (puncturedTorus_sub d)).mp e.symm)
   exact h (mem_image_of_mem _ (C.inside _ s (p.mem_image_disk u.2.le)))

variable {g : C.Surface→ComplexPlanePair} {d : DiskPatch→ℂ→ComplexPlanePair}

lemma ResolvedSheets.resolvedImmersion (s : ResolvedSheets (f ∘ e ∘ l.collapseSlits C) U g d)
    (r : AmbientIsotopic e openHemisphere)(i : MapsTo f openHemisphere U) :
    ResolvedImmersion f U g d := by
 refine ⟨s.injective_immersion, s.caps, s.disjoint, s.meets, s.thickening, ?_, ?_, s.caps_subset⟩
 · rw [Filter.EventuallyEq]
   apply eventually_nhdsSet_iff_forall.mpr
   intro x h
   have m := C.hemisphere_subset h
   filter_upwards [r.germ.filter_mono (nhds_le_nhdsSet h),
      C.open_OpenSpherePart.eventually_mem m,
      (C.regular_sphereChart.smoothAt x m).cont.eventually (s.exterior_eq _ (C.sphereChart_beltInclusion h))] with y a b c
   exact c.trans (by simp [l.from_start b];exact congrArg f a)
 intro x h
 rcases s.interior x h with a|⟨w,m⟩
 · exact a
 exact m.symm ▸ i (r.mapsTo (l.interior_mem C w h))

lemma OrdinaryImmersion.exists_resolution (h : OrdinaryImmersion f) (i : MapsTo f openHemisphere U)
    (o : IsOpen U) :
    ∃C g d, ResolvedImmersion f U (C := C) g d := by
 obtain ⟨l⟩:=show Nonempty SlitCompactification by infer_instance
 obtain ⟨C, k, e, w⟩ := h.align l
 obtain ⟨χ, t⟩ := w.exists_pinchedSurface h (U := U) (by
    rintro _ ⟨x, y, n, rfl, b⟩
    exact o.mem_nhds (i (h.ordinary _ _ n b.symm).1))
 obtain ⟨_, _, u⟩ := t.exists_resolvedSurface
 exact ⟨_, _, _, u.resolvedImmersion w.isotopic i⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Frame the resolved sheets relative to the exterior. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def oppositeHemisphere := openHemisphereᶜ

lemma oppositeHemisphere_eq_image :
    oppositeHemisphere = complexSplit.negateRight.invStereo '' closedUnitDisk := by
 rw [oppositeHemisphere, openHemisphere, OrthogonalSplit.open_cap, show closedUnitDisk =
     closedBall (0 : ℂ) 1 from rfl,
   OrthogonalSplit.closed_cap]
 ext x
 simp [OrthogonalSplit.latitude]

lemma isCompact_oppositeHemisphere : IsCompact oppositeHemisphere :=
  isOpen_hemisphere.isClosed_compl.isCompact

lemma invStereo_mapsTo_equator : MapsTo complexSplit.invStereo unitCircleSet oppositeHemisphere :=
  fun _ u ⟨_, m, e⟩ =>
    (mem_ball_zero_iff.mp m).ne ((complexSplit.invStereo_inj e) ▸ mem_unitCircleSet.mp u)

lemma PuncturedDisk.hemisphere_contracts (C : PuncturedDisk) :
  ∃x ∈ C.sphereChart '' oppositeHemisphere, DifferentialTopology.HomotopicOn (fun _ => x) id
    (C.sphereChart '' oppositeHemisphere) (C.sphereChart '' oppositeHemisphere) := by
 rw[oppositeHemisphere_eq_image, ←image_comp]
 let f := C.sphereChart ∘ complexSplit.negateRight.invStereo
 have a : InjectiveImmersionOn f closedUnitDisk :=
   ((complexSplit.negateRight.injectiveRegularOn_invStereo.toInjectiveImmersionOn.mono
         (subset_univ _)).compWith
   C.regular_sphereChart.toInjectiveImmersionOn) (fun _ w => C.hemisphere_subset (show _ ∈ oppositeHemisphere from oppositeHemisphere_eq_image ▸ mem_image_of_mem _ w))
 obtain ⟨g, h⟩ := a.smoothLeftInverseAt isCompact_closedUnitDisk
 have z:(0:ℂ)∈closedUnitDisk:=by simp
 refine ⟨f 0, mem_image_of_mem _ z, ?_⟩
 exact (((homotopicOn_of_starConvex ((convex_closedBall 0 1).starConvex z)).compWith
    a.cont (mapsTo_image f closedUnitDisk)).comp (h := g) (S := f '' closedUnitDisk)
       (by rintro _ ⟨_, w, rfl⟩;exact (h _ w).smooth_inverse.cont.continuousWithinAt)
       (by rintro _ ⟨_, w, rfl⟩;rwa [(h _ w).left_apply])
       (mapsTo_empty g ∅)).congr (fun _ _ => rfl)
       (by rintro _ ⟨_, w, rfl⟩;simp [(h _ w).left_apply])

variable {C : PuncturedDisk} {f : SphereModel→ComplexPlanePair} {g : C.Surface→ComplexPlanePair}
  {j : SphereModel × ℂ→ComplexPlanePair}

lemma PuncturedDisk.exterior_thickeningAt (a : InjectiveImmersionOn g univ)
    (h : g ∘ C.sphereChart =ᶠ[𝓝ˢ oppositeHemisphere]f)
    (t : ∀x ∈ oppositeHemisphere, ThickeningAt j f x) :
   ∃w : C.Surface× ℂ→ComplexPlanePair, (∀x, ThickeningAt w g x) ∧
       ∀x ∈ oppositeHemisphere, w ∘ Prod.map C.sphereChart id =ᶠ[𝓝 (x, 0)]j := by
 obtain ⟨v, z⟩ := exists_global_thickening C.orientation a
 have k := C.regular_sphereChart.mono C.hemisphere_subset
 obtain ⟨b, l⟩ := k.toInjectiveImmersionOn.smoothLeftInverseAt isCompact_oppositeHemisphere
 let y := j ∘ Prod.map b id
 have d(x)(m : x ∈ oppositeHemisphere) : SmoothInverseAt C.sphereChart b x :=
   (l x m).partner (k.regularAt _ m).dim_eq
 have p : ∀u ∈ C.sphereChart '' oppositeHemisphere, ThickeningAt y g u := by
   rintro _ ⟨x, m, rfl⟩
   have n := (d x m).left_apply
   have q:Prod.map b id (C.sphereChart x,(0:ℂ))=(x,0):=by simp [n]
   refine ⟨(RegularAt.prodMap (d x m).flip.regularAt (RegularAt.id _)).compWith (by rw[q];exact (t x m).regularAt), ?_⟩

   have e := (t x m).restrict_zero.trans (h.symm.filter_mono (nhds_le_nhdsSet m))
   filter_upwards [((show Tendsto b (𝓝 (C.sphereChart x)) (𝓝 x) by simpa only [n] using
      (d x m).smooth_inverse.cont.tendsto).eventually e), (d x m).right] with s v q
   exact v.trans (congrArg g q)
 obtain ⟨u, gx, q⟩ := C.hemisphere_contracts
 have d1 := (p u gx).invert (z u)
 have b1 := normalTransition_homotopic_const (fun x _ => z x) p gx q d1 rfl
 obtain ⟨w, n, l', _⟩ := thickeningAt_handle isCompact_univ (fun x _ => z x)
    (isCompact_oppositeHemisphere.image_of_continuousOn k.cont) p d1 (by rw [inter_univ]; exact b1)
 refine ⟨w, fun x => n x trivial, fun x m => ?_⟩
 have t := (l' _ (mem_image_of_mem _ m)).comp_tendsto
      ((k.smoothAt _ m |>.split (SmoothAt.id (0 : ℂ))).cont)
 filter_upwards [t, continuous_fst.continuousAt.eventually (d x m).left] with s a b3
 exact a.trans (congrArg j (Prod.ext b3 rfl))

def ThickenedExit(C : PuncturedDisk) (p : DiskPatch) (w : C.Surface× ℂ→ComplexPlanePair)
    (h : ℂ→ComplexPlanePair) :
    Prop :=
   ∀x∈unitCircleSet,ThickeningAt (w∘C.exitChart p .first 1) h x

lemma ThickenedExit.congr {p : DiskPatch} {w z : C.Surface× ℂ→ComplexPlanePair} {h}
    (a:ThickenedExit C p w h) (i:p∈C.patches)(s:∀v,w=ᶠ[𝓝 (C.axisLoop p .first v,0)]z):
    ThickenedExit C p z h :=
  have u:= C.relative_exits (⟨p,i⟩,.first) (a:=(1:UnitCircle→UnitCircle)) (by intro r;exact SmoothAt.away _ _) s
  fun _ x => (a _ x).congr (u.eventuallyEq_at (rootCircle_iff.mpr ⟨mem_unitCircleSet.mp x, rfl⟩)).symm

variable {U : Set ComplexPlanePair} {d : DiskPatch→ℂ→ComplexPlanePair}

namespace ResolvedImmersion
variable (b : ResolvedImmersion f U g d)
include b

private lemma match_finite (k : C.Surface× ℂ→ComplexPlanePair) (h : ∀x, ThickeningAt k g x)
    {A : Set DiskPatch}(i : A ⊆ C.patches)(m : A.Finite) :
    ∃w, (∀x, ThickeningAt w g x) ∧ AgreesNearCircle (k∘C.entrance) (w∘C.entrance) ∧
       ∀p ∈ A, ThickenedExit C p w (d p) := by
 induction A, m using Set.Finite.induction_on with
 | empty=> exact ⟨_,h,AgreesNearCircle.rfl,by simp⟩

 | @insert p A n m rec=>
   have v : A ⊆ C.patches := (subset_insert _ _).trans i
   obtain ⟨l, h, g1, t⟩ := rec v
   have j : p ∈ C.patches := i (mem_insert ..)
   let R:=C.boundary ∪ ⋃q∈A,range (C.axisLoop q .first)
   obtain ⟨s, y, e⟩ := b.thickening p j
   obtain ⟨M,f1,u,a,c,w⟩:=C.interpolate_up_to_reflection (R:=R) h j .first y
     (C.isCompact_boundary.union (m.isCompact_biUnion
        (fun q p => isCompact_range
          (continuousOn_univ.mp (C.axisLoop_injectiveImmersionOn (v p) _).cont))))
      (union_subset (by
         rintro x ⟨z, r, rfl⟩
         exact Or.inl (mem_image_of_mem _ (C.mem_openSpherePart_iff.mpr (C.planarRegion_subset (C.planarRegion_side r)))))
        (iUnion₂_subset <| by
          rintro q p _ ⟨r, rfl⟩
          exact Or.inr (C.axisLoop_axes (v p) _ _)))
      (by
        refine disjoint_left.mpr ?_
        intro x r t
        obtain ⟨z, nz, rfl⟩ := t
        rcases r with r|r
        · exact C.torusChart_Boundary j nz r
        obtain ⟨q, hq, h, e⟩ := mem_iUnion₂.mp r
        cases (C.torusChart_eq (v hq) j (slit_subset_interior (show TorusAxis.first.loop h∈slit from rfl)) nz e).1
        exact n hq)

   refine ⟨_, a, g1.chain ?_, ?_⟩
   · apply eventually_nhdsSet_iff_forall.mpr
     rintro _ ⟨v, rfl⟩
     have n :=
       C.entrance_injectiveRegularOn.smoothAt _ (show rootParam v ∈
           _ from ⟨C.planarRegion_side v.property, rfl⟩)
     have z := c _ (show C.planarChart v.val ∈ R from Or.inl (mem_image_of_mem _ v.property))
     exact z.symm.comp_tendsto n.cont

   rintro q (rfl|m1)
   · intro x o
     let E:=C.exitChart q .first 1
     have n:= (C.injectiveRegularOn_exitChart .first j (a:=(1:UnitCircle→UnitCircle)) (fun _=>SmoothAt.away ..)).regularAt
           (x, 0) (rootCircle_iff.mpr ⟨mem_unitCircleSet.mp o, rfl⟩)
     have r:E (x,0)=(C.axisLoop q .first (direction x),0):= by simp [E,PuncturedDisk.exitChart_on_base,mem_unitCircleSet.mp o]
     refine ⟨n.compWith (show RegularAt u (E (x, 0)) from r.symm ▸ (a _).regularAt), ?_⟩
     filter_upwards [(SmoothAt.cont ((SmoothAt.id x |>.mk (SmoothAt.away _ (0 : ℂ))).compWith
             n.smoothAt)).eventually
        (r.symm ▸ w (direction x))] with z hz
     refine hz.trans ?_
     change s ((E (z, 0)).fst, M (E (z, 0)).snd) = d _ z
     dsimp only [E];rw[PuncturedDisk.exitChart_on_base, TorusAxis.signed]
     rcases f1 with rfl|h1
     · simpa using e z
     cases (mem_singleton_iff.mp h1)
     simpa using e z
   exact (t q m1).congr (v m1) (fun v =>
     (c _ (Or.inr (mem_iUnion₂.mpr ⟨_, m1, v, rfl⟩))).symm)

lemma match_all (h : ∀x ∈ oppositeHemisphere, ThickeningAt j f x) :
   ∃w, (∀v, ThickeningAt w g v) ∧
     AgreesNearCircle (j∘ Prod.map complexSplit.invStereo id) (w∘C.entrance) ∧ ∀p ∈ C.patches,
       ThickenedExit C p w (d p) := by
 obtain ⟨k, q, s⟩ := PuncturedDisk.exterior_thickeningAt b.injective_immersion b.exterior_eq h
 obtain ⟨_, a, c, d⟩ := b.match_finite k q Subset.rfl C.finite
 have r : AgreesNearCircle (j∘ Prod.map complexSplit.invStereo id) (k∘C.entrance) := by
    apply eventually_nhdsSet_iff_forall.mpr
    rintro _ ⟨x, rfl⟩
    exact (s _ (invStereo_mapsTo_equator x.property)).symm.comp_tendsto
       ((complexSplit.smoothAt_invStereo x.val).split (SmoothAt.id 0)).cont
 exact ⟨_, a, r.chain c, d⟩

end ResolvedImmersion

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

inductive StageKind
/-- The framing with no twist. -/
| plain

| capped
deriving DecidableEq

def IsFreeTip(m : StageKind) (r : TorusAxis) : Prop := m=.plain ∨ r=.second

structure GropeStage (m : StageKind) where
  surface : FramedSurface
  untwisted_tip : ∀i : surface.AxisIndex, IsFreeTip m i.2→surface.twist i = 1
  cap : DiskPatch→FramedSurface
  empty_caps : m=.capped→∀p ∈ surface.base.patches, (cap p).base.patches=∅
  root_agrees : m=.capped→∀p:surface.base.patches,AgreesNearCircle (cap p).root.chart (surface.exit (p,.first)).chart
  disjoint_caps : m=.capped→surface.base.patches.PairwiseDisjoint (fun p => (cap p).offRoot)
  disjoint_surface : m=.capped→∀p ∈ surface.base.patches, Disjoint surface.support (cap p).offRoot

namespace GropeStage
variable {m : StageKind}

def capSupport (b : GropeStage m) : Set ComplexPlanePair :=
 {x|m=.capped ∧ ∃p∈b.surface.base.patches,x∈ (b.cap p).offRoot}

def offRoot (b : GropeStage m) : Set ComplexPlanePair := b.surface.offRoot ∪ b.capSupport

instance : Nonempty FramedSurface :=
   (empty_framedSurface (InjectiveRegularOn.id _)).elim fun t _ => ⟨t⟩

instance nonempty(m : StageKind) : Nonempty (GropeStage m) := by
 obtain ⟨t, h, _⟩ := empty_framedSurface (InjectiveRegularOn.id _)
 have no:∀p∈t.base.patches,False:= by simp[h]
 refine ⟨⟨t, fun i => (no _ i.1.2).elim, fun _ => t, fun _ _ _ => h,
    fun _ p=>(no _ p.2).elim, by simp [h], by simp [h]⟩⟩

end GropeStage

variable {f : SphereModel→ComplexPlanePair} {U : Set ComplexPlanePair} {C : PuncturedDisk}
  {g : C.Surface→ComplexPlanePair} {w : C.Surface × ℂ→ComplexPlanePair}
  {d : DiskPatch→ℂ→ComplexPlanePair}{m : StageKind}

lemma fail_isFreeTip {r}(n:¬IsFreeTip m r):m=.capped∧r=.first:=by
 cases m<;>cases r<;>simp_all [IsFreeTip]

lemma not_free_capped_axis :¬ IsFreeTip .capped .first:=by simp [IsFreeTip]

namespace ResolvedImmersion

private lemma choose_cap (b : ResolvedImmersion f U g d)
    {y : C.Surface× ℂ→ComplexPlanePair}
    (s:C.AdjustedFraming w y {i |IsFreeTip m i.2})
    (l : ∀p ∈ C.patches, ThickenedExit C p w (d p))
    (p : DiskPatch)(r : TorusAxis) :
    ∃a : UnitCircle→UnitCircle, (∀x, SmoothAt a x) ∧ (IsFreeTip m r→a = 1) ∧
       ∃t : FramedSurface, p ∈ C.patches→ Untwisted (y∘C.exitChart p r a) ∧
        ((¬IsFreeTip m r)→ t.base.patches=∅ ∧ AgreesNearCircle t.root.chart (y∘C.exitChart p r a) ∧
            t.support = d p '' closedUnitDisk) := by
 by_cases e : p ∈ C.patches
 · by_cases h : IsFreeTip m r
   · exact ⟨1, fun _ => SmoothAt.away .., fun _ => rfl, Classical.ofNonempty, fun _ =>
      ⟨s.untwisted (⟨p, e⟩, r) h, fun n => (n h).elim⟩⟩
   obtain ⟨j, rfl⟩ := fail_isFreeTip h

   obtain ⟨a,k,u,t,h1,r⟩:=exists_framed_cap (b.cap _ e) ((l p e).congr e (s.rel (⟨p,e⟩,.first) h))
   have g:y∘C.exitChart p .first 1 ∘twistNormal a= y ∘ C.exitChart p .first a:=by simp [PuncturedDisk.exitChart,Function.comp_assoc]
   exact ⟨_, k, fun u => (h u).elim, t, by rw[←g];exact fun _ => ⟨u, fun _ => ⟨h1, r⟩⟩⟩
 exact ⟨1, fun _ => SmoothAt.away .., fun _ => rfl, Classical.ofNonempty, fun x => (e x).elim⟩

lemma exists_gropeStage (b : ResolvedImmersion f U g d) (m : StageKind)
    {j : SphereModel× ℂ→ComplexPlanePair}
    (h : ∀x ∈ oppositeHemisphere, ThickeningAt j f x)
    (k : Untwisted (j∘Prod.map complexSplit.invStereo id)) :
   ∃z : GropeStage m, AgreesNearCircle z.surface.root.chart (j∘Prod.map complexSplit.invStereo id) ∧
     z.offRoot ⊆ U := by
 obtain ⟨v, l, q, o⟩ := b.match_all h
 obtain ⟨y, s⟩ := C.adjust_framings
    (thickeningAt_injectiveRegularOn (K := C.surfaceRegion) (fun x _ => l x) ((b.injective_immersion.mono (subset_univ _)).inj))
    {i|IsFreeTip m i.2}
 choose yarn sky one ca art using b.choose_cap s o
 let t : FramedSurface := ⟨C, y, s.regular, k.congr (q.chain s.entrance), yarn, fun p _ => sky p,
    fun p i r => (art p r i).1⟩

 have base (x) (u : x ∈ t.base.surfaceRegion) : t.embedding x = g x :=
   (s.agrees (show (x, 0) ∈ C.zeroSection from ⟨u, rfl⟩)).symm.trans (l x).apply_zero
 have pp (e:m=.capped) {p}(u:p∈C.patches):=(art p TorusAxis.first u).2 (e ▸ not_free_capped_axis)
 have kk (e:m=.capped){p}(i:p∈C.patches):(ca p .first).offRoot ⊆ d p '' closedUnitDisk:=
   fun _ m => (pp e i).2.2 ▸ m.1
 have fxi (e:m=.capped) (p:t.base.patches): AgreesNearCircle (ca p.val .first).root.chart (t.exit (p,.first)).chart:=
   (pp e p.2).2.1
 refine ⟨⟨t,fun i=> one _ _,fun p=>ca p .first,fun e _ i=> (pp e i).1,
   fxi, fun e _ i _ j w => (b.disjoint i j w).mono (kk e i) (kk e j), ?_
   ⟩, (q.chain s.entrance).sym, ?_⟩
 · intro e p i
   refine disjoint_left.mpr ?_
   rintro z ⟨x, a, rfl⟩ u
   obtain ⟨d1, d2, c⟩ := kk e i u
   obtain ⟨v, rfl, rfl⟩ := b.meets _ i _ _ d2 ((base x a).symm.trans c.symm)

   apply u.2
   rw [AgreesNearCircle.Z_eq (fxi e ⟨_, i⟩), FramedLoop.image_eq_range, t.circle_exit]
   exact mem_range_self v
 rintro x (H|⟨e,p,i,u⟩)
 · change x ∈ t.offRoot at H
   rw[t.offRoot_eq] at H
   obtain ⟨z, w, rfl⟩ := H
   rw[base z w.1]
   exact b.mapsTo_interior w
 exact image_subset_iff.mpr (b.caps_subset _ i) (kk e i u)

end ResolvedImmersion

theorem OrdinaryImmersion.gropeStage (a : OrdinaryImmersion f) (b : MapsTo f openHemisphere U)
    (o : IsOpen U)
    (m : StageKind)
    {j : SphereModel× ℂ→ComplexPlanePair}
    (h : ∀x ∈ oppositeHemisphere, ThickeningAt j f x)
    (k : Untwisted (j∘Prod.map complexSplit.invStereo id)) :
   ∃z : GropeStage m, AgreesNearCircle z.surface.root.chart (j∘Prod.map complexSplit.invStereo id) ∧
     z.offRoot ⊆ U := by
 obtain ⟨_, _, _, r⟩ := a.exists_resolution b o
 exact r.exists_gropeStage m h k

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X Y Z : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z]
   [SmoothRetract Z]

/-- Carry prescribed values via a chart. -/
def Surgery.IntertwinesNear {X Y Z : Type} [TopologicalSpace X]
   (j : X→Y)(K : Set X)(f : X→Z)(w : Y→Z) : Prop :=
   ∀x ∈ K, w∘j=ᶠ[𝓝 x] f

namespace Surgery.IntertwinesNear
variable {j : X→Y} {K : Set X} {f : X→Z} {w r : Y→Z}

omit [TopologicalSpace Z][SmoothRetract Z] in
lemma start [Nonempty X] (s : InjectiveRegularOn j K) (k : IsCompact K)
   (f : X→Z) : ∃w, IntertwinesNear j K f w := by
 obtain ⟨q, p⟩ := s.toInjectiveImmersionOn.smoothLeftInverseAt k
 exact ⟨f∘q, fun _ i => (p _ i).left.mono fun _ e => congrArg _ e⟩

omit [SmoothRetract X][TopologicalSpace Y][SmoothRetract Y][TopologicalSpace Z][SmoothRetract Z] in
lemma image (h : IntertwinesNear j K f w) : w '' (j '' K) = f '' K := by
 rw[←image_comp]
 exact EqOn.image_eq fun _ i => (h _ i).eq_of_nhds

lemma injectiveRegularOn (h : IntertwinesNear j K f w) (s : InjectiveRegularOn j K)
    (u : InjectiveRegularOn f K) :
   InjectiveRegularOn w (j '' K) := by
 constructor
 · rintro _ ⟨x, i, rfl⟩
   exact ((u.regularAt _ i).congr (h _ i)).of_comp_regular (s.regularAt _ i)
 rintro _ ⟨x, i, rfl⟩ _ ⟨y, k, rfl⟩ e
 exact congrArg j (u.inj i k (((h _ i).eq_of_nhds.symm.trans e).trans (h _ k).eq_of_nhds))

omit [TopologicalSpace Z] [SmoothRetract Z] in
lemma shift (h : IntertwinesNear j K f w) (s : InjectiveRegularOn j K)
   (a : r =ᶠ[𝓝ˢ (j '' K)] w) : IntertwinesNear j K f r := by
 intro x i
 apply EventuallyEq.trans _ (h _ i)
 exact a.comp_tendsto ((s.regularAt _ i).smoothAt.cont.tendsto.mono_right
   (nhds_le_nhdsSet (mem_image_of_mem _ i)))

end Surgery.IntertwinesNear

omit [TopologicalSpace Z][SmoothRetract Z] in
lemma RegularAt.eventuallyEq_of_comp
   {w r : Y→Z}{j : X→Y}{x : X}(a : RegularAt j x)(h : w∘j =ᶠ[𝓝 x] r∘j) :
   w=ᶠ[𝓝 (j x)]r := by
 filter_upwards[a.image_mem_nhds h]
 rintro _ ⟨x, e, rfl⟩;exact e

lemma Surgery.injectiveRegularOn_clusters {I : Type} {J : Set I} {A : Set X} {B : I→Set X}
   {M : I→Set Y}
   {w : X→Y}
   (k : InjectiveRegularOn w A)
   (b : ∀i ∈ J, InjectiveRegularOn w (B i))
   (h : ∀i ∈ J, MapsTo w (B i \ A) (M i))
   (p : J.PairwiseDisjoint M)
   (d : ∀i ∈ J, Disjoint (w '' A) (M i)) :
   InjectiveRegularOn w (A∪⋃i ∈ J, B i) := by
 constructor
 · rintro x (a|s)
   · exact k.regularAt x a
   obtain ⟨i, u, m⟩ := mem_iUnion₂.mp s;exact (b _ u).regularAt _ m
 intro x u y v e

 have n {x}(u : x ∈ A∪⋃i ∈ J, B i) (z : x ∉ A) : ∃i ∈ J, x ∈ B i :=
   let ⟨i, r, t⟩ := mem_iUnion₂.mp ((mem_union ..).mp u |>.resolve_left z)
   ⟨i, r, t⟩

 by_cases a : x ∈ A
 · by_cases c : y ∈ A
   · exact k.inj a c e
   obtain ⟨i, j, t⟩ := n v c
   exact (disjoint_left.mp (d _ j) ⟨_, a, e⟩ (h i j ⟨t, c⟩)).elim
 obtain ⟨i, j, t⟩ := n u a

 by_cases c : y ∈ A
 · exact (disjoint_left.mp (d _ j) ⟨_, c, e.symm⟩ (h i j ⟨t, a⟩)).elim
 obtain ⟨l, r, g⟩ := n v c
 by_cases q : i = l
 · exact (b _ j).inj t (q.symm ▸ g) e
 exact (disjoint_left.mp (p j r q) (h _ j ⟨t, a⟩) (e.symm ▸ h _ r ⟨g, c⟩)).elim

namespace Surgery.DiskPatch

def thickMap(p : DiskPatch) : ChartMap := Prod.map p.chart id

lemma injectiveRegularOn_thickMap(p : DiskPatch) (K) : InjectiveRegularOn p.thickMap K :=
 ⟨fun x _ => ((p.smoothInverseAt x.1).prodMap (SmoothInverseAt.id x.2)).regularAt,
 fun _ _ _ _ e => Prod.ext (p.inj (congr_arg Prod.fst e)) (show (p.thickMap _).2 = (p.thickMap _).2 from congr_arg Prod.snd e)⟩

lemma maps_thickMap {T : PuncturedDisk} {p} (i : p ∈ T.patches) :
    MapsTo p.thickMap rootCircle (zeroSection T.planarRegion) := by
 rintro _ ⟨v, rfl⟩
 exact ⟨T.patch_circle_mem i v.prop, rfl⟩

end Surgery.DiskPatch
namespace Surgery.PuncturedDisk
variable (T : PuncturedDisk) (a : DiskPatch→PuncturedDisk) {p q : DiskPatch}

def thickInclusion (p : DiskPatch) : (a p).Surface × ℂ→ (T.assemble a).Surface × ℂ :=
   Prod.map (T.branchMap a p) id

lemma thickInclusion_injectiveRegularOn (i : p ∈ T.patches) :
    InjectiveRegularOn (T.thickInclusion a p) (a p).zeroSection :=
   ((T.nested_assemble a i).injectiveRegularOn_F.prodMap (InjectiveRegularOn.id _))

lemma thickInclusion_entry (i : p ∈ T.patches) {x : ComplexPlanePair}
    (k : x ∈ Surgery.zeroSection (a p).planarRegion) :
   (T.thickInclusion a p) ∘ (a p).entrance=ᶠ[𝓝 x] (T.assemble a).entrance ∘ p.thickMap := by
 filter_upwards[(continuousAt_fst (p := x)).eventually ((T.nested_assemble a i).near_planarChart
       k.1)]
 with y w
 exact Prod.ext w rfl

lemma regularOn_base :
    InjectiveRegularOn (T.assemble a).entrance (Surgery.zeroSection T.planarRegion) :=
    (T.assemble a).entrance_injectiveRegularOn.mono (zeroSection_mono (T.base_subset a))

def thickBase := (T.assemble a).entrance '' Surgery.zeroSection T.planarRegion

def thickBranches (p : DiskPatch) := T.thickInclusion a p '' (a p).zeroSection

lemma isCompact_thickBase : IsCompact (T.thickBase a) :=
  (T.isCompact_planarRegion.prod (isCompact_singleton (x := (0 : ℂ)))).image_of_continuousOn
    (T.regularOn_base a).cont

lemma isCompact_thickBranches (i : p ∈ T.patches) : IsCompact (T.thickBranches a p) :=
 (a p).isCompact_zeroSection.image_of_continuousOn (T.thickInclusion_injectiveRegularOn a i).cont

lemma on_thickBase {y} (i : p ∈ T.patches) (u : y ∈ T.thickBase a) (d : y ∈ T.thickBranches a p) :
   ∃x ∈ rootCircle, (T.assemble a).entrance (p.thickMap x) = y := by
 obtain ⟨⟨x, _⟩, ⟨k, rfl⟩, rfl⟩ := u
 obtain ⟨⟨z, _⟩, ⟨w, _⟩, e⟩ := d
 obtain ⟨r, h, v, _⟩ := T.overlap_base a i k w (congrArg Prod.fst e.symm)
 exact ⟨(r, 0), zeroSection_unitCircleSet ▸ show (r, 0) ∈ Surgery.zeroSection unitCircleSet from ⟨h,
       rfl⟩, congrArg _ (Prod.ext v.symm rfl)⟩

lemma first_thickBranches {p y} (w : y ∈ T.thickBranches a p) : y.1 ∈ T.branchImage a p := by
 obtain ⟨x, i, rfl⟩ := w;exact mem_image_of_mem _ i.1

lemma thickBranches_pair : T.patches.PairwiseDisjoint (T.thickBranches a) := fun _ i _ j e =>
    disjoint_left.mpr fun _ h b =>
      disjoint_left.mp (T.branchImage_pair a i j e) (T.first_thickBranches a h)
        (T.first_thickBranches a b)

lemma assemble_ZeroSection :
   (T.assemble a).zeroSection = T.thickBase a ∪ ⋃p ∈ T.patches, T.thickBranches a p := by
 ext ⟨x, y⟩
 simp only [PuncturedDisk.zeroSection, T.region_assemble a, thickBase, thickBranches, baseImage,
     branchImage, thickInclusion, entrance,
   prodMap_image_prod, Surgery.zeroSection, image_id, mem_singleton_iff, mem_prod, mem_union,
   mem_iUnion]
 grind

lemma inclusion_exitChart {D : PuncturedDisk} {z : DiskPatch} (g : T.NestedPatches D z)
   (i : q ∈ T.patches)(r : TorusAxis){b : UnitCircle→UnitCircle}(m : ∀x, SmoothAt b x) :
   Prod.map (T.inclusion D z) id ∘ T.exitChart q r b =ᶠ[𝓝ˢ rootCircle]
       D.exitChart (z.comp q) r b := by
 apply eventually_nhdsSet_iff_forall.mpr
 rintro _ ⟨x, rfl⟩
 have h := (regularAt_twistNormal m (z := rootParam x) (UnitSphere.coe_ne_zero _)).compWith
          (show RegularAt r.collarChart (twistNormal b (rootParam x)) by
             rw[show twistNormal b (rootParam x) = rootParam x from twistNormal_on_base _ _]
             exact r.regularAt_collarChart _)
 have c := (continuousAt_fst.comp h.smoothAt.cont).tendsto
 simp only [comp_apply, show twistNormal b (rootParam x) = rootParam x from twistNormal_on_base _ _,
     r.collarChart_loop] at c
 filter_upwards [c.eventually (open_OpenPuncturedTorus.eventually_mem
       (puncturedTorus_sub (axes_sub (arc_axes _ _))))]
 with w j
 exact Prod.ext (g.agrees_on_torus i j) rfl

end Surgery.PuncturedDisk

end

end OAI.Geometry.DifferentialTopology
