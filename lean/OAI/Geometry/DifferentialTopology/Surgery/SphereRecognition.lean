import OAI.Geometry.DifferentialTopology.Surgery.AbelianTransport
import OAI.Geometry.DifferentialTopology.Surgery.IntersectionMatrix
import OAI.Geometry.DifferentialTopology.Surgery.SphereCobordism

/-!
Reduce sphere recognition to handle slides, finger moves and Whitney cancellation. Construct
transverse families of attaching spheres and parallel test spheres for their intersections.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {I J : Type} [Finite J] [DecidableEq J]
variable {M X Y : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]

variable {l : SphereFrames I M} {p : SphereFrames J M} {D : I → M → Sphere₂}

def sphereClasses (p : SphereFrames J M) : J → ReducedH₂ M := fun j => sphereClass (coreMap p j)

def PresentedBy (s : CospanClass M Y) (p : SphereFrames J M) :=
   ∃ g : EquidimensionalMaps J 2 3 Y, ∃ u, ∃ a : FramedSurgery p g u, s = a.trace.withCylinder

def AdmitsSlides (s : CospanClass M Y) :=
  ∀ {p : SphereFrames J M}, PresentedBy s p → ∀ j k : J, j ≠ k →
     ∃ q, PresentedBy s q ∧
        sphereClasses q = update (sphereClasses p) j (sphereClasses p j + sphereClasses p k)

variable {s : CospanClass M Y} {t : CospanClass M X}

omit [DecidableEq J] [CompactSpace Y] in
lemma PresentedBy.framedAttachment (a : PresentedBy s p) : FramedAttachment p :=
  let ⟨_, _, b, _⟩ := a;b.source

omit [DecidableEq J] in
lemma PresentedBy.reindex [Finite I] (a : PresentedBy s p)
    (e : I ≃ J) :
    PresentedBy s (fun i => p (e i)) := by
 obtain ⟨g, c, b, rfl⟩ := a
 exact ⟨_, _, b.reindex e, congr_arg CospanClass.withCylinder (b.reindex_trace e).symm⟩

lemma PresentedBy.negate_column (a : PresentedBy s p)
    (j : J) :
   ∃ q, PresentedBy s q ∧ sphereClasses q = update (sphereClasses p) j (-sphereClasses p j) := by
 obtain ⟨g, c, b, rfl⟩ := a
 let z := (sphereSplit 2).negateRight.change (sphereSplit 2)
 let h (k : J) := if k = j then z else LinearIsometryEquiv.refl ℝ _
 let l (_ : J) := LinearIsometryEquiv.refl ℝ (Euclidean 2)
 refine ⟨_, ⟨_, _, b.reindexFrames (e := .refl _) (k' := constantIndex J 3)
       (h' := constantIndex J 2) h l, by rw [b.trace_reindexFrames]⟩, funext fun k => ?_⟩
 change sphereClass (coreMap p k ∘ sphereIsometry (h k)) = _
 by_cases v : k = j
 · obtain rfl := v
   simp [h, update_self, sphereClass_pre (continuousOn_univ.mp
         (b.source.core_injectiveImmersionOn _).cont)
     (isDiffeomorphism_sphereIsometry z).cont, z, degree_flip, sphereClasses]
 simp [v, h]; rfl

def RealizesMatrix (D : I → M → Sphere₂) (s : CospanClass M Y) (A : IntMatrix I J) :=
  ∃ p, PresentedBy s p ∧ intersectionMatrix D p = A

lemma AdmitsSlides.rowOperations
  [Fintype I] [Fintype J] [DecidableEq I] [Nonempty M]
  (a : PresentedBy t l) (u : PresentedBy s p)
  (f : ExtendsSpheres M 1)
  (c : ExtendsSpheresInTrace 3 (t.reverse •• s))
  (v : ExtendsSpheres ↥(coreExterior l) 2)
  (m : ∀i, ThomMap l i (D i))
  (step : AdmitsSlides (J := J) s) :
  RowOperations (RealizesMatrix (J := J) D s) := by
 refine ⟨⟨_, p, u, rfl⟩, ?_, ?_, ?_⟩
 · rintro _ ⟨q, ⟨_, _, d, rfl⟩, rfl⟩
   obtain ⟨_, _, b, rfl⟩ := a
   exact ThomMap.spansLattice f b d c v m
 · rintro _ ⟨q, d, rfl⟩ j
   obtain ⟨r, h, e⟩ := d.negate_column j
   refine ⟨_, h, ?_⟩
   unfold intersectionMatrix
   change (fun j i => intersectionFunctional (D i) (sphereClasses r j)) = _
   rw [e]; ext k i
   by_cases w : k = j
   · simp only [w, update_self, map_neg];rfl
   rw [update_of_ne w, update_of_ne w];rfl

 · rintro _ ⟨q, d, rfl⟩ j k v
   obtain ⟨r, h, e⟩ := step d j k v
   refine ⟨_, h, ?_⟩
   unfold intersectionMatrix
   change (fun j i => intersectionFunctional (D i) (sphereClasses r j)) = _
   rw [e]; ext l i
   by_cases w : l = j
   · simp only [w, update_self, map_add];rfl
   rw [update_of_ne w, update_of_ne w];rfl

lemma AdmitsSlides.exists_algebraicDualPair
  [Finite I] [DecidableEq I] [Nonempty M]
  (a : PresentedBy t l) (u : PresentedBy s p)
  (f : ExtendsSpheres M 1)
  (c : ExtendsSpheresInTrace 3 (t.reverse •• s))
  (v : ExtendsSpheres ↥(coreExterior l) 2)
  (w : ExtendsSpheres ↥(coreExterior p) 2)
  (o : AdmitsSlides (J := I) t)
  (d : AdmitsSlides (J := J) s) :
  ∃ D p, AlgebraicDualPair l p D ∧ PresentedBy s p := by
 let := Fintype.ofFinite I
 let := Fintype.ofFinite J
 choose D m using a.framedAttachment.exists_thomMap
 choose G g using u.framedAttachment.exists_thomMap
 obtain ⟨_, ⟨q, r, rfl⟩, e, h⟩ := (d.rowOperations a u f c v m).reduce_to_identity
      (o.rowOperations u a f (by simpa using c.rev) w g)
 exact ⟨_, _, ⟨a.framedAttachment, (r.reindex e).framedAttachment, m, h⟩, r.reindex e⟩

omit [DecidableEq J] in
lemma PresentedBy.transport_isotopy {U : Set M} {e : M ≃ₜ M}
  (u : PresentedBy s p) (k : AmbientIsotopic e U) :
  PresentedBy s (castAttachingMaps e p) :=
   let ⟨_, _, b, w⟩ := u
   ⟨_, _, _, w.trans (trace_invariant_isotopy b k (AmbientIsotopic.refl univ)).symm⟩

variable [Finite I] [DecidableEq I] {p : SphereFrames I M}

omit [CompactSpace M] [Finite I] in
lemma AlgebraicDualPair.isotopy {U : Set M} {e : M ≃ₜ M}
  (a : AlgebraicDualPair l p D) (k : AmbientIsotopic e U) :
  AlgebraicDualPair l (castAttachingMaps e p) D :=
   ⟨a.left, a.right.cast k.isDiffeomorphism, a.thomMap, fun j => by
        unfold intersectionMatrix
        have r := congr_arg (· fundamentalClass)
           (mapH₂_homotopicOn ((k.homotopicOn.weaken Subset.rfl Subset.rfl (empty_subset _)).precomp
              (a.right.core_injectiveImmersionOn j).cont (mapsTo_univ _ _)))
        change sphereClass (coreMap p j) = sphereClass (coreMap (castAttachingMaps e p) j) at r
        rw [←r]; exact a.matrix_eq j⟩

lemma AlgebraicDualPair.exists_transverseDualPair
  (a : AlgebraicDualPair l p D)
  (u : PresentedBy s p)
  (d : HasDimension M 4) :
  ∃ p, TransverseDualPair l p D ∧ PresentedBy s p := by
 obtain ⟨_, _, _, k, t⟩ := (a.right.exists_transverse_isotopy a.left).exists
 refine ⟨_, ⟨a.isotopy k, d, fun i j x y e => (t j i y x ?_ e.symm).swap⟩, u.transport_isotopy k⟩
 rw [hasDimension_sphere 3 x, hasDimension_sphere 3 y, d]

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

def HandleSlideExistence :=
  ∀ {M Y : Type} [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] [Nonempty M]
    [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y] [Nonempty Y]
    {I : Type} [Finite I] [DecidableEq I]
    {s : CospanClass M Y},
  HasDimension M 4 → ExtendsSpheres M 1 → AdmitsSlides (J := I) s

variable {M X Y : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]

variable {I : Type} [Finite I] [DecidableEq I]
 {D : I → M → Sphere₂} {l p : SphereFrames I M}

abbrev CommonExterior (l p : SphereFrames I M) := coreExterior l ∩ coreExterior p

abbrev SimplyConnectedExterior (l p : SphereFrames I M) := ExtendsSpheres ↥(CommonExterior l p) 2

def FingerReduction :=
  ∀ {M : Type} [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] [Nonempty M]
   {I : Type} [Finite I] [DecidableEq I] [Nonempty I]
   {l p : SphereFrames I M} {D},
   TransverseDualPair l p D → ExtendsSpheres M 1 →
   ExtendsSpheres ↥(coreExterior l) 2 → ExtendsSpheres ↥(coreExterior p) 2 →
   ∃ e : M ≃ₜ M, AmbientIsotopic e univ ∧
      TransverseDualPair l (castAttachingMaps e p) D ∧ SimplyConnectedExterior l
        (castAttachingMaps e p)

def WhitneyReduction :=
  ∀ {M : Type} [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] [Nonempty M]
   {I : Type} [Finite I] [DecidableEq I] [Nonempty I]
   {l p : SphereFrames I M} {D : I → M → Sphere₂},
   TransverseDualPair l p D → ExtendsSpheres M 1 → SimplyConnectedExterior l p →
     Nonempty (Orientation M PlanePair) →
   (∃ f : M → Euclidean 4, InjectiveRegularOn f (coreExterior l)) →
   ∃ (k : M ≃ₜ M), ∃ x y, SingleCrossings (p := 2) (q := 2) l p k x y

variable {u : CospanClass X Y}

def MatchedPresentation (u : CospanClass X Y) (spring : Prop) :=
  ∃ M : CompactManifold, ExtendsSpheres M 1 ∧ ExtendsSpheres M 2 ∧
  ∃ (I : Type) (_ : Finite I) (_ : DecidableEq I) (l p : SphereFrames I M) (D : I → M → Sphere₂)
     (s : CospanClass M X) (t : CospanClass M Y),
     TransverseDualPair l p D ∧
     ExtendsSpheres ↥(coreExterior l) 2 ∧ ExtendsSpheres ↥(coreExterior p) 2 ∧
     PresentedBy s l ∧ PresentedBy t p ∧ u = s.reverse •• t ∧
     (spring → SimplyConnectedExterior l p)

abbrev TransversePresentation (u : CospanClass X Y) := MatchedPresentation u False

abbrev SimplePresentation (u : CospanClass X Y) := MatchedPresentation u True

omit [DecidableEq I] in
lemma SphereCobordism.source_exterior_simple [Nonempty Y] (a : SphereCobordism u)
    {s : CospanClass M X} (t : PresentedBy s l) [Nonempty M] :
   ExtendsSpheres ↥(coreExterior l) 2 :=
 let ⟨_, _, b, _⟩ := t
 let ⟨_, h⟩ := a.source_diffeo
 b.extendsSpheres_exterior a.source_dim ((fill_sphere (by decide)).homeomorph h.homeomorph)

omit [DecidableEq I] in
lemma SphereCobordism.target_exterior_simple [Nonempty Y] (a : SphereCobordism u)
    {s : CospanClass M Y} (t : PresentedBy s p) [Nonempty M] :
    ExtendsSpheres ↥(coreExterior p) 2 :=
 let ⟨_, _, b, _⟩ := t
 b.extendsSpheres_exterior a.target_dim a.target_simple

lemma transversePresentation_of_slides [Nonempty Y] (m : HandleSlideExistence)
    (a : SphereCobordism u) : TransversePresentation u := by
 classical
 have : Nonempty X :=
    a.source_diffeo.elim fun f _ => (sphere_ne (by decide)).map f
 obtain ⟨M, e, k, r, I, J, _, _, l, q, _, _, _, _, b, d, v⟩ := a.decomposition
 have t : PresentedBy b.trace.withCylinder l := ⟨_, _, b, rfl⟩
 have j : PresentedBy d.trace.withCylinder q := ⟨_, _, d, rfl⟩
 obtain ⟨_, _, h, p⟩ := AdmitsSlides.exists_algebraicDualPair t j k
     (by rw [←v];exact a.trace_extends) (a.source_exterior_simple t) (a.target_exterior_simple j) (m e k) (m e k)
 obtain ⟨_, f, y⟩ := h.exists_transverseDualPair p e
 exact ⟨M, k, r, I, _, _, l, _, _, _, _, f, a.source_exterior_simple t, a.target_exterior_simple y,
     t, y, v, nofun⟩

lemma simplePresentation_of_finger [Nonempty Y] (d : FingerReduction)
    (a : SphereCobordism u) (p : TransversePresentation u) :
    SimplePresentation u := by
 obtain ⟨M, e, j, I, _, _, l, r, D, s, t, h, w, v, q, y, k, _⟩ := p
 by_cases n : Nonempty I
 · obtain ⟨g, c, f, z⟩ := d h e w v
   have t := y.transport_isotopy c
   exact ⟨M, e, j, I, _, _, l, _, _, s, _, f, w, a.target_exterior_simple t, q, t, k, fun _ => z⟩
 have := not_nonempty_iff.mp n
 refine ⟨M, e, j, I, _, _, l, _, _, s, _, h, w, v, q, y, k, fun _ => ?_⟩
 unfold SimplyConnectedExterior
 have : CommonExterior l r=coreExterior l := by simp [CommonExterior,coreExterior,cores]
 rwa [this]

lemma SimplePresentation.nonempty_homeomorph_sphere [Nonempty Y] (w : WhitneyReduction)
   (a : SphereCobordism u) (p : SimplePresentation u) :
   Nonempty (Y ≃ₜ Sphere 5) := by
 obtain ⟨M, e, _, I, _, _, l, r, D, s, t, h, _, _, ⟨_, _, b, _⟩, ⟨_, _, d, _⟩, _, f⟩ := p
 obtain ⟨_, n⟩ := a.source_diffeo
 suffices v : Nonempty (X ≃ₜ Y) from v.map fun j => (n.homeomorph.trans j).symm
 by_cases k : Nonempty I
 · obtain ⟨_, _, _, z⟩ := w h e (f trivial) (b.exists_orientation h.dim n) (b.exterior_chart n)
   exact ⟨(z.cancels_top b d).choose⟩
 have := not_nonempty_iff.mp k
 obtain ⟨v, _⟩ := b.diffeo_of_empty
 obtain ⟨w, _⟩ := d.diffeo_of_empty
 exact ⟨v.symm.trans w⟩

lemma sphereRecognition_of_reductions (m : HandleSlideExistence) (d : FingerReduction)
    (w : WhitneyReduction) :
    SphereRecognition := by
 intro _ _ _ _ _ _ _ _ _ _ a
 exact SimplePresentation.nonempty_homeomorph_sphere w a (simplePresentation_of_finger d a
     (transversePresentation_of_slides m a))

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

def complexPlaneEquiv : RealPlane ≃L[ℝ] Euclidean 2 :=
 Classical.choice <| FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [RealPlane])

def sphereParam := (sphereSplit 2).invStereo ∘ complexPlaneEquiv

def planeCoord := complexPlaneEquiv.symm ∘ (sphereSplit 2).stereo

lemma sphereParam_zero : sphereParam 0 = north := by simp [sphereParam, north]

lemma planeCoord_left : LeftInverse planeCoord sphereParam :=
  fun _=>by simp[sphereParam,planeCoord]

lemma planeCoord_right {x} (h : x ≠ south) : sphereParam (planeCoord x) = x := by
  simp[sphereParam, planeCoord, (sphereSplit 2).invStereo_stereo h]

lemma smoothInverseAt_sphereParam (x : RealPlane) : SmoothInverseAt sphereParam planeCoord x :=
 SmoothInverseAt.compWith
    (show SmoothInverseAt complexPlaneEquiv complexPlaneEquiv.symm x from
    ⟨⟨by fun_prop, by fun_prop, Eventually.of_forall complexPlaneEquiv.symm_apply_apply⟩,
        Eventually.of_forall complexPlaneEquiv.apply_symm_apply⟩)
    (OrthogonalSplit.smoothInverseAt_invStereo ..)

lemma continuous_sphereParam : Continuous sphereParam :=
  continuous_iff_continuousAt.mpr fun _ => (smoothInverseAt_sphereParam _).smoothAt.cont

lemma planeCoord_zero : planeCoord north = 0 := sphereParam_zero ▸ planeCoord_left 0

lemma planeCoord_on {x} (h : x ≠ south) : DifferentialTopology.RegularAt planeCoord x :=
 (planeCoord_right h) ▸ (smoothInverseAt_sphereParam (planeCoord x)).flip.regularAt

lemma tendsto_sphereParam_infty : Tendsto sphereParam (cocompact RealPlane) (𝓝 south) := by
 apply _root_.tendsto_nhds.mpr
 intro s u i
 exact Filter.mem_of_superset (((u.isClosed_compl.isCompact).image_of_continuousOn
  (f := planeCoord)
  (fun x h => (planeCoord_on (x := x) fun e => h (e.symm ▸ i)).smoothAt.cont.continuousWithinAt)).compl_mem_cocompact)
  fun z t => not_not.mp fun l => t ⟨sphereParam z, l, planeCoord_left z⟩

lemma detSign_sphereParam {f : Sphere₂→Sphere₂} {z : RealPlane}
    (t : DifferentialTopology.RegularAt f (sphereParam z)) (w : f (sphereParam z) = north) :
 detSign (ambientDeriv (planeCoord∘f∘sphereParam) z) = degreeSign f (sphereParam z) := by
 let b := Orientation.ofLinearEquiv complexPlaneEquiv
 have h := (smoothInverseAt_sphereParam z).regularAt
 have k : DifferentialTopology.RegularAt planeCoord (f (sphereParam z)) := by rw[w]; exact planeCoord_on north_ne_south
 have i :=
   localSign_compWith b sphereOrientation b (smoothInverseAt_sphereParam 0).regularAt
     ((smoothInverseAt_sphereParam 0).flip.regularAt)
 rw[localSign_congr b b (smoothInverseAt_sphereParam 0).left, localSign_id,
    localSign_constant b sphereOrientation isPreconnected_univ (fun x _ => (smoothInverseAt_sphereParam x).regularAt) (mem_univ 0) (mem_univ z),
    sphereParam_zero] at i
 change detSign (ambientDeriv (planeCoord ∘ f ∘ sphereParam) _) =
   localSign sphereOrientation sphereOrientation f _
 trans localSign b b (planeCoord ∘ f ∘ sphereParam) z
 · exact (localSign_invertible complexPlaneEquiv ((h.compWith t).compWith k)).symm
 rw[localSign_compWith b sphereOrientation b (h.compWith t) k,
     localSign_compWith b sphereOrientation sphereOrientation h t,
    comp_apply, w, mul_right_comm, ←i, one_mul]

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]

variable {I : Type} [Finite I] {l p : SphereFrames I M}
   {d : M→Sphere₂} {i : I} {x : M}{P : Set M}

structure SphereSheets (l p : SphereFrames I M) : Prop where
  dim : HasDimension M 4
  first:FramedAttachment l
  second : FramedAttachment p
  finite_inter : (cores l ∩ cores p).Finite

omit [CompactSpace M] in
lemma TransverseDualPair.sphereSheets [DecidableEq I] {D : I→M→Sphere₂}
    (a : TransverseDualPair l p D) :
    SphereSheets l p := by
 obtain ⟨N, _, _, _, _, _, t⟩ := a.exists_signedPairing
 exact ⟨a.dim, a.left, a.right, (finite_range _).subset t.covers⟩

def exposedCore (l p : SphereFrames I M) (i : I) : Set M := range (coreMap l i) ∩ coreExterior p

omit [CompactSpace M] [Finite I] in
lemma SphereSheets.swap (w : SphereSheets l p) : SphereSheets p l :=
 ⟨w.dim,w.second,w.first,inter_comm _ _ ▸ w.finite_inter⟩

omit [CompactSpace M] [Finite I] in
lemma SphereSheets.isConnected_exposedCore (w : SphereSheets l p) (i : I) :
    IsConnected (exposedCore l p i) := by
 let f := coreMap l i
 let A := f ⁻¹' (cores l∩cores p)
 have e : exposedCore l p i = f '' (univ\A) := by
   ext x
   refine ⟨fun h => ?_, ?_⟩
   · obtain ⟨⟨y, rfl⟩, v⟩ := h
     exact ⟨y, ⟨trivial, fun m => v m.2⟩, rfl⟩
   rintro ⟨y, u, rfl⟩
   exact ⟨mem_range_self _, fun h => u.2 ⟨coreMap_mem l i y, h⟩⟩

 rw[e]
 have a: SmoothDimLE 0 A:=(OAI.Geometry.DifferentialTopology.smoothDimLE_of_countable (w.finite_inter.preimage ((w.first.core_injectiveImmersionOn i).inj.mono (subset_univ _))).countable)
 have := sphere_ne (n := 3) (by decide)
 exact ((a.isPathConnected_diff (hasDimension_sphere 3) (by decide) isOpen_univ
    (fill_sphere (n:=1) (m:=3) (by decide)).isPathConnected.isConnected).image'
    ((w.first.core_injectiveImmersionOn i).cont.mono (subset_univ _))).isConnected

omit [CompactSpace M] in
lemma SphereSheets.isPathConnected_exterior [Nonempty M] (w : SphereSheets l p)
    (a : ExtendsSpheres M 1) :
    IsPathConnected (CommonExterior l p) := by
 simpa [CommonExterior, coreExterior, sdiff_eq] using
  (w.first.smoothDimLE.union w.second.smoothDimLE).isPathConnected_diff w.dim (by decide) isOpen_univ a.isPathConnected.isConnected

omit [CompactSpace M] in
lemma SphereSheets.isOpen_exterior (w : SphereSheets l p) : IsOpen (CommonExterior l p) :=
 w.first.isOpen_coreExterior.inter w.second.isOpen_coreExterior

omit [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] [Finite I] in
lemma exposedCore_union (l p : SphereFrames I M) :
    coreExterior p \ CommonExterior l p = ⋃i, exposedCore l p i := by
 simp only[CommonExterior, coreExterior, exposedCore, ←iUnion_inter, cores]
 grind

omit [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] [Finite I] in
lemma levelToSublevel_offFillings (s : x ∈ exposedCore l p i) :
    x ∈ coreExterior p \ CommonExterior l p :=
 by rw[exposedCore_union]; exact mem_iUnion.mpr ⟨i,s⟩

omit [CompactSpace M] in
lemma SphereSheets.normalCoordinate (w : SphereSheets l p) (h : ThomMap l i d)
    (v : x ∈ exposedCore l p i) :
 NormalCoordinate (CommonExterior l p) (planeCoord ∘ d) x := by
 obtain ⟨⟨y, rfl⟩, j⟩ := v
 obtain ⟨m,n⟩:=h.submersive_on_core w.first y
 have b : d (l i (y, 0)) = north := h.core_eq_north y
 have a:DifferentialTopology.RegularAt planeCoord (d (l i (y,0))):= by rw[b];exact planeCoord_on north_ne_south
 refine ⟨m.compWith a.smoothAt, SurjectiveDeriv.comp m a.smoothAt n a.surjectiveDeriv,
    Eq.trans (congr_arg planeCoord b) planeCoord_zero, ?_⟩
 filter_upwards[w.second.isOpen_coreExterior.mem_nhds j,
   (show ContinuousAt d (coreMap l i y) from m.cont).eventually
      (eventually_ne_nhds (show d (coreMap l i y) ≠ south from
       ne_of_eq_of_ne b north_ne_south)),
    w.first.coversLocally i y univ univ_mem] with z in_p ne h'
 rw [image_univ] at h'
 rw [CommonExterior, mem_inter_iff, and_iff_left in_p, coreExterior, notMem_compl_iff, comp_apply]
 have e : planeCoord (d z) = 0 ↔ d z = north :=
  ⟨fun h => by rw [←planeCoord_right ne, h, sphereParam_zero], fun h => by rw[h, planeCoord_zero]⟩
 rw[e, h.preimage_north]
 exact ⟨h', fun t => mem_iUnion.mpr ⟨i, t⟩⟩

omit [CompactSpace M] in
lemma SphereSheets.exists_normalCoords (w : SphereSheets l p)
  (v : x ∈ coreExterior p \ CommonExterior l p) : ∃μ, NormalCoordinate
    (CommonExterior l p) μ x := by
 rw [exposedCore_union] at v
 obtain ⟨i, h⟩ := mem_iUnion.mp v
 obtain ⟨_,a⟩:=w.first.exists_thomMap i
 exact ⟨_, w.normalCoordinate a h⟩

omit [CompactSpace M] in
lemma SphereSheets.hasNormalPatch (w : SphereSheets l p)
  (v : x ∈ coreExterior p \ CommonExterior l p) : HasNormalPatch (CommonExterior l p) x :=
 let ⟨_, m⟩ := w.exists_normalCoords v
 let ⟨_, _, _, _, u, r⟩ := m.exists_inverseChart (w.dim _)
 ⟨_, u, r.isNormalPatch⟩

omit [CompactSpace M] in
lemma SphereSheets.thinComplement (w : SphereSheets l p) (q : (cores l ∩ P).Finite) :
 ThinComplement (CommonExterior l p) (coreExterior p) (coreExterior p \ P) :=
 ⟨w.isOpen_exterior, w.second.isOpen_coreExterior, inter_subset_right,
     fun _ i _ => w.exists_normalCoords i, 0,
   show SmoothDimLE 0 _ from (OAI.Geometry.DifferentialTopology.smoothDimLE_of_countable q.countable).subset (by simp only [CommonExterior, coreExterior]; grind),
   fun x _=>by rw[w.dim];decide⟩

omit [CompactSpace M] in
lemma SphereSheets.coveredComplement (w : SphereSheets l p) (q : (cores l ∩ P).Finite)
    (p_ : IsClosed P) :
 CoveredComplement (CommonExterior l p) (coreExterior p) (coreExterior p \ P) :=
 .of_wall (w.thinComplement q) (w.second.isOpen_coreExterior.sdiff p_) fun _ i _ => w.hasNormalPatch
   i

variable {X : Type}[TopologicalSpace X] {V : Set X}

lemma killsLoops_iff_fill : KillsLoops V V ↔ ExtendsSpheres ↥V 2 := by
 constructor
 · classical
   intro h; apply KillsLoops.fill
   intro G _ J j f m l
   let k : X→V := Function.extend Subtype.val id (fun _ => f 0)
   have q (x:↥V) : k x.val = x := Subtype.val_injective.extend_apply ..
   have u : ContinuousOn k V := (IsEmbedding.subtypeVal.continuousOn_iff).mpr
     (continuousOn_id.congr fun x s => congr_arg Subtype.val (q ⟨x, s⟩))
   have t := h _ (j.pullback u (mapsTo_univ _ _))
      (m.comp_right continuous_subtype_val.continuousOn (fun a _ => a.prop)) (congr_arg Subtype.val l)
   exact Eq.trans (congr_arg J (funext fun x => (q (f x)).symm)) t
 intro h G _ J j f m l
 exact h.trivialTransport (m.continuous.subtype_mk m.mem) (Subtype.ext l) _
   (j.pullback continuous_subtype_val.continuousOn (fun z _ => z.prop))

variable {G : Type}[Group G] {H : (Time→M)→G}

omit [CompactSpace M] in
lemma SphereSheets.trivialOnLoops (w : SphereSheets l p) (g : ExtendsSpheres ↥(coreExterior p) 2)
   (h : PathCharacter (CommonExterior l p) H)
   (z : ∀i, ∃x ∈ exposedCore l p i, LocallyTrivial (CommonExterior l p) H x) :
     TrivialOnLoops H (CommonExterior l p) := by
 refine trivialOnLoops_of_meridians h (w.thinComplement (P:=∅) (by simp))
   (killsLoops_iff_fill.mpr g) fun x t _ => ?_
 rw[exposedCore_union] at t
 obtain ⟨i, r⟩ := mem_iUnion.mp t
 obtain ⟨y, a, d⟩ := z i

 exact locallyTrivial_along (w.isConnected_exposedCore i).isPreconnected
    (fun _ m => ⟨w.hasNormalPatch (levelToSublevel_offFillings m), (levelToSublevel_offFillings m).2⟩) h a d _ r

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Test the algebraic intersections with a parallel copy of an attaching sphere. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]

variable {I : Type}[Finite I] {l p : SphereFrames I M} {i j : I} {d : M→Sphere₂}

omit [CompactSpace M] in
lemma SphereSheets.push_off_sphere (w : SphereSheets l p) (j : I) :
 ∃g : Sphere₂→M, DifferentialTopology.HomotopicOn (coreMap p j) g univ univ ∧
           MapsTo g univ (coreExterior p) ∧ g south ∈ coreExterior l := by
 have : Nonempty Sphere₂ := ⟨south⟩
 obtain ⟨_, ⟨y, rfl⟩, h⟩ := (w.swap.isConnected_exposedCore j).nonempty
 obtain ⟨e, r, a⟩ := ambientIsotopic_point (fill_sphere (m := 3) (n := 1)
   (by decide)).isPathConnected.isConnected.isPreconnected (U:=univ)
    univ_mem (mem_univ south) (mem_univ y)
 have t : DifferentialTopology.HomotopicOn (coreMap p j) (coreMap p j ∘ e) univ univ :=
    r.homotopicOn.forget.compWith (w.second.core_injectiveImmersionOn j).cont (mapsTo_univ _ _)
 have c : ContinuousAt (fun z => p j (y, z)) 0 :=
   (w.second.regularAt j (y, 0) (by simp)).smoothAt.cont.comp
     (continuousAt_const.prodMk continuousAt_id)
 obtain ⟨b, ⟨h₁, h₂⟩, u⟩ := (((c.eventually
    (w.first.isOpen_coreExterior.mem_nhds h)).and
    (eventually_mem_set.mpr (closedBall_mem_nhds _ zero_lt_one))).filter_mono
       (show (𝓝[≠] (0 : Euclidean 2))≤𝓝 _ from nhdsWithin_le_nhds)|>.and
       self_mem_nhdsWithin).exists
 have u : b ≠ 0 := u
 refine ⟨fun x => p j (e x, b), t.trans ?_,
   fun _ _ => (w.second.mem_coreExterior_iff (z := (_, b)) (mem_closedBall_zero_iff.mp h₂)).mpr u,
   by beta_reduce; rw[a];exact h₁⟩

 let f : ℝ×Sphere₂→AttachingModel 3 2 := fun z => (e z.2, z.1 • b)
 refine ⟨p j ∘ f, (w.second.attachingRegion_injectiveRegularOn j).cont.comp ?_ ?_,
   mapsTo_univ _ _,by intro;simp [f,coreMap],by intro;simp [f],by simp⟩
 · unfold f;fun_prop
 exact fun z h => by
   change ‖z.1 • b‖ ≤ 1
   rw[norm_smul, Real.norm_eq_abs, abs_of_nonneg h.1.1]
   exact (mul_le_of_le_one_left (norm_nonneg _) h.1.2).trans (mem_closedBall_zero_iff.mp h₂)

structure TransverseParallelSphere (l p : SphereFrames I M) (j : I) (q : Sphere₂→M) : Prop where
   homotopicOn : DifferentialTopology.HomotopicOn (coreMap p j) q univ univ
   smoothAt : ∀x, SmoothAt q x
   avoids_south : q south ∈ coreExterior l
   subset : ∀x, q x ∈ coreExterior p
   transverse : ∀x i y, q x = coreMap l i y→TransverseAt q (coreMap l i) x y

omit [CompactSpace M] in
lemma SphereSheets.exists_transverseParallelSphere (w : SphereSheets l p) (j : I) :
    ∃q, TransverseParallelSphere l p j q := by
 obtain ⟨g, a, b, r⟩ := w.push_off_sphere j
 let f(i : I) : Sphere₂→M := coreMap l i
 let s := testMap ∘ f
 obtain ⟨q, m, n, t⟩ := ((frequently_generalPosition isCompact_univ (countable_range s)
    a.swap.cont).and_eventually
    ((compactOpenNhds_rel isCompact_univ a.swap.cont w.second.isOpen_coreExterior b).and
    (compactOpenNhds_open isCompact_singleton (subset_univ _) w.first.isOpen_coreExterior
      (mapsTo_singleton.mpr r)))).exists
 have h : Continuous q := continuous_iff_continuousAt.mpr fun x => (m.smoothAt x trivial).cont
 have v := n h.continuousOn ∅ (by simp)
 refine ⟨q, a.trans (v.weaken Subset.rfl (subset_univ _) Subset.rfl),
      fun x => m.smoothAt x trivial, t (mem_singleton _), fun _ => v.swap.maps trivial,
      fun x i y => m.transverse_test x trivial nofun _ (mem_range_self i) y
        (w.first.core_smoothAt i y) ?_⟩
 change localDim x+localDim y ≤ _
 rw[hasDimension_sphere 3 x, w.dim, hasDimension_sphere 3 y]

structure ParallelSphere (l p : SphereFrames I M) (i : I) (q : Sphere₂→M) (d : M→Sphere₂)
    (Z : Finset RealPlane) :
    Prop where
 fiber_eq : ∀x, (q ∘ sphereParam) x ∈ exposedCore l p i ↔ x ∈ Z
 regular : ∀x ∈ Z, DifferentialTopology.RegularAt ((planeCoord ∘ d) ∘ q ∘ sphereParam) x
 degree_eq_sum : degree (d ∘ q) =
    ∑ x ∈ Z, (detSign (ambientDeriv ((planeCoord ∘ d) ∘ q ∘ sphereParam) x) : ℤ)

omit [CompactSpace M] [Finite I] in
lemma TransverseParallelSphere.parallelSphere {q : Sphere₂→M} (s : TransverseParallelSphere l p j q)
    (w : SphereSheets l p) (m : ThomMap l i d) : ∃Z, ParallelSphere l p i q d Z := by
 classical
 have e : RegularAtNorth (d ∘ q) :=
  ⟨m.continuous.comp (continuousOn_univ.mp s.homotopicOn.swap.cont),
   fun x v => let ⟨y, t⟩ := (m.preimage_north _).mp v
            m.regularAt w.first (s.transverse _ _ _ t.symm)⟩
 obtain ⟨K, h⟩ := e.regularFiber
 have r {x}(a : x ∈ K) : x ≠ south := fun v => s.avoids_south (mem_iUnion.mpr
   ⟨i, (m.preimage_north _).mp ((h.fiber_eq _).mpr (v ▸ a))⟩)
 have n (z) : z ∈ K.image planeCoord ↔ sphereParam z ∈ K := by
   rw[Finset.mem_image]
   refine ⟨?_, fun u => ⟨_, u, planeCoord_left z⟩⟩
   rintro ⟨x, u, rfl⟩;rwa[planeCoord_right (r u)]
 refine ⟨K.image planeCoord, fun z => ?_, fun z t => ?_, ?_⟩
 · exact ((and_iff_left (s.subset _)).trans
      (((m.preimage_north _).symm.trans (h.fiber_eq _)))).trans (n _).symm

 · have u : sphereParam z ∈ K := (n _).mp t
   exact ((smoothInverseAt_sphereParam z).regularAt.compWith (h.regular _ u)).compWith
      (planeCoord_on (ne_of_eq_of_ne ((h.fiber_eq _).mpr u) north_ne_south))
 rw[Finset.sum_image (show InjOn planeCoord ↑K from
     (show LeftInvOn sphereParam planeCoord ↑K from fun _ t => planeCoord_right (r t)).injOn),
      h.degree_eq_sum]
 refine Finset.sum_congr rfl fun x a => ?_
 have b:sphereParam (planeCoord x)∈K:=by rwa[planeCoord_right (r a)]
 rw [show (planeCoord ∘ d) ∘ q ∘ sphereParam = planeCoord∘(d∘q)∘sphereParam from rfl,
     detSign_sphereParam (h.regular _ b) ((h.fiber_eq _).mpr b),
     planeCoord_right (r a)]

end

end OAI.Geometry.DifferentialTopology.Surgery
