import OAI.Geometry.DifferentialTopology.Surgery.SurgeryCorrespondence

/-!
Split and reorder framed surgery traces by index. An ordered five-dimensional trace factors into the
six possible handle indices.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]

variable {I : Type} [Finite I] {k h : I → ℕ} {U : Set X}
 {f : AttachingMaps k h X} {g : AttachingMaps k h Y} {c d : X → Y}

omit [TopologicalSpace X] [SmoothRetract X] [Finite I] in
lemma cores_subset_attachingImage (f : AttachingMaps k h X) : cores f ⊆ range (attachingMap f) := by
  rw [cores, iUnion_subset_iff]
  intro i
  rintro _ ⟨y, rfl⟩
  exact ⟨(⟨i, y, 0⟩ : AttachingFaces k h), rfl⟩

omit [TopologicalSpace X] [SmoothRetract X] [Finite I] in
lemma carry_cores (b : FramedAttachment g)
    (e : ∀ x, d (attachingMap f x) = attachingMap g x) :
    BijOn d (cores f) (cores g) := by
  have a (i x) : d (coreMap f i x) = coreMap g i x := e ⟨i, x, 0⟩
  refine ⟨?_, (show InjOn d (range (attachingMap f)) from ?_).mono (cores_subset_attachingImage _),
      ?_⟩
  · intro x t; obtain ⟨i, y, rfl⟩ := mem_iUnion.mp t
    rw [a]; exact coreMap_mem g _ _
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ v
    rw [e, e] at v
    rw [b.inj v]
  intro x t; obtain ⟨i, y, rfl⟩ := mem_iUnion.mp t
  exact ⟨_, coreMap_mem f i y, a i y⟩

lemma extend_across_cores (a : FramedAttachment f) (b : FramedAttachment g)
    (m : range (attachingMap f) ⊆ U)
    (w : InjectiveRegularOn c (U ∩ coreExterior f))
    (n : MapsTo c (U ∩ coreExterior f) (coreExterior g))
    (e : ∀ x, attachingMap f x ∈ coreExterior f → c (attachingMap f x) = attachingMap g x) :
    ∃ d : X → Y, (∀ x, d (attachingMap f x) = attachingMap g x) ∧ EqOn d c (coreExterior f) ∧
      InjectiveRegularOn d U ∧ d '' U = (c '' (U ∩ coreExterior f)) ∪ cores g := by
  have t (x : X) : ∃ y, (∀ z, attachingMap f z = x → y = attachingMap g z) ∧
      (x ∈ coreExterior f → y = c x) := by
    by_cases u : x ∈ coreExterior f
    · refine ⟨c x, ?_, fun _ => rfl⟩
      rintro z rfl; exact e z u
    obtain ⟨z, rfl⟩ := cores_subset_attachingImage f (not_not.mp u)
    exact ⟨_, fun v d => congr_arg (attachingMap g) (a.inj d.symm), fun p => (u p).elim⟩
  choose d v r using t
  have p (x) : d (attachingMap f x) = attachingMap g x := v _ x rfl
  have q := carry_cores b p
  refine ⟨d, p, fun _ => r _, ⟨?_, ?_⟩, ?_⟩
  · intro x m0
    by_cases s : x ∈ coreExterior f
    · exact (w.regularAt _ ⟨m0, s⟩).congr
        ((a.isOpen_coreExterior.eventually_mem s).mono r)
    obtain ⟨i, y, rfl⟩ := mem_iUnion.mp (not_not.mp s)
    have b0 : ‖(0 : Euclidean (h i))‖ ≤ 1 := by simp
    exact ((b.regularAt i (y, 0) b0).congr (f' := d ∘ f i)
      (((continuous_norm.comp continuous_snd).continuousAt.eventually
         (gt_mem_nhds (by simp))).mono
        fun z h => p (indexedFace f i z h.le))).of_comp (a.regularAt _ _ b0)
  · have l (x) (h : x ∈ U) (w : x ∈ coreExterior f) : d x ∈ coreExterior g :=
      by rw [r x w];exact n ⟨h,w⟩
    intro x hx y hy e
    by_cases z : x ∈ cores f <;> by_cases j : y ∈ cores f
    · exact q.injOn z j e
    · exact (l y hy j (e ▸ q.mapsTo z)).elim
    · exact (l x hx z (e.symm ▸ q.mapsTo j)).elim
    rw [r x z, r y j] at e
    exact w.inj ⟨hx, z⟩ ⟨hy, j⟩ e
  · conv_lhs =>
      rw [show U = U ∩ coreExterior f ∪ cores f from by
        have k := (cores_subset_attachingImage f).trans m
        unfold coreExterior
        exact Set.ext fun x => ⟨fun w => (em _).elim Or.inr (fun e => Or.inl ⟨w, e⟩),
          fun w => w.elim And.left (k ·)⟩]
    rw [image_union, image_congr (show EqOn d c (U ∩ coreExterior f) from fun _ h => r _ h.2),
        q.image_eq]

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
 [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z]
variable {I J : Type} [Finite I] [Finite J] {k h : I → ℕ} {s t : J → ℕ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}
  {z : AttachingMaps s t X} {j : AttachingMaps s t Y}

  {o : AttachingMaps h k Z} {l : AttachingMaps t s Z} {d : Y → Z}
variable {m : X → Z} {a : FramedSurgery f g c} [Nonempty X]

lemma FramedSurgery.compose_split (n : FramedSurgery (sumAttachments f z) (sumAttachments o l) m)
    (u : CarriedAttachment a z j) :
    ∃ d, ∃ b : FramedSurgery j l d, CarriedAttachment b g o ∧
      EqOn (d ∘ c) m (coreExterior (sumAttachments f z)) ∧ n.trace = a.trace •• b.trace := by
  obtain ⟨e, w, v, r⟩ := a.swap
  have d := u.swap w v
  have s0 : e '' (coreExterior j ∩ coreExterior g) = coreExterior (sumAttachments f z) :=
    by rw [inter_comm,d.bijOn_exteriors.image_eq,coreExterior_sumAttachments]
  have p := (w.regular.mono inter_subset_right).compWith n.regular
     (show MapsTo e (coreExterior j ∩ coreExterior g) (coreExterior (sumAttachments f z)) from
       mapsTo_iff_image_subset.mpr s0.subset)
  have s1 : (m ∘ e) '' (coreExterior j ∩ coreExterior g) = coreExterior l ∩ coreExterior o := by
    rw [image_comp, s0, n.exterior_image, coreExterior_sumAttachments, inter_comm]
  obtain ⟨i, k, m0⟩ := FramedAttachment.sumAttachments_iff.mp n.target
  have d0 (x) (t : attachingMap g x ∈ coreExterior g) :
       (m ∘ e) (attachingMap g x) = attachingMap o x := by
    obtain ⟨x, y⟩ := x
    have v := (w.source.mem_coreExterior_iff (toAttachingModel_attachingRegion y)).mp t
    obtain ⟨z, r⟩ := FramedSurgery.exists_radial_coords v
    have q := And.intro (norm_pos_iff.mpr v) (toAttachingModel_attachingRegion y)
    change m (e (g x (toAttachingModel y))) = o x (toAttachingModel y)
    rw [r, w.swaps_radii _ _ _ q]
    exact n.swaps_radii (.inl x) _ _ q
  obtain ⟨b, q, s, l', k'⟩ :=
    extend_across_cores w.source i (show range (attachingMap g) ⊆ coreExterior j from
      range_subset_iff.mpr d.disjoint_source.symm.mem_coreExterior) p
        (mapsTo_iff_image_subset.mpr (s1.subset.trans inter_subset_right)) d0
  have t : EqOn (b ∘ c) m (coreExterior (sumAttachments f z)) := by
    rw [coreExterior_sumAttachments]
    rintro x ⟨h, -⟩
    rw [comp_apply, s (a.maps h), comp_apply, v h]
  have nib : FramedSurgery j l b := by
    refine ⟨u.target, k, l', ?_, ?_⟩
    · rw [k', s1]
      ext x
      exact ⟨fun h => h.elim And.left (fun m => by
                obtain ⟨z, rfl⟩ := cores_subset_attachingImage o m
                exact m0.symm.mem_coreExterior z),
        fun h => (em _).elim Or.inr (fun p => Or.inl ⟨h, p⟩)⟩
    intro i x y r f0
    rw [s (show j i (radialArc x y r) ∈ _ from d.disjoint_source.mem_coreExterior
          (indexedFace j i _ (radial_mem_attachingRegion x y f0))), comp_apply,
        d.agrees_on_core (radial_mem_attachingRegion x y f0)]
    exact n.swaps_radii (.inr i) _ _ f0
  have v' : CarriedAttachment nib g o := ⟨w.source, i, d.disjoint_source.symm, m0.symm, q⟩
  exact ⟨b, nib, v', t, CarriedAttachment.trace_eq_comp n u v'
      (t.mono (closedExterior_subset_coreExterior _))⟩

lemma FramedSurgery.split_first_given
    (n : FramedSurgery (sumAttachments f z) (sumAttachments o l) m) (a : FramedSurgery f g c) :
    ∃ j, ∃ d, ∃ b : FramedSurgery j l d,
      CarriedAttachment a z j ∧ CarriedAttachment b g o ∧ n.trace = a.trace •• b.trace := by
  obtain ⟨-, p, q⟩ := FramedAttachment.sumAttachments_iff.mp n.source
  have u := a.carries_disjoint p q
  obtain ⟨d, b, v, -, e⟩ := compose_split n u
  exact ⟨_, d, b, u, v, e⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
variable {I J : Type} [Finite I] [Finite J] {k h : I → ℕ} {s t : J → ℕ}
  {f : AttachingMaps k h X}
  {z : AttachingMaps s t X}

omit [CompactSpace X] [Finite I] in
lemma FramedAttachment.core_smoothAt (a : FramedAttachment f) (i x) :
    SmoothAt (coreMap f i) x :=
  ((SmoothAt.id x).mk (.away _ 0)).compWith (a.regularAt i _ (by simp)).smoothAt

/-- Transversality to the cores of a second family. -/
lemma FramedAttachment.exists_transverse_isotopy (a : FramedAttachment f) (b : FramedAttachment z) :
    ∃ᶠ g in compactOpenNhds (univ : Set X) id,
      ∃ e : X ≃ₜ X, ⇑e = g ∧ AmbientIsotopic e univ ∧
        ∀ i j x y, localDim x + localDim y ≤ localDim (coreMap z j y) →
         e (coreMap f i x) = coreMap z j y →
         TransverseAt (⇑e ∘ coreMap f i) (coreMap z j) x y := by
  let A (i) := testMap (coreMap f i)
  let B (j) := testMap (coreMap z j)
  refine (exists_transverse_ambientIsotopy (K := (univ : Set X)) isCompact_univ (U := univ) univ_mem
      (Set.countable_range A) (Set.countable_range B)).mono ?_
  rintro _ ⟨e, rfl, d, w⟩
  refine ⟨_, rfl, d, fun i j x y => ?_⟩
  exact w _ (mem_range_self i) _ (mem_range_self j) x y
    (a.core_smoothAt i x) (b.core_smoothAt j y) trivial

lemma FramedAttachment.displace_cores (a : FramedAttachment f) (b : FramedAttachment z) {n}
    (u : HasDimension X n) (p : ∀ i j, k i + s j ≤ n+1) :
    ∃ᶠ g in compactOpenNhds (univ : Set X) id,
      ∃ e : X ≃ₜ X, ⇑e = g ∧ AmbientIsotopic e univ ∧ Disjoint (cores (castAttachingMaps e f))
        (cores z) := by
  refine (a.exists_transverse_isotopy b).mono ?_
  rintro _ ⟨e, rfl, d, w⟩
  refine ⟨_, rfl, d, disjoint_left.mpr ?_⟩
  intro r h l
  obtain ⟨i, x, rfl⟩ := mem_iUnion.mp h
  obtain ⟨j, y, r⟩ := mem_iUnion.mp l
  have a := localDim_unitSphere x
  have b := localDim_unitSphere y
  simp only [euclidean_rank] at a b
  specialize p i j
  have c := (w i j x y (by rw [u]; omega) r.symm).localDim_le
  rw [u] at c
  omega

omit [CompactSpace X] in
lemma FramedAttachment.eventually_image_subset (a : FramedAttachment f) {U} (w : U ∈ 𝓝ˢ (cores f)) :
    ∀ᶠ r in 𝓝 (0 : ℝ), range (attachingMap (resized r f)) ⊆ U := by
  have d : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i z, attachingMap (resized r f) ⟨i, z⟩ ∈ U := by
    rw [eventually_all]
    intro i
    suffices v :
        ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ attachingRegion (k i) (h i), f i (scaleNormal r x) ∈ U from
      v.mono fun _ h z => h _ (toAttachingModel_attachingRegion z)
    apply (OAI.Topology.Compactness.eventually_forall_of_prod_nhds (compact_attachingRegion _ _))
    intro z _
    exact (((smooth_scaleNormal 0).compWith (g := f i)
        (a.regularAt i (scaleNormal 0 z) (by simp [scaleNormal])).smoothAt).cont.tendsto) (show U ∈ 𝓝 (f i (scaleNormal 0 z)) from by
      simp only [scaleNormal, zero_smul]
      exact nhds_le_nhdsSet (coreMap_mem f i z.1) w)
  exact d.mono fun _ v => range_subset_iff.mpr fun z => v _ _

omit [CompactSpace X] in
lemma FramedAttachment.eventually_separated (a : FramedAttachment f) (b : FramedAttachment z)
    (v : Disjoint (cores f) (cores z)) :
    ∀ᶠ r in 𝓝 (0 : ℝ), DisjointAttachments (resized r f) (resized r z) := by
  obtain ⟨U, V, s, t, m, n, d⟩ :=
    normal_separation a.isCompact_cores.isClosed b.isCompact_cores.isClosed v
  filter_upwards [a.eventually_image_subset (s.mem_nhdsSet.mpr m), b.eventually_image_subset
      (t.mem_nhdsSet.mpr n)]
    with r p q x y e
  exact disjoint_left.mp d (p ⟨x, e⟩) (q ⟨y, rfl⟩)

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
 [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z]
variable {I J : Type} [Finite I] [Finite J]
    {k h : I → ℕ} {k' h' : J → ℕ}
    {u : CospanClass X Y} {v : CospanClass Y Z} {w : CospanClass X Z}

def SurgeryTrace (k h : I → ℕ) (u : CospanClass X Y) : Prop :=
  ∃ f g c, ∃ a : FramedSurgery f g c (k := k) (h := h), u = a.trace.withCylinder

omit [CompactSpace Y] in
lemma FramedSurgery.surgeryTrace {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c}
    (a : FramedSurgery f g c) :
    SurgeryTrace k h a.trace.withCylinder := ⟨f, g, c, a, rfl⟩

omit [CompactSpace Y] in
lemma SurgeryTrace.idem (p : SurgeryTrace k h u) : u.withCylinder = u := by
  obtain ⟨_, _, _, a, rfl⟩ := p
  simp [CospanClass.withCylinder, ← cospanClass_assoc]

lemma SurgeryTrace.rev [Nonempty X] (p : SurgeryTrace k h u) : SurgeryTrace h k u.reverse := by
  obtain ⟨f, g, c, a, rfl⟩ := p
  obtain ⟨_, b, e, -⟩ := a.rev
  rw [a.cylinderCommutes.withCylinder_reverse, ← e]
  exact b.surgeryTrace

lemma SurgeryTrace.reindex (p : SurgeryTrace k h u) (d : J ≃ I) :
    SurgeryTrace (k ∘ d) (h ∘ d) u := by
  obtain ⟨_, _, _, n, rfl⟩ := p
  rw [← n.reindex_trace d]
  exact (n.reindex d).surgeryTrace

omit [CompactSpace Y] in
lemma SurgeryTrace.preserves_dimension (n) (p : SurgeryTrace k h u) (a : HasDimension X n)
    (d : ∀ i, k i + h i = n+1) : HasDimension Y n := by
  obtain ⟨_, _, _, b, -⟩ := p
  exact b.preserves_dimension a d

omit [SmoothRetract Z] [CompactSpace Z] in
lemma graphClass_comp_cylinder (e : X ≃ₜ Y) (v : CospanClass Y Z) :
    graphClass e •• v.withCylinder = (graphClass e •• v).withCylinder := by
  unfold CospanClass.withCylinder
  rw [← cospanClass_assoc, ← cospanClass_assoc, cyl_graphClass]

lemma SurgeryTrace.right {e : Y ≃ₜ Z} (p : SurgeryTrace k h u) (a : IsDiffeomorphism ⇑e) :
    SurgeryTrace k h (u •• graphClass e) := by
  obtain ⟨_, _, _, b, rfl⟩ := p
  convert (b.cast (e := .refl X) (.id X) a).surgeryTrace using 1
  rw [b.cast_trace (e := .refl X) (.id _) a]
  simp [CospanClass.withCylinder, cospanClass_assoc]

lemma SurgeryTrace.left {e : X ≃ₜ Y} (p : SurgeryTrace k h v) (a : IsDiffeomorphism ⇑e) :
    SurgeryTrace k h (graphClass e •• v) := by
  obtain ⟨_, _, _, b, rfl⟩ := p
  convert (b.cast a.symm (d := .refl Z) (.id Z)).surgeryTrace using 1
  rw [b.cast_trace a.symm (d := .refl Z) (.id _), graphClass_comp_cylinder]
  simp

lemma FramedSurgery.diffeo_of_empty [IsEmpty I] {f : AttachingMaps k h X} {g : AttachingMaps h k Y}
    {c}
    (a : FramedSurgery f g c) : ∃ e : X ≃ₜ Y, ⇑e = c ∧ IsDiffeomorphism c ∧ a.trace =
      graphClass e := by
  have s : coreExterior f = univ := by simp [coreExterior,cores]
  have t : coreExterior g = univ := by simp [coreExterior,cores]
  have b : IsDiffeomorphism c :=
    ⟨fun x => a.regular.regularAt _ (by rw [s];trivial), bijOn_univ.mp (by simpa [s, t] using a.bij)⟩
  refine ⟨b.homeomorph, rfl, b, ?_⟩
  obtain ⟨W, x, y, z, v, w, p, h'⟩ := a.gluing_trace
  have d : Surjective y := fun l =>
    (w.cover l).resolve_right fun ⟨i, _⟩ => isEmptyElim i.1
  obtain ⟨l, rfl⟩ := w.left_inj.exists_homeomorph d
  rw [← h']
  exact classOf_eq_iff.mpr ⟨l, fun u => ((p u _).mpr
    ⟨by simp [closedExterior],rfl⟩).symm,fun _ => rfl⟩ |>.symm

lemma SurgeryTrace.of_diffeomorphism [IsEmpty I] (k h : I → ℕ)
    {e : X ≃ₜ Y} (p : IsDiffeomorphism ⇑e) :
    SurgeryTrace k h (graphClass e).withCylinder := by
  let f : AttachingMaps k h X := fun i => isEmptyElim i
  let g : AttachingMaps h k Y := fun i => isEmptyElim i
  have s : coreExterior f = univ := by simp [coreExterior,cores]
  have t : coreExterior g = univ := by simp [coreExterior,cores]
  have d : FramedSurgery f g (⇑e) :=
    ⟨⟨fun i => isEmptyElim i, fun {i} => isEmptyElim i.1⟩,
     ⟨fun i => isEmptyElim i, fun {i} => isEmptyElim i.1⟩, p.injectiveRegularOn _,
     by rw [s,t,image_univ,e.surjective.range_eq],
     fun i => isEmptyElim i⟩
  obtain ⟨w, q, -, v⟩ := d.diffeo_of_empty
  obtain rfl := DFunLike.coe_injective q
  rw [← v]
  exact d.surgeryTrace

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
 [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z]
variable {I J : Type} [Finite I] [Finite J]
    {k h : I → ℕ} {k' h' : J → ℕ}
    {u : CospanClass X Y} {v : CospanClass Y Z} {w : CospanClass X Z}

structure CompactManifold where
  space : Type
  [topology : TopologicalSpace space]
  [smoothRetract : @SmoothRetract space topology]
  [compact : @CompactSpace space topology]
  [nonempty : Nonempty space]

attribute [instance] CompactManifold.topology CompactManifold.smoothRetract CompactManifold.compact
  CompactManifold.nonempty
instance : CoeSort CompactManifold Type := ⟨CompactManifold.space⟩

abbrev toCompactManifold (X : Type) [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
    [Nonempty X] :
    CompactManifold := ⟨X⟩

variable [Nonempty X]

lemma FramedAttachment.exists_manifold_surgery {f : AttachingMaps k h X} (a : FramedAttachment f)
    (p : ∀ i, 0 < h i) :
    ∃ Y : CompactManifold, ∃ g : AttachingMaps h k Y, ∃ c, FramedSurgery f g c := by
  obtain ⟨W, o, _, _, _, g, c, n⟩ := a.exists_surgery (a.exterior_nonempty p)
  exact ⟨toCompactManifold W, g, c, n⟩

omit [Nonempty X] in
lemma SurgeryTrace.comm (p : SurgeryTrace (k ✣ k') (h ✣ h') u) :
    SurgeryTrace (k' ✣ k) (h' ✣ h) u := by
  have v := p.reindex (Equiv.sumComm J I)
  rwa [show (k ✣ k') ∘ _ = (k' ✣ k) from funext (Sum.rec (fun _ => rfl) (fun _ => rfl)),
    show (h ✣ h') ∘ _ = (h' ✣ h) from funext (Sum.rec (fun _ => rfl) (fun _ => rfl))] at v

def leftAttachingMaps (f : AttachingMaps (k ✣ k') (h ✣ h') X) : AttachingMaps k h X :=
  fun i => f (.inl i)

def rightAttachingMaps (f : AttachingMaps (k ✣ k') (h ✣ h') X) : AttachingMaps k' h' X :=
  fun i => f (.inr i)

omit [Finite I] [Finite J] [Nonempty X] [SmoothRetract X] [TopologicalSpace X] [CompactSpace X] in
lemma sum_eq_split (f : AttachingMaps (k ✣ k') (h ✣ h') X) :
    f = sumAttachments (leftAttachingMaps f) (rightAttachingMaps f) := funext (by rintro (_|_) <;> rfl)

lemma FramedSurgery.split_first
    {f : AttachingMaps k h X} {z : AttachingMaps k' h' X} {g : AttachingMaps h k Z}
    {l : AttachingMaps h' k' Z} {m : X → Z}
    (a : FramedSurgery (sumAttachments f z) (sumAttachments g l) m) (p : ∀ i, 0 < h i) :
    ∃ (Y : CompactManifold), ∃ i : AttachingMaps h k Y, ∃ c, ∃ u : FramedSurgery f i c,
     ∃ v d, ∃ w : FramedSurgery v l d, CarriedAttachment u z v ∧ CarriedAttachment w i g ∧ a.trace =
       u.trace •• w.trace := by
  obtain ⟨Y, i, c, u⟩ :=
    ((FramedAttachment.sumAttachments_iff.mp a.source).1).exists_manifold_surgery p
  exact ⟨Y, i, c, u, a.split_first_given u⟩

lemma SurgeryTrace.split_indices (a : SurgeryTrace (k ✣ k') (h ✣ h') u) (p : ∀ i, 0 < h i) :
    ∃ (W : CompactManifold) (v : CospanClass X W) (s : CospanClass W Y), SurgeryTrace k h v ∧
      SurgeryTrace k' h' s ∧ u = v •• s := by
  obtain ⟨f, g, m, b, rfl⟩ := a
  have a := sum_eq_split f
  have b0 := sum_eq_split g

  generalize leftAttachingMaps f = i, rightAttachingMaps f = j at a
  generalize leftAttachingMaps g = z, rightAttachingMaps g = q at b0
  subst f g
  obtain ⟨W, n, c, r, v, d, w, -, -, e⟩ := b.split_first p
  exact ⟨_, _, _, r.surgeryTrace, w.surgeryTrace, (congr_arg CospanClass.withCylinder e).trans
      (r.cylinderCommutes.withCylinder_comp _)⟩

omit [Nonempty X] [Finite I] [Finite J] [TopologicalSpace X] [SmoothRetract X]
     [CompactSpace X] [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
     [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z] in
lemma exists_pos_of_eventually {p : ℝ → Prop} (a : ∀ᶠ t in 𝓝 (0 : ℝ), p t) :
    ∃ t ∈ Ioc (0 : ℝ) 1, p t :=
  Filter.Eventually.exists (inter_mem (Ioc_mem_nhdsGT zero_lt_one)
    (a.filter_mono nhdsWithin_le_nhds))

lemma SurgeryTrace.sum_indices {n} (e : HasDimension Y n) (p : ∀ i j, h i + k' j ≤ n+1)
    [Nonempty Y] (a : SurgeryTrace k h u) (b : SurgeryTrace k' h' v) :
    SurgeryTrace (k ✣ k') (h ✣ h') (u •• v) := by
  obtain ⟨f, g, c, d, rfl⟩ := a
  obtain ⟨j, l, m, q, rfl⟩ := b
  obtain ⟨_, o, -, s, t⟩ := (q.source.displace_cores d.target e (fun _ _ => by rw [add_comm]; exact p ..)).exists
  have r := q.cast s.isDiffeomorphism (d := .refl Z) (.id _)
  obtain ⟨w, i, k⟩ := exists_pos_of_eventually (d.target.eventually_separated r.source t.symm)
  obtain ⟨_, _, z, -, -, a⟩ := (d.resize i).compose_disjoint (r.resize i) k
  have g := z.surgeryTrace
  rw [a, (d.resize i).cylinderCommutes.withCylinder_comp, (d.trace_resized i),
    (r.trace_resized i), q.cast_trace s.isDiffeomorphism (d := .refl Z) (.id _), q.cylinderCommutes.w_ambientIsotopic s.symm (AmbientIsotopic.refl univ)] at g
  exact g

lemma SurgeryTrace.flip {n} (e : HasDimension Y n) (p : ∀ i j, h i + k' j ≤ n+1) (d : ∀ j, 0 < h' j)
    [Nonempty Y] (a : SurgeryTrace k h u) (b : SurgeryTrace k' h' v) :
    ∃ (W : CompactManifold) (q : CospanClass X W) (r : CospanClass W Z), SurgeryTrace k' h' q ∧
      SurgeryTrace k h r ∧
      u •• v = q •• r :=
  (a.sum_indices e p b).comm.split_indices d

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
 [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z]
variable {u : CospanClass X Y} {v : CospanClass Y Z} {w : CospanClass X Z} {n m : ℕ} {I J : Type}
  [Finite I] [Finite J]

abbrev constantIndex (I : Type) (n : ℕ) : I → ℕ := fun _ => n

abbrev dualIndex := fun n : ℕ => 5-n

abbrev IndexedTrace (I) [Finite I] (n : ℕ) (u : CospanClass X Y) :=
  SurgeryTrace (constantIndex I n) (constantIndex I (dualIndex n)) u

def IndexTrace (n : ℕ) (u : CospanClass X Y) : Prop :=
  ∃ (I : Type) (_ : Finite I), IndexedTrace I n u

omit [CompactSpace Y] in
lemma IndexTrace.mk (b : IndexedTrace I n u) : IndexTrace n u := ⟨I, inferInstance, b⟩

lemma IndexedTrace.rev [Nonempty X] (b : IndexedTrace I n u) (h : n ≤ 5) :
    IndexedTrace I (dualIndex n) u.reverse := by
  unfold IndexedTrace
  rw [show dualIndex (dualIndex n) = n by unfold dualIndex;omega]
  exact SurgeryTrace.rev b

lemma IndexTrace.rev [Nonempty X] (b : IndexTrace n u) (h : n ≤ 5) :
    IndexTrace (dualIndex n) u.reverse := by
  obtain ⟨_, _, w⟩ := b
  exact IndexTrace.mk (w.rev h)

lemma IndexTrace.of_diffeomorphism {e : X ≃ₜ Y} (a : IsDiffeomorphism ⇑e) (n) :
    IndexTrace n (graphClass e).withCylinder :=
  IndexTrace.mk (I := Empty) (SurgeryTrace.of_diffeomorphism _ _ a)

lemma IndexTrace.cylinder (n : ℕ) (X : Type)
    [TopologicalSpace X] [SmoothRetract X] [CompactSpace X] :
    IndexTrace n (cyl X) := by
  simpa [CospanClass.withCylinder] using IndexTrace.of_diffeomorphism (e := .refl X)
    (IsDiffeomorphism.id X) n

omit [CompactSpace Y] in
lemma IndexTrace.idem (b : IndexTrace n u) : u.withCylinder = u := by
  obtain ⟨_, _, p⟩ := b
  exact SurgeryTrace.idem p

lemma IndexTrace.left {e : X ≃ₜ Y} (b : IndexTrace n v) (a : IsDiffeomorphism ⇑e) :
    IndexTrace n (graphClass e •• v) := by
  obtain ⟨_, _, w⟩ := b; exact IndexTrace.mk (SurgeryTrace.left w a)

omit [CompactSpace Y] in
lemma IndexTrace.preserves_dimension (b : IndexTrace n u) (h : n ≤ 5) (e : HasDimension X 4) :
    HasDimension Y 4 := by
  obtain ⟨_, _, p⟩ := b
  exact p.preserves_dimension _ e (fun _ => show n+dualIndex n = 5 from by unfold dualIndex;omega)

variable [Nonempty X] [Nonempty Y]

lemma constantIndex_sum (I J : Type) (n : ℕ) :
    constantIndex I n ✣ constantIndex J n = constantIndex (I ⊕ J) n := funext (by rintro (_|_) <;> rfl)

lemma IndexedTrace.mul (a : IndexedTrace I n u) (b : IndexedTrace J n v) (e : HasDimension Y 4)
    (m : n ≤ 5) :
    IndexedTrace (I ⊕ J) n (u •• v) := by
  have p := a.sum_indices e
    (fun _ _ => show dualIndex n+n ≤ 5 from by unfold dualIndex;omega) b
  rw [constantIndex_sum, constantIndex_sum] at p
  exact p

lemma IndexTrace.mul (a : IndexTrace n u) (b : IndexTrace n v) (e : HasDimension Y 4) (m : n ≤ 5) :
    IndexTrace n (u •• v) := by
  obtain ⟨_, _, p⟩ := a; obtain ⟨_, _, q⟩ := b
  exact IndexTrace.mk (p.mul q e m)

lemma IndexTrace.flip (a : IndexTrace n u) (b : IndexTrace m v) (e : HasDimension Y 4) (p : m < n)
    (q : n ≤ 5) :
    ∃ (W : CompactManifold) (r : CospanClass X W) (s : CospanClass W Z), IndexTrace m r ∧
      IndexTrace n s ∧ u •• v = r •• s := by
  obtain ⟨_, _, a⟩ := a
  obtain ⟨_, _, b⟩ := b
  obtain ⟨_, _, _, w, d, t⟩ := a.flip e
    (fun _ _ => show dualIndex n + m ≤ 5 from by unfold dualIndex; omega)
    (fun _ => show 0 < dualIndex m from by unfold dualIndex; omega) b
  exact ⟨_, _, _, IndexTrace.mk w, IndexTrace.mk d, t⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
 [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z]
variable {u : CospanClass X Y} {v : CospanClass Y Z} {w : CospanClass X Z} {n m : ℕ}

def OrderedTraces : ℕ → ∀ (X Y : Type) [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
    [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y], CospanClass X Y → Prop
  | 0,_,_,_,_,_,_,_,_,u => IndexTrace 0 u
  | n+1,X,Y,_,_,_,_,_,_,u => ∃ (W : CompactManifold) (v : CospanClass X W) (w : CospanClass W Y),
    OrderedTraces n _ _ v ∧ IndexTrace (n+1) w ∧ u = v •• w

abbrev OrderedThrough (n : ℕ) (u : CospanClass X Y) := OrderedTraces n _ _ u

lemma orderedThrough_zero : OrderedThrough 0 u ↔ IndexTrace 0 u := by
  rw [OrderedThrough, OrderedTraces]

lemma orderedThrough_succ :
    OrderedThrough (n+1) u ↔ ∃ (W : CompactManifold) (v : CospanClass X W) (w : CospanClass W Y),
    OrderedThrough n v ∧ IndexTrace (n+1) w ∧ u = v •• w := by simp [OrderedThrough, OrderedTraces]

lemma OrderedThrough.preserves_dimension (a : OrderedThrough n u) (r : n ≤ 5)
    (e : HasDimension X 4) :
    HasDimension Y 4 := by
  induction n generalizing Y with
  | zero => exact (orderedThrough_zero.mp a).preserves_dimension r e
  | succ n ih =>
    obtain ⟨_, _, _, s, t, _⟩ := orderedThrough_succ.mp a
    exact t.preserves_dimension r (ih s (by omega))

lemma OrderedThrough.start (n) [Nonempty X] : OrderedThrough n (cyl X) := by
  induction n with
  | zero => exact orderedThrough_zero.mpr (IndexTrace.cylinder _ _)
  | succ n ih => exact orderedThrough_succ.mpr ⟨toCompactManifold X,_,_,ih,IndexTrace.cylinder _ X,by simp⟩

lemma OrderedThrough.append [Nonempty X] [Nonempty Y]
    (a : OrderedThrough n u) (b : IndexTrace m v) (p : m ≤ n) (r : n ≤ 5) (e : HasDimension X 4) :
    OrderedThrough n (u •• v) := by
  have l := a.preserves_dimension r e
  induction n generalizing Y Z with
  | zero =>
    obtain rfl : m=0 := by omega
    exact orderedThrough_zero.mpr ((orderedThrough_zero.mp a).mul b l r)
  | succ n ih =>
    obtain ⟨_, _, _, d, t, rfl⟩ := orderedThrough_succ.mp a
    apply orderedThrough_succ.mpr
    obtain rfl|q := p.eq_or_lt
    · exact ⟨_, _, _, d, t.mul b l r, cospanClass_assoc ..⟩
    obtain ⟨_, _, _, m0, n0, i⟩ := t.flip b l q r
    have p' : n ≤ 5 := by omega
    exact ⟨_, _, _, ih d m0 (by omega) p' (d.preserves_dimension p' e), n0, by
        rw [cospanClass_assoc, i, cospanClass_assoc]⟩

lemma OrderedThrough.comp [Nonempty X] [Nonempty Y] (a : OrderedThrough n u)
    (b : OrderedThrough m v) (p : m ≤ n) (r : n ≤ 5) (e : HasDimension X 4) :
    OrderedThrough n (u •• v) := by
  induction m generalizing Z with
  | zero => exact a.append (orderedThrough_zero.mp b) p r e
  | succ m ih =>
    obtain ⟨_, _, _, s, t, rfl⟩ := orderedThrough_succ.mp b
    rw [← cospanClass_assoc]
    exact (ih s (by omega)).append t p r e

abbrev IndexOrdered (u : CospanClass X Y) := OrderedThrough 5 u

lemma IndexTrace.indexOrdered [Nonempty X] (b : IndexTrace n u) (p : n ≤ 5) (e : HasDimension X 4) :
    IndexOrdered u := by
  rw [← b.idem]
  exact (OrderedThrough.start 5).append b p le_rfl e

lemma IndexOrdered.chain [Nonempty X] [Nonempty Y] (a : IndexOrdered u) (b : IndexOrdered v)
    (e : HasDimension X 4) : IndexOrdered (u •• v) :=
  OrderedThrough.comp a b le_rfl le_rfl e

lemma IndexOrdered.exists_factorization (a : IndexOrdered u) :
    ∃ (A B C D E : CompactManifold) (p : CospanClass X A) (q : CospanClass A B)
      (r : CospanClass B C)
      (s : CospanClass C D) (t : CospanClass D E) (v : CospanClass E Y),
      IndexTrace 0 p ∧ IndexTrace 1 q ∧ IndexTrace 2 r ∧ IndexTrace 3 s ∧ IndexTrace 4 t ∧
        IndexTrace 5 v ∧
        u = p •• q •• r •• s •• t •• v := by
  obtain ⟨_, _, _, x, w5, rfl⟩ := (orderedThrough_succ (n := 4)).mp a
  obtain ⟨_, _, _, y, w4, rfl⟩ := (orderedThrough_succ (n := 3)).mp x
  obtain ⟨_, _, _, z, w3, rfl⟩ := (orderedThrough_succ (n := 2)).mp y
  obtain ⟨_, _, _, k, w2, rfl⟩ := (orderedThrough_succ (n := 1)).mp z
  obtain ⟨_, _, _, m, w1, rfl⟩ := (orderedThrough_succ (n := 0)).mp k
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, orderedThrough_zero.mp m, w1, w2, w3, w4,
      w5, by simp only [cospanClass_assoc]⟩

end

end OAI.Geometry.DifferentialTopology.Surgery
