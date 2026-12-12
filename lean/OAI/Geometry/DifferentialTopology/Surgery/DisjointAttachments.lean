import OAI.Geometry.DifferentialTopology.SphereCharts
import OAI.Geometry.DifferentialTopology.Surgery.FramedSurgery

/-!
Transport framed attachments through a surgery away from their support. Reindexing and combining
disjoint families respects composition of traces.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {X Y Z W : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
 [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z]
 [TopologicalSpace W] [SmoothRetract W] [CompactSpace W]
variable {I : Type} [Finite I] {k h : I → ℕ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

lemma cyl_ambientIsotopic {e : X ≃ₜ X} {U} (a : AmbientIsotopic e U) :
    cyl X •• graphClass e = cyl X := by
  obtain ⟨p, d, l, r, -⟩ := a
  apply graphClass_isotopic e (h := fun z => p (z.2.val, z.1)) l r
  · have h : Continuous p := continuous_snd.comp d.cont
    fun_prop
  intro t; exact (d.ofTrack t).bij

lemma CylinderCommutes.w_ambientIsotopic {u : CospanClass X Y} (a : CylinderCommutes u)
    {e : X ≃ₜ X} {U} (q : AmbientIsotopic e U)
    {d : Y ≃ₜ Y} {V} (r : AmbientIsotopic d V) :
    (graphClass e •• u •• graphClass d).withCylinder = u.withCylinder := by
  unfold CospanClass.withCylinder
  rw [← cospanClass_assoc, cyl_ambientIsotopic q, ← cospanClass_assoc]
  unfold CylinderCommutes at a
  rw [a, cospanClass_assoc, cyl_ambientIsotopic r]

lemma FramedSurgery.trace_conjugate {D : Type} [Finite D] {k' h' : D → ℕ}
    {m : AttachingMaps k' h' Z} {n : AttachingMaps h' k' W} {d : Z → W}
    (a : FramedSurgery f g c) (b : FramedSurgery m n d)
    (x : X ≃ₜ Z) (y : Y ≃ₜ W)
    (p : Handles k h ≃ₜ Handles k' h')
    (i : AttachingFaces k h ≃ₜ AttachingFaces k' h')
    (j : AttachingFaces h k ≃ₜ AttachingFaces h' k')
    (u : ∀ r, x (attachingMap f r) = attachingMap m (i r)) (v : ∀ r, y (attachingMap g r) =
        attachingMap n (j r))
    (u' : ∀ r, p (attachingInclusion k h r) = attachingInclusion k' h' (i r)) (v' : ∀ r,
        p (beltInclusion k h r) = beltInclusion k' h' (j r))
    (e : ∀ z, z ∈ closedExterior f ↔ x z ∈ closedExterior m)
    (q : ∀ z ∈ closedExterior f, y (c z) = d (x z)) :
    b.trace = graphClass x.symm •• a.trace •• graphClass y := by
  have eq : a.trace = graphClass x •• b.trace •• graphClass y.symm := by
    apply a.trace_unique
    refine b.gluing_trace.conjugate x y p i j u v u' v' fun z w => ?_
    simp only [crossingIndex, ← e]
    exact and_congr_right (fun h => by rw [← q z h, y.injective.eq_iff])
  rw [eq, cospanClass_assoc, cospanClass_assoc, graphClass_pair', comp_identityClass,
      ← cospanClass_assoc, graphClass_pair', identityClass_comp]

omit [CompactSpace X] [CompactSpace Z] [Finite I] in
lemma eq_closedExterior_iff {D : Type} [Finite D] {k' h' : D → ℕ} {m : AttachingMaps k' h' Z}
    (a : FramedAttachment f) (b : FramedAttachment m)
    (e : X ≃ₜ Z)
    (i : AttachingFaces k h ≃ₜ AttachingFaces k' h')
    (u : ∀ z, e (attachingMap f z) = attachingMap m (i z))
    (v : ∀ z, z ∈ range (cornerToAttaching k h) ↔ i z ∈ range (cornerToAttaching k' h')) (x : X) :
    x ∈ closedExterior f ↔ e x ∈ closedExterior m := by
  by_cases t : x ∈ range (attachingMap f)
  · obtain ⟨z, rfl⟩ := t
    rw [u, a.attachingMap_mem_closedExterior_iff, b.attachingMap_mem_closedExterior_iff, v]
  refine iff_of_true ((mem_attachment_or_exterior f x).resolve_left t)
    ((mem_attachment_or_exterior m _).resolve_left ?_)
  rintro ⟨z, d⟩
  obtain ⟨w, rfl⟩ := i.surjective z
  exact t ⟨w, e.injective ((u _).trans d)⟩

omit [TopologicalSpace X] [SmoothRetract X] [CompactSpace X] [Finite I] in
lemma mem_cores (f : AttachingMaps k h X) (x : X) :
    x ∈ cores f ↔ ∃ z : AttachingFaces k h, attachingMap f z = x ∧ z.2.2 = 0 := by
  constructor
  · intro d; obtain ⟨i, w, rfl⟩ := mem_iUnion.mp d; exact ⟨⟨_, w, 0⟩, rfl, rfl⟩
  rintro ⟨⟨i, u, v⟩, rfl, p⟩
  obtain rfl : v = 0 := p; exact coreMap_mem f i u

omit [SmoothRetract X] [CompactSpace X] [SmoothRetract Z] [CompactSpace Z] [Finite I] in
lemma eq_coreExterior_iff {D : Type} [Finite D] {k' h' : D → ℕ} {m : AttachingMaps k' h' Z}
    (e : X ≃ₜ Z)
    (i : AttachingFaces k h ≃ₜ AttachingFaces k' h')
    (u : ∀ z, e (attachingMap f z) = attachingMap m (i z))
    (v : ∀ z, z.2.2 = 0 ↔ (i z).2.2 = 0) (x : X) :
    x ∈ coreExterior f ↔ e x ∈ coreExterior m := by
  unfold coreExterior
  rw [mem_compl_iff, mem_compl_iff, mem_cores, mem_cores,
      i.surjective.exists]
  apply not_congr
  apply exists_congr
  intro r
  rw [← v, ← u, e.injective.eq_iff]

def castAttachingMaps (e : X → Z) (f : AttachingMaps k h X) : AttachingMaps k h Z :=
  fun r => e ∘ f r

variable {e : X ≃ₜ Z} {d : Y ≃ₜ W}

omit [CompactSpace X] [CompactSpace Z] [Finite I] in
lemma FramedAttachment.cast (a : FramedAttachment f) (m : IsDiffeomorphism ⇑e) :
    FramedAttachment (castAttachingMaps (⇑e) f) :=
  ⟨fun _ _ w => (a.regularAt _ _ w).compWith (m.regularAt _), e.injective.comp a.inj⟩

omit [SmoothRetract X] [CompactSpace X] [SmoothRetract Z] [CompactSpace Z] in
lemma coreExterior_cast (e : X ≃ₜ Z) (f : AttachingMaps k h X) :
    e '' coreExterior f = coreExterior (castAttachingMaps (⇑e) f) := by
  ext x; obtain ⟨y, rfl⟩ := e.surjective x
  rw [e.injective.mem_set_image]
  exact eq_coreExterior_iff e (.refl _) (fun _ => rfl) (fun _ => Iff.rfl) y

namespace FramedSurgery
variable (a : FramedSurgery f g c)
include a

omit [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [CompactSpace W] in
lemma cast (m : IsDiffeomorphism ⇑e) (n : IsDiffeomorphism ⇑d) :
    FramedSurgery (castAttachingMaps (⇑e) f) (castAttachingMaps (⇑d) g) (d ∘ c ∘ e.symm) := by
  refine ⟨a.source.cast m, a.target.cast n, ?_, ?_, ?_⟩
  · rw [← coreExterior_cast]
    have p : MapsTo ⇑e.symm (e '' coreExterior f) (coreExterior f) :=
      by rintro _ ⟨u,w,rfl⟩; simpa using w
    exact ((m.symm.injectiveRegularOn _).compWith a.regular p).compWith (n.injectiveRegularOn univ)
      (mapsTo_univ ..)
  · rw [← coreExterior_cast, image_comp, image_comp, ← coreExterior_cast]
    have h' : e.symm '' (e '' coreExterior f) = coreExterior f := by
      rw [← image_comp, show ⇑e.symm ∘ ⇑e = id from e.left_inv.comp_eq_id, image_id]
    rw [h', a.exterior_image]
  intro i x y r w
  simp [castAttachingMaps, a.swaps_radii i x y w]

lemma cast_trace (m : IsDiffeomorphism ⇑e) (n : IsDiffeomorphism ⇑d) :
    (a.cast m n).trace = graphClass e.symm •• a.trace •• graphClass d :=
  a.trace_conjugate _ _ _ (.refl _) (.refl _) (.refl _)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (eq_closedExterior_iff a.source (a.source.cast m) e (.refl _) (fun _ => rfl) (by simp))
      (by simp)

end FramedSurgery

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {E F : Type}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
open Metric

def unitDirDisk (a : E ≃ₗᵢ[ℝ] F) (x : Disk E) : Disk F :=
  ⟨a x, mem_closedBall_zero_iff.mpr ((a.norm_map _).le.trans x.le)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[fun_prop] lemma continuous_unitDirDisk (a : E ≃ₗᵢ[ℝ] F) : Continuous (unitDirDisk a) := by
  unfold unitDirDisk; fun_prop

def diskIsometry (a : E ≃ₗᵢ[ℝ] F) : Disk E ≃ₜ Disk F where
  toFun := unitDirDisk a
  invFun := unitDirDisk a.symm
  left_inv x := Subtype.ext (a.symm_apply_apply x.val)
  right_inv x := Subtype.ext (a.apply_symm_apply x.val)

def sphereIsometryHomeo (a : E ≃ₗᵢ[ℝ] F) : UnitSphere E ≃ₜ UnitSphere F where
  toFun := sphereIsometry a
  invFun := sphereIsometry a.symm
  left_inv x := sphereIsometry_symm a x
  right_inv x := symm_sphereIsometry a x
  continuous_toFun := continuous_iff_continuousAt.mpr fun _ => (smoothAt_sphereIsometry _ _).cont
  continuous_invFun := continuous_iff_continuousAt.mpr fun _ => (smoothAt_sphereIsometry _ _).cont

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
variable {I : Type} [Finite I] {k h : I → ℕ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

variable {D : Type} [Finite D] {k' h' : D → ℕ} {e : D ≃ I}

def reindexFrames (e : D ≃ I) (a : ∀ i, Euclidean (k' i) ≃ₗᵢ[ℝ] Euclidean (k (e i)))
    (b : ∀ i, Euclidean (h' i) ≃ₗᵢ[ℝ] Euclidean (h (e i)))
    (f : AttachingMaps k h X) : AttachingMaps k' h' X := fun i =>
  f (e i) ∘ Prod.map (sphereIsometry (a i)) (b i)

variable (a : ∀ i, Euclidean (k' i) ≃ₗᵢ[ℝ] Euclidean (k (e i)))
         (b : ∀ i, Euclidean (h' i) ≃ₗᵢ[ℝ] Euclidean (h (e i)))

def reindexFaces : AttachingFaces k' h' ≃ₜ AttachingFaces k h :=
  reindexHomeomorph e fun i => (sphereIsometryHomeo (a i)).prodCongr (diskIsometry (b i))

def reindexHandles : Handles k' h' ≃ₜ Handles k h :=
  reindexHomeomorph e fun i => (diskIsometry (a i)).prodCongr (diskIsometry (b i))

omit [TopologicalSpace X] [SmoothRetract X] [CompactSpace X] [Finite I] in
lemma blend_attachingMap (x : AttachingFaces k' h') :
    attachingMap (reindexFrames e a b f) x = attachingMap f (reindexFaces a b x) := rfl

omit [CompactSpace X] [Finite I] in
lemma FramedAttachment.reindexFrames (p : FramedAttachment f) :
    FramedAttachment (reindexFrames e a b f) := by
  refine ⟨fun i z w => ?_, p.inj.comp (reindexFaces a b).injective⟩
  exact (((smoothInverseAt_sphereIsometry (a i) z.1).regularAt).prodMap
    (RegularAt.lin (b i).toContinuousLinearEquiv z.2)).compWith
      (p.regularAt (e i) (Prod.map (sphereIsometry (a i)) (b i) z)
        (((b i).norm_map _).le.trans w))

omit [SmoothRetract X] [CompactSpace X] in
lemma reindexFrames_coreExterior :
    coreExterior (reindexFrames e a b f) = coreExterior f := by
  ext x
  refine eq_coreExterior_iff (m := f) (f := reindexFrames e a b f) (.refl X) (reindexFaces a b)
    (blend_attachingMap (f := f) a b) ?_ x
  intro z
  rw [Subtype.ext_iff, Subtype.ext_iff]
  change z.2.2.val = 0 ↔ (b z.1) z.2.2.val = 0
  rw [← map_zero (b z.1), (b z.1).injective.eq_iff]

omit [Finite I] in
lemma mem_corner_iff (z : AttachingFaces k h) :
    z ∈ range (cornerToAttaching k h) ↔ ‖z.2.2.val‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩; exact u.2.2.unit
  · intro d
    obtain ⟨i, x, y⟩ := z
    obtain ⟨t, rfl⟩ := (unitCircleSet_boundaryInclusion y).mpr d
    exact ⟨⟨_, x, t⟩, rfl⟩

omit [CompactSpace X] in
lemma reindexFrames_closedExterior (p : FramedAttachment f) :
    closedExterior (reindexFrames e a b f) = closedExterior f := by
  ext x
  exact eq_closedExterior_iff (p.reindexFrames a b) p (.refl X) (reindexFaces a b)
    (fun _ => rfl)
    (fun z => (mem_corner_iff z).trans ((mem_corner_iff _).trans
      (by exact iff_of_eq (congrArg (· = 1) ((b z.1).norm_map z.2.2.val)))).symm) x

omit [CompactSpace X] [CompactSpace Y] in
lemma FramedSurgery.reindexFrames (p : FramedSurgery f g c) :
    FramedSurgery (reindexFrames e a b f) (reindexFrames e b a g) c := by
  refine ⟨p.source.reindexFrames a b, p.target.reindexFrames b a, ?_, ?_, ?_⟩
  · rw [reindexFrames_coreExterior]; exact p.regular
  · rw [reindexFrames_coreExterior, reindexFrames_coreExterior]; exact p.exterior_image
  intro i x y r s
  simpa [Surgery.reindexFrames, radialArc] using
    p.swaps_radii (e i) (sphereIsometry (a i) x) (sphereIsometry (b i) y) s

lemma FramedSurgery.trace_reindexFrames (p : FramedSurgery f g c) :
    (p.reindexFrames a b).trace = p.trace := by
  symm
  have t := (p.reindexFrames a b).trace_conjugate p (.refl _) (.refl _) (reindexHandles a b)
    (reindexFaces a b) (reindexFaces b a)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun z => by rw [reindexFrames_closedExterior _ _ p.source]; rfl) (fun _ _ => rfl)
  simpa using t

omit [CompactSpace X] [CompactSpace Y] in
lemma FramedSurgery.reindex (p : FramedSurgery f g c) (q : D ≃ I) :
    FramedSurgery (k := k ∘ q) (h := h ∘ q) (fun i => f (q i)) (fun i => g (q i)) c :=
  p.reindexFrames (e := q) (k' := k ∘ q) (h' := h ∘ q) (fun _ => .refl ..) (fun _ => .refl ..)

lemma FramedSurgery.reindex_trace (p : FramedSurgery f g c) (q : D ≃ I) :
    (p.reindex q).trace = p.trace :=
  p.trace_reindexFrames (e := q) (k' := k ∘ q) (h' := h ∘ q) (fun _ => .refl ..) (fun _ => .refl ..)

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Sums of families. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {I J X : Type} {k h : I → ℕ} {s t : J → ℕ}

abbrev sumIndex (k : I → ℕ) (s : J → ℕ) := Sum.elim k s
infixr:64 " ✣ " => sumIndex

def splitSigma {I J : Type} (P : I ⊕ J → Type) [∀ i, TopologicalSpace (P i)] :
    (Σ i, P i) ≃ₜ
     (Σ i, P (.inl i)) ⊕ (Σ j, P (.inr j)) where
  toFun
  | ⟨.inl i,z⟩ => .inl ⟨i,z⟩
  | ⟨.inr j,z⟩ => .inr ⟨j,z⟩
  invFun
  | .inl ⟨i,z⟩ => ⟨.inl i,z⟩
  | .inr ⟨j,z⟩ => ⟨.inr j,z⟩
  left_inv := by rintro ⟨(_|_),_⟩ <;> rfl
  right_inv := by rintro (_|_) <;> rfl
  continuous_toFun := continuous_sigma (by
    rintro (_|_)
    · exact continuous_inl.comp continuous_sigmaMk
    exact continuous_inr.comp continuous_sigmaMk)
  continuous_invFun := by
    rw [continuous_sum_dom]
    exact ⟨continuous_sigma fun _ => continuous_sigmaMk,
           continuous_sigma fun _ => continuous_sigmaMk⟩

abbrev splitFaces (k h : I → ℕ) (s t : J → ℕ) :
    AttachingFaces (k ✣ s) (h ✣ t) ≃ₜ AttachingFaces k h ⊕ AttachingFaces s t :=
      splitSigma (fun z =>
      AttachingFace (Euclidean ((k ✣ s) z)) (Euclidean ((h ✣ t) z)))

abbrev splitHandles (k h : I → ℕ) (s t : J → ℕ) :
    Handles (k ✣ s) (h ✣ t) ≃ₜ Handles k h ⊕ Handles s t := splitSigma (fun z =>
      Handle (Euclidean ((k ✣ s) z)) (Euclidean ((h ✣ t) z)))

def sumAttachments (f : AttachingMaps k h X) (z : AttachingMaps s t X) :
    AttachingMaps (k ✣ s) (h ✣ t) X
  | .inl i => f i
  | .inr j => z j

variable (f : AttachingMaps k h X) (z : AttachingMaps s t X)

@[simp] lemma cores_sumAttachments : cores (sumAttachments f z) = cores f ∪ cores z := by
  simp only [cores, iUnion_sum];rfl

@[simp] lemma coreExterior_sumAttachments :
    coreExterior (sumAttachments f z) = coreExterior f ∩ coreExterior z := by
  simp [coreExterior]

@[simp] lemma closedExterior_sumAttachments :
    closedExterior (sumAttachments f z) = closedExterior f ∩ closedExterior z := by
  simp only [closedExterior, iUnion_sum, compl_union]; rfl

lemma attachingMap_split : attachingMap (sumAttachments f z) =
    Sum.elim (attachingMap f) (attachingMap z) ∘ splitFaces k h s t := by
  apply funext; rintro ⟨(_|_),_⟩ <;> rfl

def DisjointAttachments : Prop := ∀ x y, attachingMap f x ≠ attachingMap z y

variable {f z}

lemma DisjointAttachments.symm (e : DisjointAttachments f z) : DisjointAttachments z f :=
  fun _ _ => (e _ _).symm

lemma DisjointAttachments.disj (e : DisjointAttachments f z) :
    Disjoint (range (attachingMap f)) (range (attachingMap z)) := by
  rw [disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, r⟩; exact e x y r.symm

lemma DisjointAttachments.mem_closedExterior (e : DisjointAttachments f z) (x) :
    attachingMap z x ∈ Surgery.closedExterior f := by
  intro t
  obtain ⟨i, v, m, w⟩ := mem_iUnion.mp t
  exact e (indexedFace f i v m.le) x w

lemma DisjointAttachments.mem_coreExterior (e : DisjointAttachments f z) (x) :
    attachingMap z x ∈ Surgery.coreExterior f := by
  intro t
  obtain ⟨i, v, w⟩ := mem_iUnion.mp t
  exact e (indexedFace f i (v, 0) (by simp)) x w

variable [TopologicalSpace X] [SmoothRetract X]

lemma DisjointAttachments.continuousInjection_sum (e : DisjointAttachments f z)
    (a : FramedAttachment f) (b : FramedAttachment z) :
    ContinuousInjection (Sum.elim (attachingMap f) (attachingMap z)) :=
      a.continuousInjection.elim b.continuousInjection e

lemma FramedAttachment.sumAttachments_iff :
    FramedAttachment (sumAttachments f z) ↔ FramedAttachment f ∧ FramedAttachment z ∧
      DisjointAttachments f z := by
  constructor
  · intro a
    have d := a.inj
    rw [attachingMap_split] at d
    have w : Injective (Sum.elim (attachingMap f) (attachingMap z)) := by
      intro x y; obtain ⟨_, rfl⟩ := (splitFaces k h s t).surjective x
      obtain ⟨_, rfl⟩ := (splitFaces k h s t).surjective y
      exact fun h => congr_arg _ (d h)
    obtain ⟨x, y, n⟩ := Sum.elim_injective.mp w
    exact ⟨⟨fun i => a.regularAt (.inl i), x⟩, ⟨fun i => a.regularAt (.inr i), y⟩, n⟩
  rintro ⟨a, b, d⟩
  constructor
  · rintro (i|j)
    · exact a.regularAt i
    exact b.regularAt j
  rw [attachingMap_split]
  exact (d.continuousInjection_sum a b).inj.comp (splitFaces k h s t).injective

lemma DisjointAttachments.both (e : DisjointAttachments f z) (a : FramedAttachment f)
    (b : FramedAttachment z) :
    FramedAttachment (sumAttachments f z) :=
  FramedAttachment.sumAttachments_iff.mpr ⟨a, b, e⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Carry disjoint attaching data through a surgery. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
variable {I J : Type} [Finite I] [Finite J] {k h : I → ℕ} {s t : J → ℕ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}
  {z : AttachingMaps s t X} {j : AttachingMaps s t Y}

structure CarriedAttachment (a : FramedSurgery f g c) (z : AttachingMaps s t X)
    (j : AttachingMaps s t Y) :
    Prop where
  source : FramedAttachment z
  target : FramedAttachment j
  disjoint_source : DisjointAttachments f z
  disjoint_target : DisjointAttachments g j
  sends : ∀ x, c (attachingMap z x) = attachingMap j x

omit [CompactSpace X] [CompactSpace Y] [Finite I] in
lemma FramedSurgery.mem_attachment_iff {x} (a : FramedSurgery f g c) (d : x ∈ coreExterior f) :
    c x ∈ range (attachingMap g) ↔ x ∈ range (attachingMap f) := by
  by_cases r : x ∈ closedExterior f
  · constructor
    · rintro ⟨y, H⟩
      obtain ⟨z, rfl⟩ :=
        (a.target.attachingMap_mem_closedExterior_iff y).mp (H.symm ▸ a.bij_closedExterior.mapsTo r)
      obtain ⟨w, rfl⟩ := (swapCorners k h).surjective z
      rw [show attachingMap g (cornerToAttaching h k (swapCorners k h w)) =
          _ from (a.maps_corner w).symm] at H
      exact ⟨_, a.bij_closedExterior.injOn ((a.source.attachingMap_mem_closedExterior_iff _).mpr
            ⟨_, rfl⟩) r H⟩
    rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := (a.source.attachingMap_mem_closedExterior_iff y).mp r
    exact ⟨_, (a.maps_corner z).symm⟩
  exact iff_of_true ((mem_attachment_or_exterior g _).resolve_right
      (mt (a.mem_closedExterior_iff d).mp r))
    ((mem_attachment_or_exterior f x).resolve_right r)

omit [Finite J] in
omit [CompactSpace X] [CompactSpace Y] [Finite I] in
lemma FramedSurgery.carries_disjoint (a : FramedSurgery f g c) (b : FramedAttachment z)
    (d : DisjointAttachments f z) :
    CarriedAttachment a z (castAttachingMaps c z) := by
  refine ⟨b, ⟨?_, fun {x y} e => b.inj (a.regular.inj (d.mem_coreExterior x)
          (d.mem_coreExterior y) e)⟩, d, ?_, fun _ => rfl⟩
  · intro i p m
    exact (b.regularAt i p m).compWith (a.regular.regularAt _ (d.mem_coreExterior
          (indexedFace z i p m)))
  · intro x y e
    obtain ⟨w, p⟩ := (a.mem_attachment_iff (d.mem_coreExterior y)).mp ⟨x, e⟩
    exact d _ _ p

namespace CarriedAttachment
variable {a : FramedSurgery f g c} (u : CarriedAttachment a z j)
include u

omit [CompactSpace X] [CompactSpace Y] [Finite I] [Finite J] in
lemma agrees_on_core {i : J} {w : AttachingModel (s i) (t i)}
    (r : ‖w.2‖ ≤ 1) : c (z i w) = j i w :=
  u.sends (indexedFace z i w r)

omit [CompactSpace X] [CompactSpace Y] [Finite I] [Finite J] in
lemma mem_closedExterior_iff {x} (v : x ∈ coreExterior f) :
    c x ∈ closedExterior j ↔ x ∈ closedExterior z := by
  simp only [closedExterior, mem_compl_iff, mem_iUnion]
  refine not_congr (exists_congr fun i => exists_congr fun w =>
    and_congr_right (fun (r : ‖w.2‖ < 1) => ?_))
  rw [← u.agrees_on_core r.le];exact a.regular.inj.eq_iff (u.disjoint_source.mem_coreExterior (indexedFace z i w r.le)) v

omit [CompactSpace X] [CompactSpace Y] [Finite I] [Finite J] in
lemma mem_coreExterior_iff {x} (v : x ∈ coreExterior f) :
    c x ∈ coreExterior j ↔ x ∈ coreExterior z := by
  simp only [coreExterior, mem_compl_iff, cores, mem_iUnion]
  refine not_congr (exists_congr fun i => exists_congr fun w => ?_)
  let p : AttachingModel (s i) (t i) := (w, 0)
  have m : ‖p.2‖ ≤ 1 := by simp [p]
  change j i p = _ ↔ z i p = _
  rw [← u.agrees_on_core m];exact a.regular.inj.eq_iff (u.disjoint_source.mem_coreExterior (indexedFace z i p m)) v

omit [CompactSpace X] [CompactSpace Y] [Finite I] [Finite J] in
lemma bijOn_exteriors :
    BijOn c (coreExterior f ∩ coreExterior z) (coreExterior g ∩ coreExterior j) := by
  refine ⟨fun _ h => ⟨a.maps h.1, (u.mem_coreExterior_iff h.1).mpr h.2⟩,
      a.regular.inj.mono inter_subset_left, ?_⟩
  rintro y ⟨m, n⟩
  obtain ⟨x, v, rfl⟩ := a.bij.surjOn m
  exact ⟨x, ⟨v, (u.mem_coreExterior_iff v).mp n⟩, rfl⟩

omit [CompactSpace X] [CompactSpace Y] [Finite I] [Finite J] in
lemma swap {d : Y → X} (b : FramedSurgery g f d) (v : LeftInvOn d c (coreExterior f)) :
    CarriedAttachment b j z :=
  ⟨u.target, u.source, u.disjoint_target, u.disjoint_source,
      fun x => by rw [← u.sends, v (u.disjoint_source.mem_coreExterior _)]⟩

omit [CompactSpace X] [CompactSpace Y] [Finite I] [Finite J] in
lemma left : FramedAttachment (sumAttachments f z) := u.disjoint_source.both a.source u.source

end CarriedAttachment

omit [Finite J] in
omit [CompactSpace X] [CompactSpace Y] in
lemma FramedSurgery.exists_carried_preimage [Nonempty X] (a : FramedSurgery f g c)
    (b : FramedAttachment j) (d : DisjointAttachments g j) :
    ∃ z : AttachingMaps s t X, CarriedAttachment a z j := by
  obtain ⟨v, x, -, i⟩ := a.swap
  exact ⟨_, (x.carries_disjoint b d).swap a i⟩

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

variable {a : FramedSurgery f g c} {b : FramedSurgery j l d}

namespace CarriedAttachment

omit [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [Finite I] [Finite J] in
lemma combine (u : CarriedAttachment a z j) (v : CarriedAttachment b g o) :
    FramedSurgery (sumAttachments f z) (sumAttachments o l) (d ∘ c) := by
  refine ⟨u.left, v.disjoint_target.symm.both v.target b.target, ?_, ?_, ?_⟩
  · rw [coreExterior_sumAttachments]
    exact (a.regular.mono inter_subset_left).compWith b.regular fun _ h =>
      (u.bijOn_exteriors.mapsTo h).2
  · rw [coreExterior_sumAttachments, image_comp, u.bijOn_exteriors.image_eq, inter_comm,
        coreExterior_sumAttachments, v.bijOn_exteriors.image_eq, inter_comm]
  rintro (i|i) x y r w
  · exact (congr_arg _ (a.swaps_radii i x y w)).trans (v.agrees_on_core
        (radial_mem_attachingRegion _ _ w))
  exact (congr_arg _ (u.agrees_on_core (i := i) (radial_mem_attachingRegion x y w))).trans
    (b.swaps_radii _ _ _ w)

lemma trace_eq_comp {m : X → Z} (n : FramedSurgery (sumAttachments f z) (sumAttachments o l) m)
    (u : CarriedAttachment a z j) (v : CarriedAttachment b g o)
    (s0 : EqOn (d ∘ c) m (closedExterior (sumAttachments f z))) :
    n.trace = a.trace •• b.trace := by
  apply n.trace_unique
  rw [← identityClass_comp (a.trace •• _), ← comp_identityClass (a.trace •• b.trace)]
  have r :=
    a.gluing_trace.comp b.gluing_trace (u.disjoint_source.continuousInjection_sum a.source u.source)
       (v.disjoint_target.symm.continuousInjection_sum v.target b.target)
       (fun x => ⟨u.disjoint_source.mem_closedExterior x, u.sends x⟩)
       (fun y => ⟨v.disjoint_source.mem_closedExterior y, v.sends y⟩)
  refine r.conjugate (.refl _) (.refl _) (splitHandles _ _ _ _)
    (splitFaces k h s t) (splitFaces h k t s)
    ?_ ?_ ?_ ?_ ?_
  all_goals try rintro ⟨(_|_),_⟩ <;> rfl
  rw [closedExterior_sumAttachments] at s0
  intro p q
  simp [crossingIndex]
  rw [and_assoc]
  refine and_congr_right fun t => ?_
  rw [u.mem_closedExterior_iff (closedExterior_subset_coreExterior f t)]
  exact and_congr_right fun w => by rw [← s0 ⟨t,w⟩]; rfl

lemma trace_comp (u : CarriedAttachment a z j) (v : CarriedAttachment b g o) :
    (u.combine v).trace = a.trace •• b.trace :=
  u.trace_eq_comp _ v (fun _ _ => rfl)

end CarriedAttachment

lemma FramedSurgery.compose_disjoint [Nonempty X] (a : FramedSurgery f g c)
    (b : FramedSurgery j l d) (m : DisjointAttachments g j) :
    ∃ z, ∃ o, ∃ n : FramedSurgery (sumAttachments f z) (sumAttachments o l) (d ∘ c),
      CarriedAttachment a z j ∧ CarriedAttachment b g o ∧ n.trace = a.trace •• b.trace := by
  obtain ⟨z, u⟩ := a.exists_carried_preimage b.source m
  have v := b.carries_disjoint a.target m.symm
  exact ⟨_, _, u.combine v, u, v, u.trace_comp v⟩

end

end OAI.Geometry.DifferentialTopology.Surgery
