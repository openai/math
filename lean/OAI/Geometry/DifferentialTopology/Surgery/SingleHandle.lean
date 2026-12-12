import OAI.Geometry.DifferentialTopology.Surgery.RegularLevels

/-!
Identify the trace of a level band with the trace of one framed surgery by matching the collars of
its exterior.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]

abbrev AttachingChart (p q : ℕ) (X : Type) := AttachingModel p q → X

abbrev singleChart {p q} (f : AttachingChart p q X) :
    AttachingMaps (constantIndex Unit p) (constantIndex Unit q) X :=
 fun _ => f

variable {p q : ℕ} {f : AttachingChart p q X} {g : AttachingChart q p Y} {c : X → Y}

def singleIndexEquiv (A : Type) [TopologicalSpace A] : A ≃ₜ (Σ _ : Unit, A) where
 toFun a := ⟨(), a⟩
 invFun z := z.2
 left_inv _ := rfl
 right_inv _ := rfl
 continuous_toFun := (continuousInjection_sigma (fun _ : Unit => A) ()).continuous
 continuous_invFun := continuous_sigma_iff.mpr fun _ => continuous_id

abbrev restrictAttachingFace (f : AttachingChart p q X) := f ∘ toAttachingModel

abbrev cornerMap (a : FramedAttachment (singleChart f)) (z : HandleCorner (Euclidean p)
      (Euclidean q)) :=
  a.cornerEmbedding ⟨(), z⟩

omit [CompactSpace X] in
lemma single_framedAttachment
   (a : ∀ z : AttachingModel p q, ‖z.2‖ ≤ 1 → DifferentialTopology.RegularAt f z)
   (b : Injective (restrictAttachingFace f)) : FramedAttachment (singleChart f) :=
  ⟨fun _ => a, (show Injective ((restrictAttachingFace f) ∘ (singleIndexEquiv _).symm) from b.comp
        (singleIndexEquiv _).symm.injective)⟩

omit [CompactSpace X] in
lemma FramedAttachment.single_slit (a : FramedAttachment (singleChart f)) :
  PushoutDiagram edge (cornerMap a) (restrictAttachingFace f) Subtype.val :=
 a.attaching_pushout.transport (a := edge) (b := cornerMap a)
    (singleIndexEquiv (AttachingFace (Euclidean p) (Euclidean q))) (.refl _)
      (singleIndexEquiv (HandleCorner (Euclidean p) (Euclidean q))) (fun _ => rfl) fun _ => rfl

omit [CompactSpace Y] in
lemma FramedSurgery.pushout_single (n : FramedSurgery (singleChart f) (singleChart g) c) :
    PushoutDiagram corner (cornerMap n.source) (restrictAttachingFace g) (c ∘ Subtype.val) :=
 n.exterior_pushout.transport (a := corner) (b := cornerMap n.source)
     (singleIndexEquiv (AttachingFace (Euclidean q) (Euclidean p))) (.refl _)
       (singleIndexEquiv (HandleCorner (Euclidean p) (Euclidean q))) (fun _ => rfl) fun _ => rfl

lemma FramedSurgery.gluing_single (n : FramedSurgery (singleChart f) (singleChart g) c) :
   CommonGluing (restrictAttachingFace f) (restrictAttachingFace g) face wall
      (IdentifiedAlong (Subtype.val : closedExterior (singleChart f) → X) (c ∘ Subtype.val))
        n.trace := by
 have a := n.gluing_trace.conjugate
     (.refl _) (.refl _) (singleIndexEquiv (Handle (Euclidean p) (Euclidean q)))
     (singleIndexEquiv (AttachingFace (Euclidean p) (Euclidean q))) (singleIndexEquiv (AttachingFace (Euclidean q) (Euclidean p)))
     (l' := restrictAttachingFace f) (r' := restrictAttachingFace g) (f' := face) (g' := wall) (d := crossingIndex (singleChart f) c)
     (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => Iff.rfl
 simpa [Function.comp_def, attaches_through_exterior] using a

variable {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V]
 {a : AttachingFace (Euclidean p) (Euclidean q) → V} {b : AttachingFace (Euclidean q)
     (Euclidean p) → V}
 {s : HandleCorner (Euclidean p) (Euclidean q) × Time → V}

omit [CompactSpace V] in
theorem FramedSurgery.trace_single (n : FramedSurgery (singleChart f) (singleChart g) c)
   (u : InterpolatingCospan edge corner a b s)
   {t : CospanClass X Y}
   (v : CollaredCospan (restrictAttachingFace f) (restrictAttachingFace g) Subtype.val
       (c ∘ Subtype.val) (cornerMap n.source) a b s t) :
   n.trace.withCylinder = t := by
 have : CompactSpace (closedExterior (singleChart f)) :=
   isCompact_iff_compactSpace.mp n.source.isClosed_closedExterior.isCompact
 obtain ⟨h, l, r, e⟩ := interpolatingCospan_handle.compatible_homeomorph u
 exact (n.gluing_single.withCylinder n.source.single_slit pushout_handle).compare v
    n.source.single_slit.cover n.pushout_single.cover h l r e

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
open scoped Levels

section
variable {V W L : Type} [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace L]
variable [CompactSpace V] [T2Space W] {d : V → W} {p : L → W}

lemma ContinuousInjection.factor_of_range_subset (a : ContinuousInjection d)
    (b : ContinuousInjection p) (w : ∀ x, p x ∈ range d) :
 ∃ k, ContinuousInjection k ∧ ∀ x, d (k x) = p x := by
 choose k e using w
 exact ⟨k, ⟨a.isClosedEmbedding.isEmbedding.continuous_iff.mpr
       ((show d ∘ k = p from funext e).symm ▸ b.continuous), fun _ _ v =>
    b.inj ((e _).symm.trans ((congr_arg d v).trans (e _)))⟩, e⟩

end

private theorem gluingDiagram_cylinder {A B V : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace V] {i : B → V} {e : A → B} {k : A × Time → V} {t : Time}
    (h : ContinuousInjection i) (g : ContinuousInjection k)
    (w : ∀ x, i (e x) = k (x, t))
    (r : ∀ x z, i x = k z → z.2 = t) :
    GluingDiagram e (cylinderInclusion A t) i k := by
 refine ⟨h, g, fun x z => ⟨?_, ?_⟩⟩
 · intro a
   have v : z = (z.1, t) := Prod.ext rfl (r _ _ a)
   exact ⟨z.1, h.inj ((w _).trans ((congr_arg _ v).symm.trans a.symm)), v.symm⟩
 · rintro ⟨_, rfl, rfl⟩; exact w _

variable {a b : ℝ} {f : X → ℝ}
 [ProperMorseFunction f] [RegularLevel f a] [RegularLevel f b]
 {p q : ℕ} {L : AttachingChart p q (levelSet f a)} {R : AttachingChart q p (levelSet f b)}
 {c : levelSet f a → levelSet f b}
 {E : Set X} {u : ℝ × X → X} {I : Set ℝ}

def levelCollar (u : ℝ × X → X) (a b : ℝ) (f : X → ℝ)
    (L : AttachingChart p q (levelSet f a)) (w : HandleCorner (Euclidean p) (Euclidean q) × Time) :
      X :=
  u (affineTime a b w.2, (restrictAttachingFace L (edge w.1)).val)

variable {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V]
 {d : V → X}

def exteriorBoundary (f : X → ℝ) (a b : ℝ) (E : Set X) (d : V → X) :=
 {v | f (d v) = a ∨ f (d v) = b ∨ d v ∈ E}

theorem levelTrace_eq_surgeryTrace (l : a < b)
   (t : LevelTrivialization f E u a I) (ia : a ∈ I) (ib : b ∈ I)
   (n : FramedSurgery (singleChart L) (singleChart R) c)
   (lot0 : closedExterior (singleChart L) = levelSlice E f a)
   (tr : ∀ x ∈ closedExterior (singleChart L), (c x).val = u (b, x.val))
   (P : ContinuousInjection d) (goes : ∀ v, d v ∈ levelBand f a b)
   (cover : ∀ x ∈ levelBand f a b, x ∈ E ∨ x ∈ range d)
   (left : ∀ x : levelSet f a, x.val ∈ range d ↔ x ∈ range (restrictAttachingFace L))
   (right : ∀ y : levelSet f b, y.val ∈ range d ↔ y ∈ range (restrictAttachingFace R))
   (stitch : range (levelCollar u a b f L) = E ∩ range d)
   (brick : RadialBody (exteriorBoundary f a b E d)) :
   levelTrace f l.le = n.trace.withCylinder := by
 let A := closedExterior (singleChart L)
 have l1 := n.source.single_slit
 have r1 := n.pushout_single
 obtain ⟨e, W, w, e0⟩ := t.reparametrize (ContinuousInjection.subtype A)
      (Subtype.range_val.trans lot0) l ia ib

 have Z0 (z) : ↑(e ((cornerMap n.source z.1), z.2)) = levelCollar u a b f L z := e0 _ _
 obtain ⟨i, m, h⟩ :=
   P.factor_of_range_subset (l1.left_inj.join (ContinuousInjection.subtype _)) fun z =>
     (left _).mpr (mem_range_self _)
 obtain ⟨j, r, y⟩ :=
   P.factor_of_range_subset (r1.left_inj.join (ContinuousInjection.subtype _)) fun z =>
     (right _).mpr (mem_range_self _)
 let J := Prod.map (cornerMap n.source) (id : Time → Time)
 have JJ : ContinuousInjection J := l1.overlap_right_inj.prod (ContinuousInjection.id _)
 obtain ⟨k, b0, q⟩ := P.factor_of_range_subset ((JJ.join W).join (ContinuousInjection.subtype _))
   fun x => (stitch.subset (show (e (J x)).val ∈ _ from
      (Z0 x).symm ▸ mem_range_self x)).2

 have B : range i ∪ range j ∪ range k = exteriorBoundary f a b E d := by
   ext v
   constructor
   · rintro ((⟨z,rfl⟩|⟨z,rfl⟩)|⟨z,rfl⟩)
     · exact Or.inl (by rw [h];exact (restrictAttachingFace L z).prop)
     · exact Or.inr (Or.inl (by rw [y];exact (restrictAttachingFace R z).prop))
     · exact Or.inr (Or.inr ((q z).symm ▸ show e (J z) ∈ _ from w.subset (mem_range_self _)))
   · rintro (g|g|g)
     · obtain ⟨z, p⟩ := (left ⟨d v, g⟩).mp (mem_range_self _)
       exact Or.inl (Or.inl ⟨z, P.inj ((h z).trans (congr_arg Subtype.val p))⟩)
     · obtain ⟨z, p⟩ := (right ⟨d v, g⟩).mp (mem_range_self _)
       exact Or.inl (Or.inr ⟨z, P.inj ((y z).trans (congr_arg Subtype.val p))⟩)
     obtain ⟨z, p⟩ := stitch.symm.subset (show d v ∈ _ from ⟨g, mem_range_self _⟩)
     exact Or.inr ⟨z, P.inj ((q z).trans ((Z0 z).trans p))⟩

 have u (z : A) : z.val.val ∈ initialSlice E f a := ⟨show z.val ∈ levelSlice E f a
     from lot0.subset z.prop, z.val.prop⟩
 have low (z : A) : (e (z, 0)).val = z.val.val := by
    rw [e0, affineTime_left]; exact t.initial (u z)
 have high (z : A) : (e (z, 1)).val = (c z.val).val := by
    rw [e0, affineTime_right, tr _ z.prop]
 have eq (z : A) (x) : f (e (z, x)).val = affineTime a b x := by
    rw [e0]
    exact ((t.bijOn (t.ordConnected.out ia ib (affineTime_mem l.le _))).mapsTo (u z)).2

 have h0 (z) : f (d (i z)) = a := by rw [h];exact (restrictAttachingFace L z).prop
 have h1 (z) : f (d (j z)) = b := by rw [y];exact (restrictAttachingFace R z).prop
 have h2 (z) : f (d (k z)) = affineTime a b z.2 := by rw [q];exact eq _ _

 have coat : InterpolatingCospan edge corner i j k :=
   ⟨gluingDiagram_cylinder m b0
       (fun x => P.inj (by rw [h, q]; exact (low (cornerMap n.source x)).symm))
       (fun x z v => affineTime_inj l (by rw [affineTime_left, ← h2, ←v, h0])),
    gluingDiagram_cylinder r b0
       (fun x => P.inj (by
          rw [y, q]
          exact ((high _).trans (congr_arg Subtype.val (r1.comm_apply x).symm)).symm))
       (fun x z v => affineTime_inj l (by rw [affineTime_right, ← h2, ←v, h1])),
    fun x z v => l.ne (by rw [← h0 x,v,h1]), B.symm ▸ brick⟩
 symm
 apply n.trace_single coat
 let z (v : V) : levelBand f a b := ⟨_, goes v⟩
 refine ⟨toCompactHausdorff (levelBand f a b), _, _, e, z,
    ContinuousInjection.sub (lower_subset_levelBand f l.le), ContinuousInjection.sub (upper_subset_levelBand f l.le),
    ?_, fun x => Subtype.ext (h x).symm, fun x => Subtype.ext (y x).symm,
    fun x => Subtype.ext (low x).symm, fun x => Subtype.ext (high x).symm, rfl⟩

 have key : ∀ x, e (J x) = z (k x) := fun x => Subtype.ext (q x).symm
 refine ⟨⟨W, P.codRestrict goes, ?_⟩, JJ, b0, ?_⟩
 · intro x v
   constructor
   · intro b
     obtain ⟨y, p⟩ := stitch.symm.subset
       (show (e x).val ∈ _ from ⟨w.subset (mem_range_self _), v, (congr_arg Subtype.val b).symm⟩)
     have a : e (J y) = e x := Subtype.ext ((Z0 y).trans p)
     exact ⟨y, W.inj a, (P.codRestrict goes).inj ((key y).symm.trans (a.trans b))⟩
   rintro ⟨_, rfl, rfl⟩; exact key _
 · intro x
   rcases cover _ x.prop with h|⟨v,p⟩
   · exact .inl (w.symm.subset h)
   exact .inr ⟨v, Subtype.ext p⟩

end

end OAI.Geometry.DifferentialTopology.Surgery
