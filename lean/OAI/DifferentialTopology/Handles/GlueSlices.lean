module

public import OAI.DifferentialTopology.Handles.SingleSurgery

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
open scoped Levels

section
variable {V W L : Type} [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace L]
variable [CompactSpace V] [T2Space W] {d : V → W} {p : L → W}

lemma ContinuousInjection.lift_through_embedding (a : ContinuousInjection d)
    (b : ContinuousInjection p) (w : ∀ x, p x ∈ range d) :
 ∃ k, ContinuousInjection k ∧ ∀ x, d (k x) = p x := by
 choose k e using w
 exact ⟨k, ⟨a.isClosedEmbedding.isEmbedding.continuous_iff.mpr ((show d ∘ k = p from funext e).symm ▸ b.continuous), fun _ _ v =>
    b.injective ((e _).symm.trans ((congr_arg d v).trans (e _)))⟩, e⟩
end

theorem glue_over_cylinder {A B V : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace V] {i : B → V} {e : A → B} {k : A × timeParameter → V} {t : timeParameter}
    (h : ContinuousInjection i) (g : ContinuousInjection k)
    (w : ∀ x, i (e x) = k (x, t))
    (r : ∀ x z, i x = k z → z.2 = t) :
    GluedEmbeddings e (cylinderSlice A t) i k := by
 refine ⟨h, g, fun x z => ⟨?_,?_⟩⟩
 · intro a
   have v : z = (z.1, t) := Prod.ext rfl (r _ _ a)
   exact ⟨z.1, h.injective ((w _).trans ((congr_arg _ v).symm.trans a.symm)), v.symm⟩
 · rintro ⟨_, rfl, rfl⟩; exact w _

variable {a b : ℝ} {f : X → ℝ}
 [MorseData f] [RegularLevel f a] [RegularLevel f b]
 {p q : ℕ} {L : SingleAttachingMap p q (levelSet f a)} {R : SingleAttachingMap q p (levelSet f b)}
 {c : levelSet f a → levelSet f b}
 {E : Set X} {u : ℝ × X → X} {I : Set ℝ}

def movingBoundary (u : ℝ × X → X) (a b : ℝ) (f : X → ℝ)
    (L : SingleAttachingMap p q (levelSet f a)) (w : commonBoundary (euclidean p) (euclidean q) × timeParameter) : X :=
  u (affineTime a b w.2, (singleAttachingMap L (attachingEdge w.1)).val)

variable {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V]
 {d : V → X}

def endpointOrExterior (f : X → ℝ) (a b : ℝ) (E : Set X) (d : V → X) :=
 {v | f (d v) = a ∨ f (d v) = b ∨ d v ∈ E}

theorem glue_critical_slices (l : a < b)
   (t : LevelTrivialization f E u a I) (ia : a ∈ I) (ib : b ∈ I)
   (n : FramedSurgery (singletonAttachment L) (singletonAttachment R) c)
   (lot0 : closedExterior (singletonAttachment L) = levelRestriction E f a)
   (tr : ∀ x ∈ closedExterior (singletonAttachment L), (c x).val = u (b, x.val))
   (P : ContinuousInjection d) (goes : ∀ v, d v ∈ levelBand f a b)
   (cover : ∀ x ∈ levelBand f a b, x ∈ E ∨ x ∈ range d)
   (left : ∀ x : levelSet f a, x.val ∈ range d ↔ x ∈ range (singleAttachingMap L))
   (right : ∀ y : levelSet f b, y.val ∈ range d ↔ y ∈ range (singleAttachingMap R))
   (stitch : range (movingBoundary u a b f L) = E ∩ range d)
   (brick : CompactRadialBody (endpointOrExterior f a b E d)) :
   levelTrace f l.le = n.trace.withCylinder := by
 let A := closedExterior (singletonAttachment L)
 have l1 := n.sourceAdmissible.single_attachingRegion
 have r1 := n.singleton_pushout
 obtain ⟨e, W, w, e0⟩ := t.exists_level_trivialization (ContinuousInjection.subtype A)
      (Subtype.range_val.trans lot0) l ia ib

 have Z0 (z) : ↑(e ((singleEdgeInExterior n.sourceAdmissible z.1), z.2)) = movingBoundary u a b f L z := e0 _ _
 obtain ⟨i, m, h⟩ := P.lift_through_embedding (l1.leftInjection.join (ContinuousInjection.subtype _)) fun z =>
     (left _).mpr (mem_range_self _)
 obtain ⟨j, r, y⟩ := P.lift_through_embedding (r1.leftInjection.join (ContinuousInjection.subtype _)) fun z =>
     (right _).mpr (mem_range_self _)
 let J := Prod.map (singleEdgeInExterior n.sourceAdmissible) (id : timeParameter → timeParameter)
 have JJ : ContinuousInjection J := l1.rightInterface.prod (ContinuousInjection.identity _)
 obtain ⟨k, b0, q⟩ := P.lift_through_embedding ((JJ.join W).join (ContinuousInjection.subtype _))
   fun x => (stitch.subset (show (e (J x)).val ∈ _ from
      (Z0 x).symm ▸ mem_range_self x)).2

 have B : range i ∪ range j ∪ range k = endpointOrExterior f a b E d := by
   ext v
   constructor
   · rintro ((⟨z, rfl⟩|⟨z, rfl⟩)|⟨z, rfl⟩)
     · exact Or.inl (by rw [h]; exact (singleAttachingMap L z).prop)
     · exact Or.inr (Or.inl (by rw [y]; exact (singleAttachingMap R z).prop))
     · exact Or.inr (Or.inr ((q z).symm ▸ show e (J z) ∈ _ from w.subset (mem_range_self _)))
   · rintro (g|g|g)
     · obtain ⟨z, p⟩ := (left ⟨d v, g⟩).mp (mem_range_self _)
       exact Or.inl (Or.inl ⟨z, P.injective ((h z).trans (congr_arg Subtype.val p))⟩)
     · obtain ⟨z, p⟩ := (right ⟨d v, g⟩).mp (mem_range_self _)
       exact Or.inl (Or.inr ⟨z, P.injective ((y z).trans (congr_arg Subtype.val p))⟩)
     obtain ⟨z, p⟩ := stitch.symm.subset (show d v ∈ _ from ⟨g, mem_range_self _⟩)
     exact Or.inr ⟨z, P.injective ((q z).trans ((Z0 z).trans p))⟩

 have u (z : A) : z.val.val ∈ restrictedLevel E f a := ⟨show z.val ∈ levelRestriction E f a
     from lot0.subset z.prop, z.val.prop⟩
 have low (z : A) : (e (z, 0)).val = z.val.val := by
    rw [e0, affineTime_left]; exact t.initial (u z)
 have high (z : A) : (e (z, 1)).val = (c z.val).val := by
    rw [e0, affineTime_right, tr _ z.prop]
 have eq (z : A) (x) : f (e (z, x)).val = affineTime a b x := by
    rw [e0]
    exact ((t.bijOn (t.connectedTimes.out ia ib (affineTime_mem l.le _))).mapsTo (u z)).2

 have h0 (z) : f (d (i z)) = a := by rw [h]; exact (singleAttachingMap L z).prop
 have h1 (z) : f (d (j z)) = b := by rw [y]; exact (singleAttachingMap R z).prop
 have h2 (z) : f (d (k z)) = affineTime a b z.2 := by rw [q]; exact eq _ _

 have coat : BoundaryGluing attachingEdge beltEdge i j k :=
   ⟨glue_over_cylinder m b0
       (fun x => P.injective (by rw [h, q]; exact (low (singleEdgeInExterior n.sourceAdmissible x)).symm))
       (fun x z v => affineTime_inj l (by rw [affineTime_left,← h2,←v, h0])),
    glue_over_cylinder r b0
       (fun x => P.injective (by
          rw [y, q]
          exact ((high _).trans (congr_arg Subtype.val (r1.eqn x).symm)).symm))
       (fun x z v => affineTime_inj l (by rw [affineTime_right,← h2,←v, h1])),
    fun x z v => l.ne (by rw [← h0 x, v, h1]), B.symm ▸ brick⟩
 symm
 apply n.singleton_trace_eq coat
 let z (v : V) : levelBand f a b := ⟨_, goes v⟩
 refine ⟨compactHausdorff (levelBand f a b), _, _, e, z,
    ContinuousInjection.sub (descent f l.le), ContinuousInjection.sub (ascent f l.le),
    ?_, fun x => Subtype.ext (h x).symm, fun x => Subtype.ext (y x).symm,
    fun x => Subtype.ext (low x).symm, fun x => Subtype.ext (high x).symm, rfl⟩

 have key : ∀ x, e (J x) = z (k x) := fun x => Subtype.ext (q x).symm
 refine ⟨⟨W, P.codRestrict goes,?_⟩, JJ, b0,?_⟩
 · intro x v
   constructor
   · intro b
     obtain ⟨y, p⟩ := stitch.symm.subset
       (show (e x).val ∈ _ from ⟨w.subset (mem_range_self _), v, (congr_arg Subtype.val b).symm⟩)
     have a : e (J y) = e x := Subtype.ext ((Z0 y).trans p)
     exact ⟨y, W.injective a, (P.codRestrict goes).injective ((key y).symm.trans (a.trans b))⟩
   rintro ⟨_, rfl, rfl⟩; exact key _
 · intro x
   rcases cover _ x.prop with h|⟨v, p⟩
   · exact .inl (w.symm.subset h)
   exact .inr ⟨v, Subtype.ext p⟩

end DifferentialTopology.Handles

end

end

end OAI
