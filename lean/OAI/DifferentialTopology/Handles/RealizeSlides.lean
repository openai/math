module

public import OAI.DifferentialTopology.Handles.PairIntersections
public import OAI.DifferentialTopology.Handles.PrescribeAttachingCircle

namespace OAI

@[expose] public section

/-! Applying the column move. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {I J : Type} [Finite J] [DecidableEq J]
variable {M X Y : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]

variable {l : FramedTwoSpheres I M} {p : FramedTwoSpheres J M} {D : I → M → twoSphere}

def sphereClasses (p : FramedTwoSpheres J M) : J → reducedH₂ M := fun j => sphereClass (coreSphere p j)

-- Geometric realization of the initial slide.
def RealizesAttachingSpheres (s : Trace M Y) (p : FramedTwoSpheres J M) :=
   ∃ g : UniformAttachingMaps J 2 3 Y,∃ u, ∃ a : FramedSurgery p g u, s = a.trace.withCylinder

def ClosedUnderSlides (s : Trace M Y) :=
  ∀ {p : FramedTwoSpheres J M}, RealizesAttachingSpheres s p → ∀ j k : J, j ≠ k →
     ∃ q, RealizesAttachingSpheres s q ∧
        sphereClasses q = update (sphereClasses p) j (sphereClasses p j + sphereClasses p k)

variable {s : Trace M Y} {t : Trace M X}

omit [DecidableEq J] [CompactSpace Y] in
lemma RealizesAttachingSpheres.admissibleAttachments (a : RealizesAttachingSpheres s p) :
    AdmissibleAttachingMaps p :=
  let ⟨_, _, b, _⟩ := a; b.sourceAdmissible

omit [DecidableEq J] in
lemma RealizesAttachingSpheres.reindex [Finite I] (a : RealizesAttachingSpheres s p)
    (e : I ≃ J) :
    RealizesAttachingSpheres s (fun i => p (e i)) := by
 obtain ⟨g, c, b, rfl⟩ := a
 exact ⟨_, _, b.reindex e, congr_arg Trace.withCylinder (b.reindex_trace e).symm⟩

lemma RealizesAttachingSpheres.negate_sphereClass (a : RealizesAttachingSpheres s p)
    (j : J) :
   ∃ q, RealizesAttachingSpheres s q ∧ sphereClasses q = update (sphereClasses p) j (-sphereClasses p j) := by
 obtain ⟨g, c, b, rfl⟩ := a
 let z := (splitLastAxis 2).reflect.transition (splitLastAxis 2)
 let h (k : J) := if k = j then z else LinearIsometryEquiv.refl ℝ _
 let l (_ : J) := LinearIsometryEquiv.refl ℝ (euclidean 2)
 refine ⟨_, ⟨_, _, b.reframe (e :=.refl _) (k' := constantIndex J 3) (h' := constantIndex J 2) h l, by rw [b.trace_reframe]⟩, funext fun k => ?_⟩
 change sphereClass (coreSphere p k ∘ sphereIsometry (h k)) = _
 by_cases v : k = j
 · obtain rfl := v
   simp [h, update_self, sphereClass_pre (continuousOn_univ.mp (b.sourceAdmissible.core_embeddingOn _).cont)
     (diffeo_sphereIsometry z).cont, z, degree_flip, sphereClasses]
 simp [v, h]; rfl

def RealizableColumns (D : I → M → twoSphere) (s : Trace M Y) (A : integerColumns I J) :=
  ∃ p, RealizesAttachingSpheres s p ∧ intersectionMatrix D p = A

lemma ClosedUnderSlides.closedUnderColumnOperations
  [Fintype I] [Fintype J] [DecidableEq I] [Nonempty M]
  (a : RealizesAttachingSpheres t l) (u : RealizesAttachingSpheres s p)
  (f : SphereExtensionProperty M 1)
  (c : TraceExtensionProperty 3 (t.reverse •• s))
  (v : SphereExtensionProperty ↥(openExterior l) 2)
  (m : ∀ i, NormalCollapse l i (D i))
  (step : ClosedUnderSlides (J := J) s) :
  ClosedUnderColumnOperations (RealizableColumns (J := J) D s) := by
 refine ⟨⟨_, p, u, rfl⟩,?_,?_,?_⟩
 · rintro _ ⟨q, ⟨_, _, d, rfl⟩, rfl⟩
   obtain ⟨_, _, b, rfl⟩ := a
   exact NormalCollapse.spansBasis_intersectionMatrix f b d c v m
 · rintro _ ⟨q, d, rfl⟩ j
   obtain ⟨r, h, e⟩ := d.negate_sphereClass j
   refine ⟨_, h,?_⟩
   unfold intersectionMatrix
   change (fun j i => degreeHom (D i) (sphereClasses r j)) = _
   rw [e]; ext k i
   by_cases w : k = j
   · simp only [w, update_self, map_neg]; rfl
   rw [update_of_ne w, update_of_ne w]; rfl

 · rintro _ ⟨q, d, rfl⟩ j k v
   obtain ⟨r, h, e⟩ := step d j k v
   refine ⟨_, h,?_⟩
   unfold intersectionMatrix
   change (fun j i => degreeHom (D i) (sphereClasses r j)) = _
   rw [e]; ext l i
   by_cases w : l = j
   · simp only [w, update_self, map_add]; rfl
   rw [update_of_ne w, update_of_ne w]; rfl

lemma ClosedUnderSlides.exists_framedDualData
  [Finite I] [DecidableEq I] [Nonempty M]
  (a : RealizesAttachingSpheres t l) (u : RealizesAttachingSpheres s p)
  (f : SphereExtensionProperty M 1)
  (c : TraceExtensionProperty 3 (t.reverse •• s))
  (v : SphereExtensionProperty ↥(openExterior l) 2)
  (w : SphereExtensionProperty ↥(openExterior p) 2)
  (o : ClosedUnderSlides (J := I) t)
  (d : ClosedUnderSlides (J := J) s) :
  ∃ D p, FramedDualData l p D ∧ RealizesAttachingSpheres s p := by
 let := Fintype.ofFinite I
 let := Fintype.ofFinite J
 choose D m using a.admissibleAttachments.exists_normalCollapse
 choose G g using u.admissibleAttachments.exists_normalCollapse
 obtain ⟨_, ⟨q, r, rfl⟩, e, h⟩ := (d.closedUnderColumnOperations a u f c v m).exists_reindexing_by_basis
      (o.closedUnderColumnOperations u a f (by simpa using c.rev) w g)
 exact ⟨_, _, ⟨a.admissibleAttachments, (r.reindex e).admissibleAttachments, m, h⟩, r.reindex e⟩

omit [DecidableEq J] in
lemma RealizesAttachingSpheres.transport_isotopy {U : Set M} {e : M ≃ₜ M}
  (u : RealizesAttachingSpheres s p) (k : IsAmbientIsotopyEnd e U) :
  RealizesAttachingSpheres s (mapAttachingFamily e p) :=
   let ⟨_, _, b, w⟩ := u
   ⟨_, _, _, w.trans (preserves_trace b k (IsAmbientIsotopyEnd.refl univ)).symm⟩

variable [Finite I] [DecidableEq I] {p : FramedTwoSpheres I M}

omit [CompactSpace M] [Finite I] in
lemma FramedDualData.transport_isotopy {U : Set M} {e : M ≃ₜ M}
  (a : FramedDualData l p D) (k : IsAmbientIsotopyEnd e U) :
  FramedDualData l (mapAttachingFamily e p) D :=
   ⟨a.leftAdmissible, a.rightAdmissible.cast k.diffeo, a.normalCollapse, fun j => by
        unfold intersectionMatrix
        have r := congr_arg (· sphereGenerator)
           (inducedMapH₂_homotopicOn ((k.homotopicOn.weaken Subset.rfl Subset.rfl (empty_subset _)).front
              (a.rightAdmissible.core_embeddingOn j).cont (mapsTo_univ _ _)))
        change sphereClass (coreSphere p j) = sphereClass (coreSphere (mapAttachingFamily e p) j) at r
        rw [←r]; exact a.basisMatrix j⟩

lemma FramedDualData.exists_algebraicallyDual
  (a : FramedDualData l p D)
  (u : RealizesAttachingSpheres s p)
  (d : HasDimension M 4) :
  ∃ p, AlgebraicallyDual l p D ∧ RealizesAttachingSpheres s p := by
 obtain ⟨_, _, _, k, t⟩ := (a.rightAdmissible.transverse_core_spheres a.leftAdmissible).exists
 refine ⟨_, ⟨a.transport_isotopy k, d, fun i j x y e => (t j i y x ?_ e.symm).swap⟩, u.transport_isotopy k⟩
 rw [height_euclideanSphere 3 x, height_euclideanSphere 3 y, d]

end DifferentialTopology.Handles

end

end

end OAI
