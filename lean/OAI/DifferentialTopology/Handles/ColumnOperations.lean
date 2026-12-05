module

public import OAI.DifferentialTopology.Handles.ChangeGenerators
public import OAI.DifferentialTopology.Handles.MiddleReduction

/-! Handle slides implement elementary column operations on the intersection matrix of the attaching spheres. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {M Y : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]

variable [Nonempty M] {s : Trace M Y}
 {I J : Type} [Finite I] [Finite J]

lemma TwoAttachmentTrace.realizes_column_addition
 [DecidableEq J]
 (h : HasDimension M 4) (w : SphereExtensionProperty M 1)
 {L : FramedTwoSpheres I M} {P : FramedTwoSpheres J M}
 (a : TwoAttachmentTrace s L P) (i : I) (j : J) :
    ∃L' P', TwoAttachmentTrace s L' P' ∧ sphereClasses L'=sphereClasses L ∧
       sphereClasses P'= update (sphereClasses P) j (sphereClasses P j+sphereClasses L i) := by
 obtain ⟨f, g, m, a, rfl⟩ := a
 obtain ⟨Z, l, c, r, p, _, t, u, _, y⟩ := a.split_first (fun _ => by norm_num [constantIndex])
 have z': HasDimension (↥Z) 4 := r.preserves_dimension h fun _ => by norm_num [constantIndex]
 have z1 := r.connected h z' w.isPathConnected.isConnected (by decide) (by decide)
 have : ConnectedSpace (↥Z) := connectedSpace_iff_univ.2 z1
 have : PathConnectedSpace (↥Z) :=.of_locallyPathConnectedSpace
 have z2 := sphereExtension_one_of_joined (X :=↥Z) PathConnectedSpace.joined
 have z : Disjoint (coreImages p) (coreImages l) :=
    u.targetDisjoint.symm.disj.mono (pivot_surjectiveDifferential _) (pivot_surjectiveDifferential _)
 obtain ⟨e, R, H, s⟩ := exists_ambientSlide t.sourceAdmissible r.targetAdmissible i j z z2 z'
 obtain ⟨d, b, inv, _⟩ := r.swap
 have B : RealizesAttachingSpheres t.trace.withCylinder p := ⟨_, _, t, rfl⟩
 have z0 : coreImages (mapAttachingFamily e p) = e '' coreImages p := by
    apply compl_injective
    rw [←image_compl_eq e.bijective]
    exact (openExterior_cast _ _).symm
 obtain ⟨L', P', n, k, v⟩ := TwoAttachmentTrace.exists_transported_attachments r (B.transport_isotopy s.ambientIsotopy) inv b
       (by rw[z0]; exact s.disjointIntersection)
 have U := u.swap b inv
 refine ⟨L', P',?_, by unfold sphereClasses; rw[k], funext fun x => ?_⟩
 · rw[y, r.commutesWithCylinder.mul_withCylinder]; exact n
 have v' : sphereClasses P' x = sphereClass (d ∘ ⇑e ∘ coreSphere p x) := congr_arg _ (v x)
 by_cases m : x = j
 · rw[m] at v' ⊢
   rw[update_self, v', s.sphereClass_slide b, U.map_coreSphere j]
   rfl
 rw[update_of_ne m, v', s.fixesOthers x m, U.map_coreSphere]; rfl

variable [DecidableEq I]

lemma closedUnderSlides (h : HasDimension M 4) (w : SphereExtensionProperty M 1) :
    ClosedUnderSlides (J := I) s := by
 intro p v j i n
 let b : I → Prop := (·= i)
 let _ : DecidablePred b := inferInstanceAs <| DecidablePred (·= i)
 let L : FramedTwoSpheres (Subtype b) M := fun u => p u.val
 let X := Subtype (fun x =>¬b x)
 let P : FramedTwoSpheres X M := fun u => p u.val
 let e := Equiv.sumCompl b
 have v': combineSphereFamilies L P = (fun t => p (e t)) := by ext (_|_) <;>rfl
 have x : TwoAttachmentTrace s L P := TwoAttachmentTrace.iff_realizesAttachingSpheres.mpr (by rw[v']; exact v.reindex e)

 let k : X := ⟨j, n⟩
 obtain ⟨L', P', z, w1, w2⟩ := x.realizes_column_addition h w ⟨i, rfl⟩ k
 let q := combineSphereFamilies L' P'
 refine ⟨_, (TwoAttachmentTrace.iff_realizesAttachingSpheres.mp z).reindex e.symm,?_⟩
 ext y
 obtain ⟨l|l, rfl⟩ := e.surjective y
 · change sphereClasses q (e.symm _) = _
   rw[e.symm_apply_apply, update_of_ne (show e (.inl l) ≠ j from fun h => n (h.symm.trans l.2))]
   exact congrFun w1 l
 change sphereClasses q (e.symm _) = _
 rw[e.symm_apply_apply]
 change sphereClasses P' l = _
 rw[w2]
 by_cases n : l = k
 · rw[n, update_self, show e (.inr k) = j from rfl, update_self]
   rfl
 rw[update_of_ne n, update_of_ne
    (fun h : e (.inr l) = j => n (Subtype.ext h))]
 rfl

theorem handle_slide_principle : HandleSlidePrinciple := fun _ _ => closedUnderSlides ‹_› ‹_›

end DifferentialTopology.Handles

end

end

end OAI
