module

public import OAI.DifferentialTopology.Handles.SurfacePatches
public import OAI.DifferentialTopology.AvoidancePaths

/-! Paths and neighborhoods in product patches around a codimension-two sheet. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {U : Set X} {G : Type} [Group G] {H : (timeParameter → X) → G}

variable {W V : Set X} {x y : X} {f : coordinatePlane×coordinatePlane → X} {A B : Set coordinatePlane}
lemma IsProductPatch.joinedIn_inter (m : IsProductPatch U W)
   (a : x ∈ U ∩ W) (b : y ∈ U ∩ W) :
   JoinedIn (U ∩ W) x y := by
   obtain ⟨A, B, f, n, rfl⟩ := m
   obtain ⟨q, p⟩ := n.exists_patchInverse
   have t := p.reversed a
   have v := p.reversed b
   have w : IsPathConnected (puncturedProduct A B) :=
     (n.convexBase.isPathConnected ⟨_, t.1⟩).prod
       (CountablyParametrized.isPathConnected_complement ((countable_singleton (0 : coordinatePlane)).countablyParametrized (n := 0))
         (m := 2) localDim_coordinatePlane (by decide) n.openFiber
         ⟨⟨_, n.containsZero⟩, n.convexFiber.isPreconnected⟩)
   have z := ((w.joinedIn _ t _ v).map (n.diffeoOn.cont.mono puncturedProduct_sub)).mono
        (image_subset_iff.mpr n.image)
   rwa[(p.rightInverse x a.2).toLeftInverseGerm.leftInverse_apply, (p.rightInverse _ b.2).toLeftInverseGerm.leftInverse_apply] at z

lemma ProductPatch.infinite_diff (n : ProductPatch f U A B) (u : A.Nonempty) :
    (patchImage f A B \ U).Infinite := by
   let h := fun y => f (y, 0)
   have j : InjOn h A := fun x i y j e => congr_arg Prod.fst (n.diffeoOn.injOn ⟨i, n.containsZero⟩ ⟨j, n.containsZero⟩ e)
   obtain ⟨x, r⟩ := u
   refine ((infinite_of_mem_nhds x (n.openBase.mem_nhds r)).image j).mono ?_
   rintro _ ⟨w, r, rfl⟩
   exact ⟨⟨_, ⟨r, n.containsZero⟩, rfl⟩, (n.zeroSection_iff _ ⟨r, n.containsZero⟩).2 rfl⟩

lemma IsProductPatch.infinite_diff (n : IsProductPatch U W) (a : W.Nonempty) :
    (W\U).Infinite := by
   obtain ⟨A, B, f, m, rfl⟩ := n
   obtain ⟨_, ⟨_, t, _⟩⟩ := a
   exact m.infinite_diff ⟨_, t.1⟩

variable {z : coordinatePlane}

lemma patchData_of_chart (a : LocalDiffeoAt f (z, 0))
    (e:∀ᶠq in 𝓝 (z,0),f q∉U ↔ q.2=0)
    (v : V ∈ 𝓝 (f (z, 0))) :
    ∃ A B, A ∈ 𝓝 z ∧ ProductPatch f U A B ∧ patchImage f A B ⊆ V := by
  obtain ⟨P, r, j⟩ := a.toImmersionAt.inj
  obtain ⟨u,n,i⟩:=Metric.mem_nhds_iff.mp ((a.near.and (show ∀ᶠt in 𝓝 (z,0),t∈P from r)).and
     (e.and (a.smoothAt.continuousAt.eventually v)))
  have w : ball z u ×ˢ ball (0 : coordinatePlane) u ⊆ ball (z, 0) u := fun _ t => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact t
  refine ⟨_, _, ball_mem_nhds z n, ⟨isOpen_ball, isOpen_ball, convex_ball _ _, convex_ball 0 u,
    mem_ball_self n, ⟨fun x m => (i (w m)).1.1, j.mono (fun _ m => (i (w m)).1.2)⟩,
    fun _ m => (i (w m)).2.1⟩, image_subset_iff.2 fun _ m => (i (w m)).2.2⟩

lemma IsProductPatch.shrink (m : IsProductPatch U W) (u : x ∈ W) (h : x ∉ U) (v : V ∈ 𝓝 x) :
   ∃ T, IsProductPatch U T ∧ x ∈ T ∧ T ⊆ V := by
  obtain ⟨A, B, f, n, rfl⟩ := m
  obtain ⟨⟨z, w⟩, i, rfl⟩ := u
  obtain rfl : w = 0 := (n.zeroSection_iff _ i).1 h
  obtain ⟨C, D, r, s, a⟩ := patchData_of_chart (n.diffeoOn.localDiffeoAt _ i)
     ((show ∀ᶠq in 𝓝 (z,0),q∈A×ˢB from (n.openBase.prod n.openFiber).mem_nhds i).mono fun w j=>n.zeroSection_iff w j)
     v
  exact ⟨_, s.productPatch, ⟨_, ⟨mem_of_mem_nhds r, s.containsZero⟩, rfl⟩, a⟩

end DifferentialTopology.Handles

end

end

end OAI
