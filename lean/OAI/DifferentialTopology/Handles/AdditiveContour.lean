module

public import OAI.DifferentialTopology.Handles.SheetOrientations

/-!
For abelian path transport, the value on the boundary of a rectangle is the product of the local
meridian values at its punctures.
-/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {U : Set X} {G : Type} [CommGroup G] {H : (timeParameter → X) → G}

omit [SmoothRetract X] in lemma rectangle_holonomy_eq_prod
  {x y : Interval} {K : Finset coordinatePlane} {n : coordinatePlane → G} {f : coordinatePlane → X}
  (h : IsPathTransport U H) (c : ContinuousOn f (rectangle x y))
  (p : PuncturedRectangle (f ⁻¹' U) K x y)
  (a:∀z∈K,∀ᶠr in 𝓝[>]0,H (f∘localSquareLoop z r)=n z):
  H (f ∘ rectangleLoop x y) =∏z ∈ K, n z := by
   have t : DisjointProductRule K (fun L => {∏z ∈ L, n z}) :=
      ⟨by simp, fun _ _ j l r => by simp[Finset.prod_union j, mem_singleton_iff.mp l, mem_singleton_iff.mp r]⟩
   have w : f (lowerLeft x y) ∈ U := by rw[←rectangleLoop_zero]; exact p.admissibleBoundary.compactOpenNhds.mapsInto 0
   have u := rectangle_holonomy_mem h c p t (fun z i => (a z i).mono fun _ v _ _ => by
      simp [MulAut.conj_apply, mul_inv_cancel_comm, v]) _ (h.one_mem w)
   simpa using u

lemma inessentialIn_near {x : X} (o : U ∈ 𝓝 x) :
 ∃ W ∈ 𝓝 x, InessentialIn U W := by
 let g : ℝ×X → X := fun p => interpolatePoints p.1 x p.2
 have l (t : ℝ) : SmoothAt g (t, x) := by
   exact (SmoothAt.fst (t, x) |>.mk (SmoothAt.const _ x) |>.mk (SmoothAt.snd _)).thenComp (mix_smoothAt _ _)
 have v:∀ᶠy in 𝓝 x,∀t∈timeInterval,SmoothAt g (t,y)∧g (t,y)∈U:=
    isCompact_Icc.eventually_uniform_on_compact (fun t _ => ((continuous_swap.tendsto (x, t)).eventually)
       ((l t).eventually.and ((l t).continuousAt.eventually (by rw [show g (t,x)=x by simp [g]];exact (show ∀ᶠp in 𝓝 x,p∈U from o)))))
 obtain ⟨W, d, s⟩ := v.exists_mem
 have z : HomotopicOn (fun _ => x) id W U :=
    ⟨g, ⟨fun a i => (s _ i.2 _ i.1).1.continuousAt.continuousWithinAt,
       fun _ i => (s _ i.2 _ i.1).2, by simp [EqOn, g], by simp [EqOn, g], by simp⟩⟩
 refine ⟨W, d, fun {_ _} _ h _ i e =>?_⟩
 obtain ⟨a, _, j⟩ := Quiver.conjugate_of_homotopy h z.swap i e.symm
 simpa[comp_def, h.const _ (mem_of_mem_nhds o)] using j

lemma prod_meridian_eq_one
  {K : Finset coordinatePlane} {n : coordinatePlane → G} {f : coordinatePlane → X} {x : X}
  (h : IsPathTransport U H) (c : Continuous f)
  (p :∀ x, x ∈ K ↔ f x ∉ U)
  (t : Tendsto f (cocompact coordinatePlane) (𝓝 x)) (i : U ∈ 𝓝 x)
  (a:∀z∈K,∀ᶠr in 𝓝[>]0,H (f∘localSquareLoop z r)=n z):
  (∏z ∈ K, n z) = 1 := by
  obtain ⟨W, w, q⟩ := inessentialIn_near i
  obtain ⟨T, l, b⟩ := mem_cocompact.mp (t w)
  let A := T ∪ (K : Set coordinatePlane)
  obtain ⟨u, j⟩ := ((l.union K.finite_toSet.isCompact).isBounded.subset_ball (0 : coordinatePlane))
  let r := max u 1
  have y : 0<r := zero_lt_one.trans_le (le_max_right ..)
  let z := centeredInterval 0 r y
  have m : A ⊆ openRectangle z z := fun x k => by
    have L := ball_subset_ball (le_max_left u 1) (j k)
    rw[mem_ball, Prod.dist_eq, max_lt_iff] at L
    simpa only [openRectangle, z, round_interior] using (show x ∈ ball (0 : ℝ) r ×ˢ ball (0 : ℝ) r from L)

  have g : PuncturedRectangle (f ⁻¹' U) K z z :=
    ⟨fun _ n => m (.inr n), fun _ n => not_not.mp (mt (p _).2 n.2)⟩
  rw [←rectangle_holonomy_eq_prod h c.continuousOn g a]
  exact q H h ((rectangleLoop_rectangleBoundary z z).comp c.continuousOn
       (fun _ n => b (fun i => n.2 (m (.inl i)))))
       (by simp[rectangleLoop_zero, rectangleLoop_one])

end DifferentialTopology.Handles

end

end

end OAI
