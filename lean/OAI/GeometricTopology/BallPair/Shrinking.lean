module

public import OAI.GeometricTopology.Shrinking.BallMaps

namespace OAI

@[expose] public section

namespace GeometricTopology
open Set Function Topology TopologicalSpace Metric Filter
set_option autoImplicit false
noncomputable section

namespace BallPair
variable {X : Type*} [TopologicalSpace X] [T2Space X]
 {U V : Set X} {n : ℕ}
theorem subtype (d : BallPair n U V) : BallPair n (univ : Set (↥U)) (Subtype.val ⁻¹' V) := by
  let := isCompact_iff_compactSpace.mp d.compact
  let T := CompactGraph.ofInjection (isCompact_univ (X :=↥U)) Subtype.val continuous_subtype_val.continuousOn
    (by simp : Subtype.val '' (univ : Set (↥U)) = U) Subtype.val_injective.injOn
  refine d.copy (subset_univ _) T.symm (T.matchesSymm ?_)
  rintro x y k; obtain ⟨v, rfl⟩ := CompactGraph.ofInjection_iff.mp (show T.rel x y from k); rfl
end BallPair

namespace Shrinking
variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
 {A B R : Set Y} {n : ℕ}

omit [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y] in
lemma eq_of_same_fiber {f : X → Y} {x y} (h : f x = f y) (k : f x ∉ nonsingletonFibers f) : x = y :=
  Classical.byContradiction fun e => k ⟨x, y, rfl, h.symm, e⟩

omit [CompactSpace Y] in
/-- A variant of the relative ball theorem where f already homeomorphically covers the
complement of the retained ball. E.g. use this to preserve a piece of the attaching collar in
the shrinking argument instead of working with open Casson handles. -/
theorem approximable_rel_of_decomposition (f : X → Y) (d : Surjective f) (c : Continuous f)
    (p : HasNullFibers f) (v : IsNowhereDense (nonsingletonFibers f))
    (H : IsClosed R) (a : Aᶜ ⊆ R) (b : B ⊆ R) (u : Disjoint (nonsingletonFibers f) R)
    (x : BallPair n (f ⁻¹' A) (f ⁻¹' B)) (y : BallPair n A B) : ApproximableByHomeomorphisms f R := by
  let s : Set X := f ⁻¹' A
  let l : s → A := Set.MapsTo.restrict f s A (mapsTo_preimage ..)
  let := isCompact_iff_compactSpace.mp x.compact; let := isCompact_iff_compactSpace.mp y.compact
  have w : Surjective l := by
    rintro ⟨x, a⟩; obtain ⟨z, rfl⟩ := d x; exact ⟨⟨z, a⟩, rfl⟩
  have j : Subtype.val '' nonsingletonFibers l ⊆ nonsingletonFibers f := by
    rintro _ ⟨u, ⟨x, y, k, H, e⟩, rfl⟩
    exact ⟨_, _, (show f x.val = u.val from congrArg Subtype.val k),
      (show f y.val = u.val from congrArg Subtype.val H), mt Subtype.ext e⟩
  -- CAREFUL: NWD restricted to CLOSED A may fail if closure hits boundary B; need show near singular using interior R exterior.
  have J : IsNowhereDense (nonsingletonFibers l) := by
    rw [isNowhereDense_iff_forall_notMem_nhds]
    intro z t k
    have m := j (mem_image_of_mem Subtype.val t)
    have e : closure (nonsingletonFibers f) ∉ 𝓝 z.val := isNowhereDense_iff_forall_notMem_nhds.mp v z.val m
    have o : A ∈ 𝓝 z.val := mem_of_superset (H.isOpen_compl.mem_nhds (disjoint_left.mp u m))
      (by simpa using compl_subset_compl.mpr a)
    apply e
    have g : Subtype.val '' closure (nonsingletonFibers l) ∈ 𝓝 z.val := by
      rw [← nhdsWithin_eq_nhds.mpr o, ← map_nhds_subtype_val]; exact image_mem_map k
    exact mem_of_superset g ((image_closure_subset_closure_image continuous_subtype_val).trans (closure_mono j))
  let R' : Set A := Subtype.val ⁻¹' R
  have D : Disjoint (nonsingletonFibers l) R' := disjoint_left.mpr (fun x t i => disjoint_left.mp u
    (j (mem_image_of_mem Subtype.val t)) i)
  let T' : QuotientWithNullFibers ((Subtype.val : s → X) ⁻¹' (f ⁻¹' B)) ((Subtype.val : A → Y) ⁻¹' B) := {
    q := l
    cont := (c.comp continuous_subtype_val).subtype_mk _
    surj := w
    boundary_preimage := rfl
    nowhereDense := J
    boundary_singleton := D.symm.mono_left (preimage_mono b)
    null_fibers ε h := by
      refine Finite.subset ((p ε h).preimage Subtype.val_injective.injOn) ?_
      rintro y ⟨x, a, b, r, k⟩
      exact ⟨x.val, a.val, congrArg Subtype.val b, congrArg Subtype.val r, k⟩ }
  intro ε g
  obtain ⟨h, v, r⟩ := ball_to_ball x.subtype y.subtype T' (K := R') (H.preimage continuous_subtype_val) D ε g
  let e : CompactGraph s A := CompactGraph.ofImages (isCompact_univ (X :=↥s)) Subtype.val (Subtype.val ∘ h) continuous_subtype_val.continuousOn
    (continuous_subtype_val.comp h.continuous).continuousOn (by simp)
    (by rw [image_comp, image_univ, h.surjective.range_eq]; simp) (fun _ _ _ _ =>
      Subtype.val_injective.eq_iff.trans (Subtype.val_injective.comp h.injective).eq_iff.symm)
  let k := CompactGraph.ofInjection ((H.preimage c).isCompact) f c.continuousOn (image_preimage_eq R d) (fun x t y _ h =>
    eq_of_same_fiber h (disjoint_right.mp u t))
  have i (x : X) (y : Y) (w : e.rel x y) : f x ∈ R ∨ y ∈ R → f x = y := by
    rintro z; obtain ⟨u, t, rfl, rfl⟩ := w
    change f (↑u) = (h u).val
    rcases z with z|z; exact (congrArg Subtype.val (v u z)).symm
    obtain ⟨x, r⟩ := T'.surj (h u)
    obtain rfl : x = u := h.injective ((v _ (r.symm ▸ (show h u ∈ R' from z))).trans r)
    exact congrArg Subtype.val r
  have d0 : e.Agrees k := by
    intro x y z w t u
    obtain ⟨h, rfl⟩ := CompactGraph.ofInjection_iff.mp u
    constructor
    · rintro rfl; exact (i _ _ t (Or.inl h)).symm
    rintro rfl
    obtain g : f x = f z := i _ _ t (Or.inr h)
    apply Eq.symm; exact eq_of_same_fiber g.symm (disjoint_right.mp (show Disjoint _ _ from ‹Disjoint (nonsingletonFibers f) R›) h)
  have T : A ∪ R = univ := eq_univ_of_forall (fun x => or_iff_not_imp_left.mpr (fun d => a d))
  let b := (e.glueUnion k d0).cast (show s ∪ _ = univ from (preimage_union ..).symm.trans (T.symm ▸ preimage_univ)) T
  let B := ((Homeomorph.Set.univ _).symm.trans b.map).trans (Homeomorph.Set.univ _)
  refine ⟨B, fun u h => b.map_eq (x := ⟨u, mem_univ _⟩) (Or.inr (show k.rel u (f u) from
    CompactGraph.ofInjection_iff.mpr ⟨h, rfl⟩)), fun x => ?_⟩
  rcases (show (e.glueUnion k d0).rel x (B x) from b.graph_map ⟨x, mem_univ _⟩) with j|q
  · obtain ⟨v, t, f, l⟩ := j
    rw [← l, ← f]; exact r v
  rw [(CompactGraph.ofInjection_iff.mp q).2, dist_self]; exact g
end Shrinking
end
end GeometricTopology

end

end OAI
