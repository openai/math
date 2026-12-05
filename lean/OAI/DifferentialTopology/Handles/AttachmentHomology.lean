module

public import OAI.DifferentialTopology.Handles.MayerVietoris

namespace OAI

@[expose] public section

/-! A class killed by an attachment lives on the patch. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {L X Y W : Type}
 [TopologicalSpace L]
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]

variable {a : L → X} {b : L → Y} {i : X → W} {j : Y → W} [CompactSpace L]

omit [T2Space X] [CompactSpace W] in
theorem CompactPushout.kernel_supported_on_attachment (p : CompactPushout a b i j)
   {r : Y → L} (d : LeftInverse r b) (t : ∀ z, ∀ᶠy in 𝓝 (b z), ContinuousAt r y)
   {x : reducedH₂ X} (e : inducedMapH₂ i x = 0) :
 ∃ l : reducedH₂ L, inducedMapH₂ a l = x := by
 obtain ⟨V, v, w, h⟩ := (isCompact_range p.rightInterface.continuous).exists_compact_nhdsSet_forall
     (p := fun y => ContinuousAt r y) (by rintro _ ⟨u, rfl⟩; exact t u)
 let K := range i ∪ (j '' V)
 let m (x : X) : K := ⟨i x,.inl (mem_range_self _)⟩
 let n (y : V) : K := ⟨j y.val,.inr (mem_image_of_mem _ y.prop)⟩
 let b' z : V := ⟨b z, subset_of_mem_nhdsSet w (mem_range_self _)⟩
 have g : CompactPushout a b' m n := by
   refine ⟨⟨p.leftInjection.codRestrict (fun z => (m z).prop), ((ContinuousInjection.subtype V).join p.rightInjection).codRestrict (fun y => (n y).prop),?_⟩,
      p.leftInterface, p.rightInterface.codRestrict (fun z => (b' z).prop),?_⟩
   · intro x y; rw [Subtype.ext_iff]
     exact (p.intersection x y.val).trans (exists_congr fun z => and_congr_right fun _ => (Subtype.ext_iff (a1 := b' z) (a2 := y)).symm)
   rintro ⟨z, ⟨x, rfl⟩|⟨y, w, rfl⟩⟩
   · exact .inl ⟨x, rfl⟩
   exact .inr ⟨⟨_, w⟩, rfl⟩
 have u : univ ⊆ interior K ∪ interior (range j) := by
    intro z _
    by_cases a' : z ∈ range i
    · refine .inl (mem_interior_iff_mem_nhds.mpr ?_)
      let O := j '' (interior V)ᶜ
      have c : IsOpen Oᶜ := (p.rightInjection.isClosedEmbedding.isClosedMap _ isOpen_interior.isClosed_compl).isOpen_compl
      obtain ⟨x, rfl⟩ := a'
      apply mem_of_superset (c.mem_nhds ?_)
      · intro y e
        obtain k|⟨z, rfl⟩ := p.cover y
        · exact .inl k
        have : z ∈ interior V :=
          by_contra fun f => e (mem_image_of_mem j f)
        exact .inr (mem_image_of_mem _ (interior_subset this))
      rintro ⟨y, w', l⟩
      obtain ⟨z, _, rfl⟩ := (p.intersection _ _).mp l.symm
      exact w' ((mem_interior_iff_mem_nhds.mpr
               (nhds_le_nhdsSet (mem_range_self _) w)))
    exact .inr (interior_maximal (fun y m => (p.cover y).resolve_left m)
       p.leftInjection.isClosedEmbedding.isClosed_range.isOpen_compl a')
 have : CompactSpace V := isCompact_iff_compactSpace.mp v
 obtain ⟨F, c, l, r'⟩ := g.paste (p := id) (q := a ∘ r ∘ Subtype.val) continuous_id
      (p.leftInterface.continuous.comp (continuous_iff_continuousAt.mpr
         fun y => (h _ y.prop).comp continuous_subtype_val.continuousAt))
      (fun z => congr_arg a (d z).symm)
 obtain ⟨s, k⟩ := lift_kernel_class_to_overlap (X :=↥K) IsEmbedding.subtypeVal (B := range j)
      (by simpa [Subtype.range_val (s := K)] using u)
      (x := inducedMapH₂ m x) ((inducedMapH₂_comp g.leftInjection.continuous continuous_subtype_val x).trans e)

 let B : Set K := Subtype.val ⁻¹' range j
 have q (z : B) : z.val ∈ range n := by
    obtain ⟨x, y⟩|w := g.cover z.val
    · obtain ⟨b, w⟩ := z.prop
      obtain ⟨t, rfl, _⟩ := (p.intersection x b).mp ((congr_arg Subtype.val y).trans w.symm)
      exact ⟨b' t, (g.eqn t).symm.trans y⟩
    exact w
 choose A H using q
 have hc : Continuous A := g.rightInjection.isClosedEmbedding.isEmbedding.continuous_iff.mpr
   (by rw [show n ∘ A = Subtype.val from funext H]; exact continuous_subtype_val)
 let t := r ∘ Subtype.val ∘ A
 have t' : Continuous t := continuous_iff_continuousAt.mpr fun z =>
   (h _ (A z).prop).comp (f := Subtype.val ∘ A) (continuous_subtype_val.comp hc).continuousAt
 have y : a ∘ t = F ∘ Subtype.val := funext fun b =>
   (r' (A b)).symm.trans (congr_arg F (H b))
 refine ⟨inducedMapH₂ t s,?_⟩
 rw [inducedMapH₂_comp t' p.leftInterface.continuous, y,← inducedMapH₂_comp continuous_subtype_val c, k, inducedMapH₂_comp g.leftInjection.continuous c,
     show F ∘ m = id from funext l, inducedMapH₂_id x]

end DifferentialTopology.Handles

end

end

end OAI
