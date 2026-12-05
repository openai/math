module

public import OAI.GeometricTopology.SmoothEmbedding.SupportedMotion
public import Mathlib.Geometry.Manifold.PartitionOfUnity

namespace OAI

@[expose] public section

namespace GeometricTopology.SmoothEmbedding
open Set Function Metric Filter Topology TopologicalSpace Manifold
open scoped NNReal ContDiff Manifold
set_option autoImplicit false
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K U : Set E}

/-- Both compact support and a full neighborhood shut on. -/
theorem exists_smooth_cutoff (k : IsCompact K) (u : IsOpen U) (d : K ⊆ U) :
    ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧ tsupport b ⊆ U ∧ HasCompactSupport b ∧
      (∀ᶠ x in 𝓝ˢ K, b x=1) ∧ ∀x,b x∈ Icc 0 1 := by
 obtain ⟨V, h, v, t, a⟩ := exists_open_between_and_isCompact_closure k u d
 obtain ⟨b, j, w, s⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n :=⊤) 𝓘(ℝ, E) k.isClosed (h.interior_eq.symm ▸ v)
 have B : tsupport (⇑b) ⊆ closure V := closure_mono fun x f => Classical.byContradiction (fun t => f (w x t))
 exact ⟨b, b.contMDiff.contDiff, B.trans t, a.of_isClosed_subset (isClosed_tsupport _) B, j, s⟩

namespace SmoothNear
variable {x : E} {f g : E → F} {b : E → ℝ}
omit [FiniteDimensional ℝ E] in
lemma add (h : SmoothNear f x) (j : SmoothNear g x) : SmoothNear
    (fun x => f x+g x) x := by filter_upwards [h, j] with y h j; exact ContDiffAt.add h j
omit [FiniteDimensional ℝ E] in
lemma sub (h : SmoothNear f x) (j : SmoothNear g x) : SmoothNear
    (fun x => f x-g x) x := by filter_upwards [h, j] with y h j; exact ContDiffAt.sub h j
omit [FiniteDimensional ℝ E] in
lemma smul (h : SmoothNear b x) (j : SmoothNear g x) : SmoothNear
    (fun x => b x • g x) x := by filter_upwards [h, j] with y h j; exact ContDiffAt.smul h j
end SmoothNear

lemma exists_smooth_near_compact (k : IsCompact K) {g : E → F} (u : ∀ x ∈ K, SmoothNear g x) :
    ∃ f, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝ˢ K] g := by
 obtain ⟨b, h, d,-, w,-⟩ := exists_smooth_cutoff k (U := {x| SmoothNear g x}) (isOpen_iff_mem_nhds.mpr (fun x h => (show SmoothNear g x from h).neighborhood)) (fun x => u x)
 refine ⟨fun x => b x • g x, SmoothNear.contDiff (fun x =>?_), w.mono (fun x e => by change b x • g x = _; rw [e, one_smul])⟩
 by_cases H : x ∈ tsupport b; exact (SmoothNear.of h).smul (d H)
 apply (SmoothNear.of (f := fun _ => (0 : F)) contDiff_const).congr_eventuallyEq; filter_upwards [(isClosed_tsupport b).compl_mem_nhds H] with t w; simp [image_eq_zero_of_notMem_tsupport w]
/-- Curves known to have germs of a function *on K* admit a smooth extension. Don't need K a manifold. -/
theorem exists_smooth_extension (k : IsCompact K) {f : E → F}
    (h : ∀ x∈K, ∃ g, SmoothNear g x ∧ g =ᶠ[𝓝[K] x] f) : ∃ g, ContDiff ℝ ∞ g ∧ EqOn g f K := by
 classical
 choose g U xs hd w ox using show ∀ x : K, ∃ (g : E → F) (U : Set E),
    x.val ∈ U ∧ (∀ z ∈ U, SmoothNear g z) ∧ EqOn g f (U ∩ K) ∧ IsOpen U from fun ⟨x, x'⟩ => by
      obtain ⟨g,d,H⟩:=h x x'; have B : ∀ᶠ y in 𝓝 x, SmoothNear g y ∧ (y∈K→g y=f y) := d.neighborhood.and
        (eventually_nhdsWithin_iff.mp H)
      obtain ⟨u, u', v, r⟩ := _root_.mem_nhds_iff.mp B; exact ⟨g, u, r, fun _ k => (u' k).1, fun _ l => (u' l.1).2 l.2, v⟩
 choose v p n y z using fun x : K => exists_open_between_and_isCompact_closure isCompact_singleton (ox x) (singleton_subset_iff.mpr (xs x))
 obtain ⟨r, H⟩ := k.elim_finite_subcover v p (fun x u => mem_iUnion.mpr ⟨⟨x, u⟩, n ⟨x, u⟩ rfl⟩)
 suffices a : ∀ i : Finset K, ∃ q : E → F, ContDiff ℝ ∞ q ∧ ∀ t ∈ i, EqOn q f (v t ∩ K) by
   obtain ⟨q, w, a⟩ := a r; exact ⟨q, w, fun x t => by obtain ⟨f, m, b⟩ := mem_iUnion₂.mp (H t); exact a _ m ⟨b, t⟩⟩
 intro i; induction i using Finset.induction_on with
 | empty => exact ⟨fun _ => 0, contDiff_const, by simp⟩
 | @insert x i d IH =>
   obtain ⟨q, a, B⟩ := IH
   obtain ⟨b, b', u,-, z0,-⟩ := exists_smooth_cutoff (z x) (ox x) (y x)
   refine ⟨fun e => q e+b e • (g x e-q e),?_,?_⟩
   · apply SmoothNear.contDiff; intro e; by_cases H : e ∈ tsupport b
     · exact (SmoothNear.of a).add ((SmoothNear.of b').smul ((hd x _ (u H)).sub (SmoothNear.of a)))
     apply (SmoothNear.of a).congr_eventuallyEq; filter_upwards [(isClosed_tsupport b).compl_mem_nhds H] with t w; simp [image_eq_zero_of_notMem_tsupport w]
   intro t l e k
   rcases Finset.mem_insert.mp l with rfl|l; · change q e+_ = _; rw [z0.self_of_nhdsSet _ (subset_closure k.1), w _ ⟨y _ (subset_closure k.1), k.2⟩]; simp
   by_cases H : e ∈ tsupport b
   · change q e+_ = _; rw [w x ⟨u H, k.2⟩, B _ l k]; simp
   simp [image_eq_zero_of_notMem_tsupport H, B _ l k]

end
end GeometricTopology.SmoothEmbedding

end

end OAI
