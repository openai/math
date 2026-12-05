module

public import OAI.DifferentialTopology.CompactOpen
public import OAI.GeometricTopology.SmoothEmbedding.ClosedSets
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Smooth interpolation and extension preserving a prescribed germ on a closed set. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y E : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {K L U : Set X}

/-- A smooth, compactly supported weight with values in the unit interval. -/
structure SmoothCutoff (b : X → ℝ) : Prop where
 smoothAt : ∀ x, SmoothAt b x
 values : ∀ x, b x ∈ Icc 0 1
 compactSupport : HasCompactSupport b

lemma exists_smooth_cutoff (k:IsCompact K){p:X→Prop}(e:∀x∈K,∀ᶠ y in 𝓝 x,p y) :
    ∃b:X→ℝ, SmoothCutoff b ∧ (∀ᶠx in 𝓝ˢ K,b x=1) ∧ ∀x∈tsupport b,p x:=by
 obtain ⟨V, m, o, d⟩ := mem_nhdsSet.mp (eventually_nhdsSet_iff_forall.mpr e)
 obtain ⟨W, w, q, c, l⟩ := exists_open_between_and_isCompact_closure k o d
 obtain ⟨U, u, a⟩ := (SmoothRetract.isEmbedding (X := X)).isInducing.isOpen_iff.mp w
 obtain ⟨b, h, j, _, g, r⟩ := GeometricTopology.SmoothEmbedding.exists_smooth_cutoff (k.image (continuous_embed X)) u (image_subset_iff.2 (a.symm ▸ q))
 have s : tsupport (b ∘ embed) ⊆ W := a ▸ ((tsupport_comp_subset_preimage _ (continuous_embed X)).trans (preimage_mono j))
 refine ⟨b ∘ embed, ⟨fun x => (SmoothAt.smooth_embed x).thenComp (SmoothAt.of_contDiff h), fun x => r _,
    l.of_isClosed_subset (isClosed_tsupport _) (s.trans subset_closure)⟩,
    eventually_nhdsSet_iff_forall.mpr (fun x n => (continuous_embed X).continuousAt.eventually
       (eventually_nhdsSet_iff_forall.mp g _ ⟨x, n, rfl⟩)),
    fun x i => m (c (subset_closure (s i)))⟩

lemma trivialMeridian (o : IsOpen U) :
    ∃ b : X → ℝ, (∀ x, SmoothAt b x) ∧ (∀ x, b x ∈ Icc 0 1) ∧ support b = U := by
 obtain ⟨V, v, rfl⟩ := (SmoothRetract.isEmbedding (X := X)).isInducing.isOpen_iff.mp o
 obtain ⟨g, k, h, w⟩ := v.exists_contDiff_support_eq (n :=⊤)
 exact ⟨g ∘ embed, fun x => (SmoothAt.smooth_embed x).thenComp (SmoothAt.of_contDiff h), fun _ => w (mem_range_self _), by rw[←k]; rfl⟩

def interpolateWith (b : X → ℝ) (f g : X → E) (x : X) := f x + b x • (g x-f x)

variable {b : X → ℝ} {f g : X → E} {x : X}

omit [SmoothRetract X] [FiniteDimensional ℝ E] in
lemma interpolateWith_off (g : X → E) (f : X → E) (h : x ∉ tsupport b) :
    interpolateWith b f g=ᶠ[𝓝 x] f:=by
 filter_upwards[(isClosed_tsupport _).compl_mem_nhds h] with _ e
 simp [interpolateWith, image_eq_zero_of_notMem_tsupport e]

lemma SmoothCutoff.interpolateWith_off_smoothAt (h : SmoothCutoff b) (a : SmoothAt f x)
    (g : X → E) (d : x ∈ tsupport b → SmoothAt g x) :
    SmoothAt (interpolateWith b f g) x := by
 by_cases j : x ∈ tsupport b
 · have := d j; have := h.smoothAt x; unfold interpolateWith; fun_prop
 exact a.congrOfEqOnNhd (interpolateWith_off g f j)

omit [FiniteDimensional ℝ E] in
lemma interpolateWith_mem (h : SmoothCutoff b) {P : Set E} (v : Convex ℝ P)
    (d : f x ∈ P) (u : x ∈ tsupport b → g x ∈ P) :
    interpolateWith b f g x ∈ P := by
 by_cases j : x ∈ tsupport b
 · exact v.add_smul_mem d (by simpa using u j) (h.values _)
 rw [(interpolateWith_off g f j).eq_of_nhds]; exact d

/-- Smooth selection from a family of convex sets over a compact domain. -/
lemma exists_smooth_selection (k : IsCompact K)
    {P : X → Set E}
    (c :∀ x ∈ K, Convex ℝ (P x))
    (a:∀x∈K,∃f,SmoothAt f x ∧ ∀ᶠy in 𝓝[K] x, f y∈P y):
    ∃ f, (∀ x, SmoothAt f x) ∧ ∀ x ∈ K, f x ∈ P x := by
 -- Choose local sections and smooth cutoff functions.
 choose g b d i j using show ∀ x : K,∃ g : X → E,∃ b : X → ℝ,
    SmoothCutoff b ∧ {y|b y = 1} ∈ 𝓝 x.val ∧ ∀ y ∈ tsupport b, SmoothAt g y ∧ (y ∈ K → g y ∈ P y) from fun ⟨x, n⟩ => by
      obtain ⟨g, q, t⟩ := a x n
      obtain ⟨b, s, r, h⟩ := exists_smooth_cutoff (isCompact_singleton (x := x)) (by
          rintro _ rfl; exact q.eventually.and (eventually_nhdsWithin_iff.mp t))
      rw[nhdsSet_singleton] at r; exact ⟨g, b, s, r, h⟩
 suffices q : ∀ A : Finset K,∃ f, (∀ x, SmoothAt f x) ∧ ∀ x ∈ K, ∀ z ∈ A, b z x = 1 → f x ∈ P x by
    obtain ⟨A, h⟩ := k.elim_nhds_subcover' (fun x n => {y|b ⟨x, n⟩ y = 1}) (fun x n => i ⟨x, n⟩)
    obtain ⟨f, s, t⟩ := q A
    exact ⟨f, s, fun x n => by obtain ⟨z, e, r⟩ := mem_iUnion₂.mp (h n); exact t x n z e r⟩
 intro A
 classical induction A using Finset.induction with
 | empty => exact ⟨fun _ => 0, fun _ => SmoothAt.const _ _, by simp⟩
 | @insert y A _ H =>
    obtain ⟨f, s, r⟩ := H
    refine ⟨interpolateWith (b y) f (g y), fun x => (d y).interpolateWith_off_smoothAt (s x) _ (fun k => (j y _ k).1),?_⟩
    rintro x m z h w
    rcases Finset.mem_insert.mp h with rfl|n
    · have t : x ∈ tsupport (b z) := subset_closure (show x ∈ support (b z) by simp [w])
      simpa [interpolateWith, w] using (j z _ t).2 m
    exact interpolateWith_mem (d y) (c x m) (r x m z n w) (fun k => (j y _ k).2 m)

/-- Extend smoothly with the germ on the closed set preserved. -/
lemma exists_relative_smooth_selection (k : IsCompact K)
    {P : X → Set E}
    (c :∀ x ∈ K, Convex ℝ (P x))
    (a:∀x∈K,∃f,SmoothAt f x ∧ ∀ᶠy in 𝓝[K] x, f y∈P y)
    (l : IsCompact L)
    (u:∀x∈L,SmoothAt g x ∧ ∀ᶠy in 𝓝[K] x, g y∈P y):
    ∃f, (∀x,SmoothAt f x) ∧ (∀x∈K,f x∈P x) ∧ f=ᶠ[𝓝ˢ L] g:=by
 obtain ⟨f, s, j⟩ := exists_smooth_selection k c a
 obtain ⟨b, p, q, r⟩ := exists_smooth_cutoff l fun x n =>
    ((u x n).1.eventually.and (eventually_nhdsWithin_iff.mp (u x n).2))
 exact ⟨interpolateWith b f g, fun x => p.interpolateWith_off_smoothAt (s x) g (fun h => (r _ h).1),
    fun x i => interpolateWith_mem p (c x i) (j x i) (fun h => (r x h).2 i),
    q.mono fun _ e => by simp[interpolateWith, e]⟩

variable {f g : X → Y}

lemma extend_relative_smooth_germ (k : IsCompact K)
    (a:∀x∈K,∃g,SmoothAt g x ∧ g =ᶠ[𝓝[K] x] f):
    ∃ g, (∀ x ∈ K, SmoothAt g x) ∧ EqOn g f K := by
 rcases K.eq_empty_or_nonempty with rfl|⟨x, _⟩
 · exact ⟨f, by simp, fun _ _ => rfl⟩
 have : Nonempty Y := ⟨f x⟩
 obtain ⟨u, q, h⟩ := exists_smooth_selection k (P := fun y => {embed (f y)}) (fun _ _ => convex_singleton _) (by
    intro x m
    obtain ⟨g, r, d⟩ := a x m
    exact ⟨embed ∘ g, r.thenComp (.smooth_embed _), d.mono fun _ e => congrArg embed e⟩)
 refine ⟨retract ∘ u, fun x m => (q x).thenComp ((show u x = embed (f x) from h x m).symm ▸ SmoothAt.smooth_retract (f x)),?_⟩

 intro x m
 rw[comp_apply, show u x = embed (f x) from h x m, SmoothRetract.retract_embed]

omit [SmoothRetract X] [SmoothRetract Y] in
/-- On a compact source, if a property holds near a fiber then it holds
across a neighborhood in the target. -/
lemma _root_.OAI.DifferentialTopology.eventually_forall_fiber [T2Space Y]
    {y : Y} {p : X → Prop}
    (k : IsCompact K)
    (c : ContinuousOn f K)
    (e:∀ x∈K,f x=y → ∀ᶠ w in 𝓝[K] x, p w) :
    ∀ᶠ z in 𝓝 y,∀x∈K, f x=z→p x:=by
 let H := {x|x ∈ K → p x}
 have n : y ∉ f '' (K \ interior H) := by
   rintro ⟨x, h, d⟩; exact h.2 (mem_interior_iff_mem_nhds.2
     (eventually_nhdsWithin_iff.mp (e x h.1 d)))
 filter_upwards [((k.diff (isOpen_interior (s := H))).image_of_continuousOn
     (c.mono sdiff_subset)).isClosed.compl_mem_nhds n] with z e
 intro x m h
 have o : x ∈ interior H := by_contra fun q => e ⟨x, ⟨m, q⟩, h⟩
 exact interior_subset o m

lemma EmbeddingOn.exists_leftInvOn [Nonempty X] (a : EmbeddingOn f K) (k : IsCompact K) :
    ∃ g, (∀ x ∈ K, SmoothAt g (f x)) ∧ LeftInvOn g f K := by
 obtain ⟨g, d, h⟩ := extend_relative_smooth_germ (k.image_of_continuousOn a.cont) (f := invFunOn f K) (by
    rintro _ ⟨x, m, rfl⟩
    obtain ⟨g, r⟩ := (a.immersionAt x m).exists_leftInverseGerm
    refine ⟨g, r.inverseSmoothAt, eventually_nhdsWithin_iff.2 ?_⟩
    have q: ∀ᶠ z in 𝓝 (f x), ∀w∈K,f w=z→g (f w)=w:=
       eventually_forall_fiber k a.cont fun v n e => (show v = x from a.injOn n m e).symm ▸
         (eventually_nhdsWithin_of_eventually_nhds r.leftInverseNear)
    filter_upwards[q] with _ q
    rintro ⟨v, n, rfl⟩
    exact (q _ n rfl).trans (a.injOn.leftInvOn_invFunOn n).symm)
 exact ⟨g, fun x m => d _ ⟨x, m, rfl⟩,
    fun x m => (h (x := f x) ⟨x, m, rfl⟩).trans (a.injOn.leftInvOn_invFunOn m)⟩

lemma EmbeddingOn.exists_leftInverseGerms [Nonempty X] (a : EmbeddingOn f K) (k : IsCompact K) :
    ∃ g,∀ x ∈ K, LeftInverseGerm f g x := by
 obtain ⟨U, o, m, b⟩ := a.extends_to_open k
 obtain ⟨L, l, h, u⟩ := k.exists_compact_nhdsSet_forall (p := fun x => x ∈ U) (fun _ p => o.mem_nhds (m p))
 obtain ⟨g, d, t⟩ := (b.mono (fun x => u x)).exists_leftInvOn l
 exact ⟨g, fun x p => ⟨a.smoothAt x p, d _ (subset_of_mem_nhdsSet h p),
     mem_of_superset (mem_nhdsSet_iff_forall.mp h x p) (fun _ q => t q)⟩⟩

end DifferentialTopology

end

end

end OAI

namespace IsCompact

export OAI.DifferentialTopology (eventually_forall_fiber)

end IsCompact
