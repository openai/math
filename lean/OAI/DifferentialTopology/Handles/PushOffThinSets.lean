module

public import OAI.DifferentialTopology.Handles.DiskCriterion
public import OAI.DifferentialTopology.AvoidancePaths

namespace OAI

@[expose] public section

/-! Low-dimensional pushing-off, robust under pushout. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y Z L W : Type}
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
 [TopologicalSpace L] [CompactSpace L] [T2Space L]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]

def RelativePushOff (n : ℕ) (k : X → Y) :=
  ∀ {A : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    {j : A → euclidean n}, ContinuousInjection j → ∀ {f : A → Y}, Continuous f →
    ∃ g : A → X, Continuous g ∧ ∀ z x, f z = k x → g z = x

variable {n : ℕ} {k : X → Y} {l : Y → Z}

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [CompactSpace Z] [T2Space Z] in
lemma RelativePushOff.comp (a : RelativePushOff n k) (b : RelativePushOff n l) :
    RelativePushOff n (l ∘ k) := by
  intro A _ _ _ _ w _ c
  obtain ⟨_, d, p⟩ := b w c
  obtain ⟨_, t, h⟩ := a w d
  exact ⟨_, t, fun z x v => h z x (p z _ v)⟩

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
lemma RelativePushOff.of_leftInverse {u : Y → X} (a : Continuous u) (b : LeftInverse u k) :
    RelativePushOff n k := by
  intro A _ _ _ _ _ _ c
  exact ⟨_, a.comp c, fun _ _ h => (congr_arg u h).trans (b _)⟩

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
lemma RelativePushOff.of_homeomorph (n : ℕ) (e : X ≃ₜ Y) : RelativePushOff n ⇑e :=
    RelativePushOff.of_leftInverse e.symm.continuous e.left_inv

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
lemma RelativePushOff.fill (a : RelativePushOff n k) (c : Continuous k)
    (w : SphereExtensionProperty Y n) :
    SphereExtensionProperty X n := by
  intro f d
  obtain ⟨g, t, j⟩ := w _ (c.comp d)
  obtain ⟨_, r, z⟩ := a (ContinuousInjection.subtype _) t
  exact ⟨_, r, funext fun x => z _ _ (congr_fun j x)⟩

omit [T2Space X] [CompactSpace Y] [CompactSpace Z] [T2Space Z] in
lemma ContinuousInjection.lifts {f : Z → Y} (c : ContinuousInjection k)
    (t : Continuous f)
    (m : range f ⊆ range k) :
    ∃ g, Continuous g ∧ k ∘ g = f := by
  choose g d using fun x => m (mem_range_self x)
  exact ⟨g, c.isClosedEmbedding.isInducing.continuous_iff.mpr ((funext d : k ∘ g = f).symm ▸ t), funext d⟩

omit [CompactSpace Y] [T2Space Y] in
lemma glue_continuous {S T : Set X}
    (c : IsClosed S) (d : IsClosed T)
    (v : ∀ x, x ∈ S ∨ x ∈ T)
    {f : S → Y} {g : T → Y}
    (a : Continuous f) (b : Continuous g)
    (h : ∀ (x : S) (y : T), x.val = y.val → f x = g y) :
    ∃ l : X → Y, Continuous l ∧ (∀ x : S, l x.val = f x) ∧ ∀ x : T, l x.val = g x := by
  have : CompactSpace ↥S := isCompact_iff_compactSpace.mp c.isCompact
  have : CompactSpace ↥T := isCompact_iff_compactSpace.mp d.isCompact
  have D : JointlySurjective (Subtype.val : S → X) (Subtype.val : T → X) :=
    fun w => (v w).imp (fun i => ⟨⟨_, i⟩, rfl⟩) (fun j => ⟨⟨_, j⟩, rfl⟩)
  obtain ⟨l, n, m⟩ := descend_continuous (continuous_subtype_val.sumElim continuous_subtype_val) D.surj
    (a.sumElim b)
    (by
      rintro (x|x) (y|y) e
      · exact congr_arg f (Subtype.ext e)
      · exact h x y e
      · exact (h y x e.symm).symm
      · exact congr_arg g (Subtype.ext e))
  exact ⟨l, n, fun x => m (.inl x), fun x => m (.inr x)⟩

omit [CompactSpace L] [T2Space L] [T2Space Y] [T2Space Z] [CompactSpace W] in
lemma CompactPushout.pushOff {a : L → Y} {b : L → Z}
    {i : Y → W} {j : Z → W}
    (p : CompactPushout a b i j)
    (e : RelativePushOff n b) :
    RelativePushOff n i := by
  intro A _ _ _ _ d f h
  let S := f ⁻¹' range i
  let T := f ⁻¹' range j
  have c : IsClosed S := p.leftInjection.isClosedEmbedding.isClosed_range.preimage h
  have y : IsClosed T := p.rightInjection.isClosedEmbedding.isClosed_range.preimage h
  have : CompactSpace S := isCompact_iff_compactSpace.mp c.isCompact
  have : CompactSpace T := isCompact_iff_compactSpace.mp y.isCompact
  obtain ⟨u, m, h₁⟩ := p.leftInjection.lifts (h.comp (ContinuousInjection.subtype S).continuous)
    (range_subset_iff.mpr fun x => x.prop)
  obtain ⟨v, q, h₂⟩ := p.rightInjection.lifts (h.comp (ContinuousInjection.subtype T).continuous)
    (range_subset_iff.mpr fun x => x.prop)
  obtain ⟨t, o, v'⟩ := e ((ContinuousInjection.subtype T).join d) q
  obtain ⟨g, l, w, _⟩ := glue_continuous c y (fun z => p.cover (f z)) m (p.leftInterface.continuous.comp o)
    (fun x y h => by
      obtain ⟨z, z₁, z₂⟩ := (p.intersection (u x) (v y)).mp <|
        (congr_fun h₁ x).trans ((congr_arg f h).trans (congr_fun h₂ y).symm)
      exact z₁.symm.trans (congr_arg a (v' _ _ z₂.symm).symm))
  refine ⟨g, l, fun z x a => ?_⟩
  let t : S := ⟨z, x, a.symm⟩
  exact (w t).trans (p.leftInjection.injective ((congr_fun h₁ t).trans a))

lemma height_euclidean (n : ℕ) : HasDimension (euclidean n) n := fun x => (localDim_eq_finrank x).trans (euclidean_rank n)

variable {m : ℕ}
omit [T2Space X] in
lemma ContinuousInjection.perturb_avoiding_origin
    (q : n < m)
    {j : X → euclidean n} (c : ContinuousInjection j)
    {g : X → euclidean m} (d : Continuous g) :
    ∃ f, Continuous f ∧ (∀ x, f x ≠ (0 : euclidean m)) ∧ ∀ x, ‖g x‖ = 1 → f x = g x := by
  have : TietzeExtension.{0} (euclidean m) :=
    TietzeExtension.of_homeo (EuclideanSpace.equiv _ _).toHomeomorph
  obtain ⟨t, h⟩ := ContinuousMap.exists_extension c.isClosedEmbedding (⟨_, d⟩ : C(X, euclidean m))
  have e : ∀ᶠ a in compactOpenNhds (range j) ⇑t, ∀ x∈range j, ‖a x-t x‖ < 1/4 :=
    compactOpenNhds_uniform (u := fun z => ‖z.2-t z.1‖ < 1/4) (isCompact_range c.continuous) t.continuous.continuousOn
      (fun x _ => (isOpen_lt (continuous_snd.sub (t.continuous.comp continuous_fst)).norm
        continuous_const).mem_nhds (by simp))
  obtain ⟨a, ⟨r, i⟩, t'⟩ := ((frequently_smooth_avoiding (isCompact_range c.continuous) t.continuous.continuousOn
    (countable_singleton (0 : euclidean m) |>.countablyParametrized (n := 0)) (height_euclidean _) (height_euclidean _) q).and_eventually e).exists
  let b := fun x => min 1 (max 0 (2-‖g x‖ * 2))
  have b₀ x : 0 ≤ b x := le_min zero_le_one (le_max_left _ _)
  have u : Continuous (a ∘ j) :=
    continuous_iff_continuousAt.mpr fun x =>
      (r _ ⟨x, rfl⟩).continuousAt.comp c.continuous.continuousAt
  refine ⟨fun x => g x+b x • ((a ∘ j) x - g x),
    d.add ((show Continuous b from by unfold b; fun_prop).smul (u.sub d)), ?_, by
      intro x q; simp [b, q]⟩
  intro x
  dsimp only [comp_apply]
  by_cases k : ‖g x‖ ≤ 1/2
  · have t : b x = 1 := min_eq_left (le_trans (by linarith) (le_max_right 0 _))
    rw [t, one_smul, add_sub_cancel]
    exact i (mem_range_self x)
  push Not at k
  have v := t' _ (mem_range_self x)
  rw [show t (j x) = g x from DFunLike.congr_fun h x] at v
  have u : b x * ‖a (j x)-g x‖ < 1/4 :=
    lt_of_le_of_lt (show _ ≤ 1 * ‖_‖ from
      mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)) (by simpa using v)
  intro t
  rw [eq_neg_of_add_eq_zero_left t, norm_neg, norm_smul, Real.norm_of_nonneg (b₀ x)] at k
  linarith

lemma RelativePushOff.sphereToDisk_pushOff (v : n < m) : RelativePushOff n
    (sphereToDisk : unitEuclideanSphere m → _) := by
  intro A _ _ _ j c f d
  obtain ⟨u, i, h, p⟩ := c.perturb_avoiding_origin v (continuous_subtype_val.comp d)
  have : Nonempty (unitEuclideanSphere m) := unitEuclideanSphere_ne (by omega)
  refine ⟨radialDirection ∘ u, continuous_iff_continuousAt.mpr (fun x =>
    (SmoothAt.radialDirection_smoothAt (h x)).continuousAt.comp i.continuousAt), fun z x w => ?_⟩
  rw [comp_apply, p _ (by rw [comp_apply, w]; exact x.unit), comp_apply, w]
  exact radialDirection_at x

omit [CompactSpace Z] [T2Space Z] [CompactSpace W] [T2Space W] in
lemma RelativePushOff.prod {k : W → Z} (a : RelativePushOff n k)
    (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    RelativePushOff n (Prod.map k (id : X → _)) := by
  intro Y _ _ _ _ c f q
  obtain ⟨u, d, h⟩ := a c q.fst
  exact ⟨_, d.prodMk q.snd, fun _ _ e =>
    Prod.ext (h _ _ (congr_arg Prod.fst e)) (congr_arg (@Prod.snd Z X) e)⟩
end DifferentialTopology.Handles

end

end

end OAI
