module

public import OAI.DifferentialTopology.Handles.LevelStretch

/-! Handle presentation of a sublevel set in increasing order of the critical values. -/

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

variable {a b : ℝ} {f : X → ℝ}

section
variable [p : MorseData f]

lemma sortedLevelTrace_critical {x} (v : CriticalPoint f x) :
 ∀ᶠ δ in 𝓝 (0:ℝ), SortedLevelTrace f (f x-δ) (f x+δ) := by
 obtain ⟨i, j, g, h, b, e⟩ := p.morsePresentation.hasMorseChart v
 have m : DiffeoOn g {0} :=
   ⟨fun y t => (show y = 0 from t).symm ▸ h, injOn_singleton g _⟩
 obtain ⟨U, o, n, w⟩ := m.extends_to_open isCompact_singleton
 obtain ⟨R, r, k⟩ := round_small
   (((o.eventually_mem (n (mem_singleton _))).and (eventually_eventuallyEq_nhds.mpr e)))
 apply MorseBlock.sorted_near_critical_value (g := g) (R := R)
 refine ⟨r, w.mono (fun _ m => (k m).1), fun _ m => (k m).2,
    fun y n => regular fun z => ?_,?_⟩
 · obtain rfl := p.morsePresentation.distinctCriticalValues v z n.2.symm
   exact n.1 ⟨0, show radiusSq _ < R by simpa [radiusSq], b⟩
 · simpa [localDim_split, localDim_eq_finrank] using (h.same.trans (p.dimension _))

theorem levelTrace_sorted [RegularLevel f a] [RegularLevel f b] (l : a < b)
    (v : ∀ s ∈ Icc a b, Nonempty (levelSet f s)) : SortedTrace (levelTrace f l.le) := by
 apply sorted_of_local_presentations l v (fun _ _ => sorted_near_regular_level)
 intro c _
 by_cases i : ∃ x, CriticalPoint f x ∧ f x = c
 · obtain ⟨x, w, rfl⟩ := i; exact sortedLevelTrace_critical w
 have t : Tendsto (fun d => (c-d, c+d)) (𝓝 (0 : ℝ)) (𝓝 (c, c)) := by
    simpa using (show ContinuousAt (fun d => (c-d, c+d)) (0 : ℝ) by fun_prop).tendsto
 exact t.eventually (sorted_near_regular_level (f := f)
     fun x e => regular fun w => i ⟨x, w, e⟩)
end

variable [CompactSpace X] {g : euclidean 4 → X}

lemma PuncturedSublevel.regular_lifted_levels (h : PuncturedSublevel f a b g) :
  MorseData (quadraticLift f) ∧ RegularLevel (quadraticLift f) a ∧ RegularLevel (quadraticLift f) b :=
  ⟨⟨h.morsePresentation.quadraticLift, OpenSublevelChart.quadraticLift h.morsePresentation,
    fun z => by rw [localDim_split, h.dimension _, localDim_eq_finrank, finrank_self]⟩, ⟨h.lowerRegular⟩, ⟨h.upperRegular⟩⟩

omit [CompactSpace X] in
lemma PuncturedSublevel.levels_nonempty (h : PuncturedSublevel f a b g) :
    ∀ s ∈ Icc a b, Nonempty (levelSet (quadraticLift f) s) := by
 intro s n
 obtain ⟨t⟩ := h.lowerLevel_homeomorphic_sphere
 obtain ⟨z⟩ := (unitEuclideanSphere_ne (by decide)).map t.symm
 exact ⟨⟨(z.val.1, Real.sqrt (s - f z.val.1)), by
   have q : f z.val.1 ≤ a := le_trans
       (le_add_of_nonneg_right (sq_nonneg z.val.2)) (le_of_eq z.prop)
   change f _ + _ = _
   rw [Real.sq_sqrt (sub_nonneg.mpr (q.trans n.1)), add_sub_cancel]⟩⟩

omit [CompactSpace X] in
theorem PuncturedSublevel.sorted [MorseData (quadraticLift f)]
    [RegularLevel (quadraticLift f) a] [RegularLevel (quadraticLift f) b]
    (h : PuncturedSublevel f a b g) :
 SortedTrace (levelTrace (quadraticLift f) h.lt.le) :=
 levelTrace_sorted h.lt h.levels_nonempty

end DifferentialTopology.Handles

end

end

end OAI
