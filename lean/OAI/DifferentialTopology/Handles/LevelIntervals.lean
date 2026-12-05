module

public import OAI.DifferentialTopology.Handles.RegularLevels

namespace OAI

@[expose] public section

/-! Assembly of thin slices. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
open scoped Levels
variable {a b c d : ℝ} {f : X → ℝ}

omit [TopologicalSpace X] [SmoothRetract X] in
lemma descent (f : X → ℝ) (r : a ≤ b) : levelSet f a ⊆ levelBand f a b :=
  fun _ h => mem_ofPred.mpr ⟨(mem_ofPred.mp h).ge, (mem_ofPred.mp h).le.trans r⟩

omit [TopologicalSpace X] [SmoothRetract X] in
lemma ascent (f : X → ℝ) (r : a ≤ b) : levelSet f b ⊆ levelBand f a b :=
  fun _ h => mem_ofPred.mpr ⟨r.trans (mem_ofPred.mp h).ge, (mem_ofPred.mp h).le⟩

abbrev lowerInclusion (f : X → ℝ) (r : a ≤ b) := inclusion (descent f r)
abbrev upperInclusion (f : X → ℝ) (r : a ≤ b) := inclusion (ascent f r)

omit [SmoothRetract X] in
lemma ContinuousInjection.sub {K L : Set X} (s : K ⊆ L) : ContinuousInjection (inclusion s) :=
   (ContinuousInjection.subtype _).codRestrict _

def levelTrace (f : X → ℝ) [MorseData f] (r : a ≤ b) : Trace (levelSet f a) (levelSet f b) :=
  (ContinuousInjection.sub (descent f r)).trace (ContinuousInjection.sub (ascent f r))

omit [TopologicalSpace X] [SmoothRetract X] in
lemma levelBand_subset_right (f : X → ℝ) (a : ℝ) (v : b ≤ c) : levelBand f a b ⊆ levelBand f a c :=
 fun _ w => ⟨w.1, w.2.trans v⟩
omit [TopologicalSpace X] [SmoothRetract X] in
lemma levelBand_subset_left (f : X → ℝ) (r : a ≤ b) (c : ℝ) : levelBand f b c ⊆ levelBand f a c :=
 fun _ w => ⟨r.trans w.1, w.2⟩

omit [SmoothRetract X] in
lemma levelBand_pushout (f : X → ℝ) (r : a ≤ b) (s : b ≤ c) :
    CompactPushout (upperInclusion f r) (lowerInclusion f s)
     (inclusion (levelBand_subset_right f a s)) (inclusion (levelBand_subset_left f r c)) := by
 refine ⟨⟨ContinuousInjection.sub _, ContinuousInjection.sub _,?_⟩, ContinuousInjection.sub _, ContinuousInjection.sub _,?_⟩
 · intro x y
   constructor
   · intro i
     have u : x.val = y.val := congr_arg Subtype.val i
     exact ⟨⟨x.val, le_antisymm x.prop.2 (u.symm ▸ y.prop.1)⟩, rfl, Subtype.ext u⟩
   · rintro ⟨_, rfl, rfl⟩; rfl

 intro z
 rcases le_total (f z.val) b with h|h
 · exact Or.inl ⟨⟨_, z.prop.1, h⟩, rfl⟩
 exact Or.inr ⟨⟨_, h, z.prop.2⟩, rfl⟩

lemma levelTrace_stacks (f : X → ℝ) [MorseData f] (r : a ≤ b) (s : b ≤ c) :
    levelTrace f r •• levelTrace f s = levelTrace f (r.trans s) := by
 unfold levelTrace
 rw [compose_via_pushout (levelBand_pushout f r s) (ContinuousInjection.sub _) (ContinuousInjection.sub _) (ContinuousInjection.sub _) (ContinuousInjection.sub _)]

def SortedLevelTrace (f : X → ℝ) [MorseData f] (a b : ℝ) :=
 ∀ (_ : RegularLevel f a) (_ : RegularLevel f b), Nonempty (levelSet f a) → Nonempty (levelSet f b) → ∀ r : a < b, SortedTrace (levelTrace f r.le)

variable [p : MorseData f] [RegularLevel f a] [RegularLevel f b]

lemma sorted_of_local_presentations
    (l : a < b)
    (v : ∀ s ∈ Icc a b, Nonempty (levelSet f s))
    (near : ∀ e ∈ Icc a b, RegularValue f e →
         ∀ᶠ z in 𝓝 (e,e), SortedLevelTrace f z.1 z.2)
    (about : ∀ e ∈ Icc a b, ∀ᶠ t in 𝓝 (0:ℝ), SortedLevelTrace f (e-t) (e+t)) :
 SortedTrace (levelTrace f l.le) := by
 have : Nonempty (levelSet f a) := v a (left_mem_Icc.mpr l.le)
 let S := {s ∈ Icc a b | ∃ _ : RegularLevel f s, a = s ∨ ∃ r : a ≤ s, SortedTrace (levelTrace f r)}
 have n : a ∈ S := ⟨left_mem_Icc.mpr l.le, inferInstance, Or.inl rfl⟩
 have z : S.Nonempty := ⟨_, n⟩
 have u : b ∈ upperBounds S := fun _ h => h.1.2
 have w : BddAbove S := ⟨b, u⟩
 let e := sSup S
 have ie : e ∈ Icc a b := ⟨le_csSup w n, csSup_le z fun _ d => d.1.2⟩
 have advance : ∀ s ∈ S, ∀ t ≤ b, RegularLevel f t → SortedLevelTrace f s t → s ≤ t → t ∈ S := by
    intro s m t tb h i st
    rcases st.eq_or_lt with rfl|g
    · exact m
    obtain ⟨j, k⟩ := m.2
    have : Nonempty (levelSet f s) := v s m.1
    have d := i j h inferInstance (v t ⟨m.1.1.trans st, tb⟩) g
    refine ⟨⟨m.1.1.trans st, tb⟩, h, Or.inr ⟨m.1.1.trans st,?_⟩⟩
    rcases k with h'|⟨r, p⟩
    · subst s; exact d
    rw [← levelTrace_stacks f r st]
    exact p.compose d levelSet_height
 have thick : ∃ᶠ s in 𝓝 e, s ∈ S := by
    rw [frequently_iff]
    intro T m
    obtain ⟨d, h, i⟩ := Metric.mem_nhds_iff.mp m
    obtain ⟨s, k, q⟩ := exists_lt_of_lt_csSup z (sub_lt_self e h)
    have g : s ≤ e := le_csSup w k
    exact ⟨s, i (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith), k⟩
 rcases ie.2.eq_or_lt with eB|eB
 · have m : b ∈ Icc a b := eB ▸ ie
   obtain ⟨s, i, p⟩ := (thick.and_eventually
      ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
       (near e ie (eB.symm ▸ RegularLevel.regular)))).exists
   have h := advance s i b le_rfl inferInstance (by rw [←eB]; exact p) (u i)
   exact (h.2.choose_spec.resolve_left l.ne).choose_spec

 exfalso
 have void {t} (r : e < t) : t ∉ S := fun m => r.not_ge (le_csSup w m)
 have i : ∀ᶠ t in 𝓝 e, e < t → t ≤ b ∧ RegularLevel f t :=
   ((gt_mem_nhds eB).and (p.morsePresentation.regular_near_punctured_value e)).mono fun _ q r =>
     ⟨q.1.le, ⟨q.2 r.ne'⟩⟩
 by_cases g : e ∈ S
 · obtain ⟨t, r, k, a⟩ := ((frequently_gt_nhds e).and_eventually (i.and
      ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
       (near e ie g.2.choose.regular)))).exists
   exact void r (advance _ g t (k r).1 (k r).2 a r.le)
 have t : Tendsto (fun s => e-s) (𝓝 e) (𝓝 0) := sub_self e ▸ tendsto_const_nhds.sub tendsto_id
 obtain ⟨s, m, j, k⟩ := (thick.and_eventually ((t.eventually (about e ie)).and
     (((show
       Tendsto (fun s => e + (e - s)) (𝓝 e) (𝓝 e) by simpa using t.const_add e)).eventually i))).exists
 have q : s < e := lt_of_le_of_ne (le_csSup w m) fun p => g (p ▸ m)
 have r : e < e + (e-s) := by linarith
 simp only [sub_sub_cancel] at j
 exact void r (advance _ m _ (k r).1 (k r).2 j (by linarith))

end DifferentialTopology.Handles

end

end

end OAI
