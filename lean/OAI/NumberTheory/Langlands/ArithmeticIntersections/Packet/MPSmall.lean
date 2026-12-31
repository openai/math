module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.RectangularProfile

/-!
# Subdivision into small profiles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Langlands

open Filter Topology

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {δ : ℝ}

private lemma local_mass (f : Profile G) (hδ : 0 < δ) (z : TimeGroup G) :
    ∃ g : Profile G, g ≤ f ∧ g.mass < δ ∧ ∀ᶠ y in 𝓝 z, f y ≤ g y := by
  obtain ⟨c,hc⟩ := f.bdd
  let t := z.1.toAdd
  obtain ⟨r,hp,hr⟩ : ∃ r : ℝ, 0 < r ∧
      max ((t+r) - (t-r)) 0 * max c 0 < δ := by
    have h : Continuous fun r => max ((t+r) - (t-r)) 0 * max c 0 := by fun_prop
    exact ((eventually_mem_nhdsWithin (s := Set.Ioi 0) (a := (0 : ℝ))).and
      (h.continuousWithinAt.eventually (gt_mem_nhds (by simpa)))).exists
  refine ⟨f ⊓ Profile.slab (t-r) (t+r) c, inf_le_left,
    lt_of_le_of_lt (Profile.mass_le_mass inf_le_right) (by rwa [Profile.mass_slab]), ?_⟩
  have ht : Continuous (fun z : TimeGroup G => z.1.toAdd) := continuous_fst.toAdd
  filter_upwards [ht.continuousAt (x := z)
    (Ioc_mem_nhds (sub_lt_self t hp) (lt_add_of_pos_right t hp))] with y hy
  rw [Profile.inf_apply, Profile.slab, Profile.bar_mem _ _ ⟨hy,Set.mem_univ _⟩]
  exact le_min le_rfl ((le_trans (le_abs_self _) (hc y)).trans (le_max_left ..))

lemma small_induction_le (hδ : 0 < δ) (f : Profile G) {P : Profile G → Prop}
    (sup : ∀ ⦃g k⦄, g ≤ f → k ≤ f → P g → P k → P (g ⊔ k))
    (small : ∀ g, g ≤ f → g.mass < δ → P g) : P f := by
  let Q (s : Set (TimeGroup G)) := ∃ g ≤ f, P g ∧ ∀ y ∈ s, f y ≤ g y
  suffices Q (tsupport f) by
    obtain ⟨g,hg,hp,hf⟩ := this
    have he : g = f := le_antisymm hg fun y => by
      by_cases h : f y = 0
      · rw [h]; exact g.nonneg_apply _
      · exact hf y (subset_tsupport f h)
    rwa [← he]
  refine (show IsCompact (tsupport f) from f.hasCompactSupport).induction_on
    (p := Q) ⟨0, bot_le, small _ bot_le (by simpa), by simp⟩ ?_ ?_ ?_
  · rintro s t h ⟨g,hg,hp,hf⟩
    exact ⟨g,hg,hp,fun y hy => hf y (h hy)⟩
  · rintro s t ⟨g,hg,hp,hf⟩ ⟨k,hk,hq,hf'⟩
    exact ⟨_, sup_le hg hk, sup hg hk hp hq, fun y hy =>
      hy.elim (fun h => (hf y h).trans le_sup_left) (fun h => (hf' y h).trans le_sup_right)⟩
  · intro z _
    obtain ⟨g,hg,hδ',hf⟩ := local_mass f hδ z
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hf,g,hg,small g hg hδ',fun _ h => h⟩


lemma small_induction (hδ : 0 < δ) {P : Profile G → Prop}
    (sup : ∀ ⦃g k⦄, P g → P k → P (g ⊔ k))
    (small : ∀ g, g.mass < δ → P g) (f) : P f :=
  small_induction_le hδ f (fun _ _ _ _ h => sup h) (fun g _ => small g)


namespace MP

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma single_sup (i : ι) (f g : Profile G) :
    Finsupp.single i (f ⊔ g) = Finsupp.single i f ⊔ Finsupp.single i g :=
  eq_of_forall_ge_iff fun _ => by simp only [sup_le_iff,Finsupp.single_le_iff]

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma sup_single (F : MP G ι) : (F.support.sup fun i => Finsupp.single i (F i)) = F := by
  refine le_antisymm (Finset.sup_le fun _ _ => Finsupp.single_le_iff.mpr le_rfl) ?_
  intro i
  by_cases hi : i ∈ F.support
  · exact Finsupp.single_le_iff.mp (Finset.le_sup (f := fun i => Finsupp.single i (F i)) hi)
  · rw [Finsupp.notMem_support_iff.mp hi]; exact bot_le

variable [Nonempty ι]

lemma single_induction_le (hδ : 0 < δ) (F : MP G ι) {P : MP G ι → Prop}
    (sup : ∀ ⦃X Y⦄, X ≤ F → Y ≤ F → P X → P Y → P (X ⊔ Y))
    (small : ∀ i f, Finsupp.single i f ≤ F → f.mass < δ → P (Finsupp.single i f)) :
    P F := by
  rw [← sup_single F]
  refine (Finset.sup_induction (p := fun X => X ≤ F ∧ P X) ?_ ?_ ?_).2
  · have h := small Classical.ofNonempty 0 (by rw [Finsupp.single_zero]; exact bot_le) (by simpa)
    rw [Finsupp.single_zero] at h
    exact ⟨bot_le,h⟩
  · exact fun _ h _ k => ⟨sup_le h.1 k.1,sup h.1 k.1 h.2 k.2⟩
  · intro i _
    refine ⟨Finsupp.single_le_iff.mpr le_rfl,
      small_induction_le hδ _ (P := fun f => P (Finsupp.single i f)) ?_ ?_⟩
    · intro f g hf hg hp hq
      rw [single_sup]
      exact sup (Finsupp.single_le_iff.mpr hf) (Finsupp.single_le_iff.mpr hg) hp hq
    · exact fun _ hf => small i _ (Finsupp.single_le_iff.mpr hf)

lemma single_induction (hδ : 0 < δ) {P : MP G ι → Prop}
    (sup : ∀ ⦃X Y⦄, P X → P Y → P (X ⊔ Y))
    (small : ∀ i f, f.mass < δ → P (Finsupp.single i f)) (F) : P F :=
  single_induction_le hδ F (fun _ _ _ _ h => sup h) (fun i f _ => small i f)

end MP

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
