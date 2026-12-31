module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Mission.Mission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac

/-!
# Shadow calculus
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Mission

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching
open Set Filter Topology SmoothBranching.Lor
open scoped ContDiff

variable {X : Mission} {E : Set (V 3)} {x y z : X.M} {p : V 3}

lemma domain_sub : X.domain E ⊆ X.U := fun _ h => h.1

lemma domain_mono : Monotone X.domain :=
  fun _ _ h _ hx => ⟨hx.1, hx.2.trans h⟩

lemma domain_convex (hx : x ∈ X.domain E) (hy : y ∈ X.domain E)
    (hxz : X.g.Causal X.U x z) (hzy : X.g.Causal X.U z y) :
    z ∈ X.domain E :=
  ⟨hxz.right_mem, fun _ hp => Or.elim hp
    (fun h => hy.2 (Or.inl (h.trans hzy)))
    (fun h => hx.2 (Or.inr (hxz.trans h)))⟩

lemma domain_causal (hx : x ∈ X.domain E) (hy : y ∈ X.domain E) :
    X.g.Causal (X.domain E) x y ↔ X.g.Causal X.U x y :=
  ⟨fun h => h.mono domain_sub, fun h => h.restrict (fun _ => domain_convex hx hy)⟩

lemma after_sub : X.after ⊆ X.U := Lor.future_subset
lemma before_sub : X.before ⊆ X.U := Lor.past_subset

namespace Valid
variable (h : X.Valid)
include h

lemma slice_after : X.slice ⊆ X.after := subset_future h.cauchy.subset
lemma slice_before : X.slice ⊆ X.before := subset_past h.cauchy.subset

lemma both : X.after ∩ X.before = X.slice :=
  Subset.antisymm (fun _ hx => h.cauchy.acausal.mem_of_future_of_past hx.1 hx.2)
    (subset_inter h.slice_after h.slice_before)

lemma shadow_after (hx : x ∈ X.after) :
    p ∈ X.shadow x ↔ X.g.Causal X.U (X.σ p) x := by
  refine ⟨Or.rec id (fun hp => ?_), Or.inl⟩
  have hi := h.cauchy.acausal.mem_of_future_of_past hx
    ⟨_, mem_range_self _, hp⟩
  rw [← h.cauchy.acausal.eq hi (mem_range_self _) hp]
  exact .refl hp.left_mem

lemma shadow_before (hx : x ∈ X.before) :
    p ∈ X.shadow x ↔ X.g.Causal X.U x (X.σ p) := by
  refine ⟨Or.rec (fun hp => ?_) id, Or.inr⟩
  have hi := h.cauchy.acausal.mem_of_future_of_past
    ⟨_, mem_range_self _, hp⟩ hx
  rw [h.cauchy.acausal.eq (mem_range_self _) hi hp]
  exact .refl hp.right_mem

lemma shadow_sub_after (hx : x ∈ X.after) (k : X.g.Causal X.U x y) :
    X.shadow x ⊆ X.shadow y :=
  fun _ hp => Or.inl (((h.shadow_after hx).mp hp).trans k)

lemma shadow_sub_before (hy : y ∈ X.before) (k : X.g.Causal X.U x y) :
    X.shadow y ⊆ X.shadow x :=
  fun _ hp => Or.inr (k.trans ((h.shadow_before hy).mp hp))

lemma shadow_mark (p) : X.shadow (X.σ p) = {p} :=
  Subset.antisymm
    (fun _ hq => h.embedding.injective (h.cauchy.acausal.eq (mem_range_self _) (mem_range_self _)
      ((h.shadow_after (h.slice_after (mem_range_self _))).mp hq)))
    (singleton_subset_iff.mpr (Or.inl (.refl (h.mem _))))

lemma domain_mark : X.σ p ∈ X.domain E ↔ p ∈ E := by
  change (_ ∧ _) ↔ _
  rw [h.shadow_mark, singleton_subset_iff, and_iff_right (h.mem _)]

lemma domain_chron [PathTheory] (hx : x ∈ X.domain E) (hy : y ∈ X.domain E) :
    X.g.Chron (X.domain E) x y ↔ X.g.Chron X.U x y :=
  ⟨fun k => k.mono domain_sub, fun k => k.restrict h.toGoodOn (fun _ => domain_convex hx hy)⟩

variable [PathTheory] [LimitAPI]

lemma gh : X.g.GH X.U := h.cauchy.gh h.toGoodOn h.isOpen

lemma either (hx : x ∈ X.U) : x ∈ X.after ∨ x ∈ X.before :=
  (h.cauchy.past_or_future h.toGoodOn h.isOpen hx).symm

lemma nonempty_shadow (hx : x ∈ X.U) : (X.shadow x).Nonempty := by
  rcases h.either hx with ⟨_, ⟨p, rfl⟩, k⟩|⟨_, ⟨p, rfl⟩, k⟩
  · exact ⟨p, Or.inl k⟩
  · exact ⟨p, Or.inr k⟩

lemma after_eq : X.after = X.U \ X.g.chronPast X.U X.slice :=
  h.cauchy.future_eq_diff h.toGoodOn h.isOpen

lemma before_eq : X.before = X.U \ X.g.chronFuture X.U X.slice :=
  h.cauchy.past_eq_diff h.toGoodOn h.isOpen

lemma cross {D : Set X.M} (hc : IsPreconnected D) (hd : D ⊆ X.U)
    (hb : (D ∩ X.before).Nonempty) (ha : (D ∩ X.after).Nonempty) :
    (D ∩ X.slice).Nonempty := by
  rw [← h.both]
  rw [h.after_eq] at ha ⊢
  rw [h.before_eq] at hb ⊢
  obtain ⟨z, hz, hx, hy⟩ := isPreconnected_closed_iff.mp hc _ _
    (h.toGoodOn.isOpen_chronPast h.isOpen).isClosed_compl
    (h.toGoodOn.isOpen_chronFuture h.isOpen).isClosed_compl
    (fun _ he => by
      have t := h.either (hd he)
      rw [h.after_eq, h.before_eq] at t
      exact t.imp And.right And.right)
    (ha.mono (inter_subset_inter_right _ inter_subset_right))
    (hb.mono (inter_subset_inter_right _ inter_subset_right))
  exact ⟨z, hz, ⟨hd hz, hx⟩, hd hz, hy⟩

lemma causal_split (k : X.g.Causal X.U x y)
    (hx : x ∈ X.before) (hy : y ∈ X.after) :
    ∃ p, X.g.Causal X.U x (X.σ p) ∧ X.g.Causal X.U (X.σ p) y := by
  obtain ⟨c, cc, m, rfl, rfl⟩ := k
  obtain ⟨_, ⟨t, ht, rfl⟩, p, hp⟩ := h.cross (isPreconnected_Icc.image _ cc.continuousOn)
    m.image_subset
    ⟨_, mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one), hx⟩
    ⟨_, mem_image_of_mem _ (right_mem_Icc.mpr zero_le_one), hy⟩
  use p
  rw [hp]
  exact ⟨cc.causal_of_le m ht.1 (Icc_subset_Icc_right ht.2),
    cc.causal_of_le m ht.2 (Icc_subset_Icc_left ht.1)⟩

lemma shadow_overlap (k : X.g.Causal X.U x y) :
    (X.shadow x ∩ X.shadow y).Nonempty := by
  by_cases hx : x ∈ X.after
  · rw [inter_eq_left.mpr (h.shadow_sub_after hx k)]
    exact h.nonempty_shadow k.left_mem
  by_cases hy : y ∈ X.before
  · rw [inter_eq_right.mpr (h.shadow_sub_before hy k)]
    exact h.nonempty_shadow k.right_mem
  obtain ⟨p, hp, hp'⟩ := h.causal_split k ((h.either k.left_mem).resolve_left hx)
    ((h.either k.right_mem).resolve_right hy)
  exact ⟨p, Or.inr hp, Or.inl hp'⟩

lemma compact_shadows {K : Set X.M} (hk : IsCompact K) (hu : K ⊆ X.U) :
    IsCompact (⋃ x ∈ K, X.shadow x) := by
  have e : (⋃ x ∈ K, X.shadow x) =
      X.σ ⁻¹' (X.g.past X.U K ∪ X.g.future X.U K) := by
    ext p
    rw [mem_iUnion₂]
    simp only [shadow, mem_ofPred, exists_prop, and_or_left, exists_or]
    rfl
  rw [e, h.embedding.isCompact_iff, image_preimage_eq_inter_range, union_inter_distrib_right]
  exact (h.cauchy.isCompact_past_inter h.toGoodOn h.isOpen hk hu).union
    (h.cauchy.isCompact_future_inter h.toGoodOn h.isOpen hk hu)

lemma compact_shadow (hx : x ∈ X.U) : IsCompact (X.shadow x) := by
  simpa using h.compact_shadows isCompact_singleton (singleton_subset_iff.mpr hx)

lemma not_shadow (hx : x ∈ X.U) (hp : p ∉ X.shadow x) :
    ∀ᶠ w in 𝓝 (x, p), w.2 ∉ X.shadow w.1 := by
  have hp' := (h.embedding.continuous.tendsto p).comp (continuous_snd.tendsto (x, p))
  filter_upwards [
    (hp'.prodMk_nhds (continuous_fst.tendsto _)).eventually
      (h.gh.eventually_not_causal (h.mem _) hx (fun k => hp (Or.inl k))),
    ((continuous_fst.tendsto _).prodMk_nhds hp').eventually
      (h.gh.eventually_not_causal hx (h.mem _) (fun k => hp (Or.inr k)))]
    with w hw hw'
  exact fun e => Or.elim e hw hw'

lemma open_domain (ho : IsOpen E) : IsOpen (X.domain E) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨K, hk, hxk, hu⟩ := exists_compact_subset h.isOpen hx.1
  have near := ((h.compact_shadows hk hu).inter_right
    ho.isClosed_compl).eventually_forall_of_forall_eventually
      (P := fun y p => p ∉ X.shadow y)
      (fun _ hp => h.not_shadow hx.1 (fun k => hp.2 (hx.2 k)))
  filter_upwards [near, mem_interior_iff_mem_nhds.mp hxk] with y hnear hy
  exact ⟨hu hy, fun _ hp => by_contra fun hn => hnear _
    ⟨mem_iUnion₂.mpr ⟨y, hy, hp⟩, hn⟩ hp⟩

variable [PushAPI]

lemma hit_shadow (ho : IsOpen E) (hx : (X.shadow x ∩ E).Nonempty) :
    ∀ᶠ y in 𝓝 x, (X.shadow y ∩ E).Nonempty := by
  obtain ⟨p, k, hp⟩ := hx
  have e := (h.open_domain ho).eventually_mem (h.domain_mark.mpr hp)
  have g := h.toGoodOn
  have steps := g.frequent_chron (h.isOpen.mem_nhds (h.mem p))
  have push := (h.toRegular.of_le (by decide)).pushUp
  rcases k with k|k
  · obtain ⟨w, kw, hw⟩ := (steps.2.and_eventually e).exists
    filter_upwards [(push.left kw k).eventually_right g h.isOpen] with y hy
    obtain ⟨z, hzw, hzy⟩ := h.shadow_overlap (hy.causal g)
    exact ⟨z, hzy, hw.2 hzw⟩
  · obtain ⟨w, kw, hw⟩ := (steps.1.and_eventually e).exists
    filter_upwards [(push.right k kw).eventually_left g h.isOpen] with y hy
    obtain ⟨z, hzy, hzw⟩ := h.shadow_overlap (hy.causal g)
    exact ⟨z, hzy, hw.2 hzw⟩

lemma closure_domain :
    closure (X.domain E) ∩ X.U ⊆ X.domain (closure E) := by
  refine fun x hx => ⟨hx.2, fun p hp => ?_⟩
  by_contra hn
  obtain ⟨y, hy, q, hq, nq⟩ := ((mem_closure_iff_frequently.mp hx.1).and_eventually
    (h.hit_shadow isClosed_closure.isOpen_compl ⟨p, hp, hn⟩)).exists
  exact nq (subset_closure (hy.2 hq))

end Valid

namespace Valid
variable [PathTheory] [LimitAPI] (h : X.Valid) {c : ℝ → X.M} {I : Set ℝ} {u : ℝ}
include h

lemma upper (hc : X.g.CausalOn c I) (oc : I.OrdConnected) (m : MapsTo c I X.U)
    (hu : u ∈ I) (hf : ∃ᶠ t in upperEnd I, c t ∈ X.before) :
    ∃ x ∈ X.before, X.g.Causal X.U (c u) x ∧ Tendsto c (upperEnd I) (𝓝 x) := by
  have hk := h.cauchy.isCompact_future_inter_past h.toGoodOn h.isOpen
    isCompact_singleton (singleton_subset_iff.mpr (m hu))
  have e : ∀ᶠ t in upperEnd I, c t ∈ X.g.future X.U {c u} :=
    (eventually_upperEnd ⟨_, hu⟩).mpr ⟨u, hu, fun _ ht hut =>
      mem_future_singleton.mpr (hc.causal_of_le m hut (oc.out hu ht))⟩
  obtain ⟨x, ⟨hx, hb⟩, tend⟩ := h.gh.strong.tendsto_upper hc oc m hk
    (inter_subset_left.trans future_subset) ((hf.and_eventually e).mono (fun _ k => ⟨k.2, k.1⟩))
  exact ⟨x, hb, mem_future_singleton.mp hx, tend⟩

lemma lower (hc : X.g.CausalOn c I) (oc : I.OrdConnected) (m : MapsTo c I X.U)
    (hu : u ∈ I) (hf : ∃ᶠ t in lowerEnd I, c t ∈ X.after) :
    ∃ x ∈ X.after, X.g.Causal X.U x (c u) ∧ Tendsto c (lowerEnd I) (𝓝 x) := by
  have hk := h.cauchy.isCompact_past_inter_future h.toGoodOn h.isOpen
    isCompact_singleton (singleton_subset_iff.mpr (m hu))
  have e : ∀ᶠ t in lowerEnd I, c t ∈ X.g.past X.U {c u} :=
    (eventually_lowerEnd ⟨_, hu⟩).mpr ⟨u, hu, fun _ ht hut =>
      mem_past_singleton.mpr (hc.causal_of_le m hut (oc.out ht hu))⟩
  obtain ⟨x, ⟨hx, ha⟩, tend⟩ := h.gh.strong.tendsto_lower hc oc m hk
    (inter_subset_left.trans past_subset) ((hf.and_eventually e).mono (fun _ k => ⟨k.2, k.1⟩))
  exact ⟨x, ha, mem_past_singleton.mp hx, tend⟩

lemma cauchy_domain : X.g.Cauchy (X.domain E) (X.σ '' E) where
  subset := image_subset_iff.mpr (fun _ => h.domain_mark.mpr)
  acausal _ hx _ hy _ k l := h.cauchy.acausal
    (image_subset_range _ _ hx) (image_subset_range _ _ hy)
    (k.mono domain_sub) (l.mono domain_sub)
  meets {c} hc := by
    have m : MapsTo c univ X.U := fun _ _ => (hc.mem _).1
    have ha : ∃ t, c t ∈ X.after := by
      by_contra! hn
      obtain ⟨x, hb, k, lim⟩ := h.upper hc.causalOn ordConnected_univ m (mem_univ 0)
        (by rw [upperEnd_univ]; exact Frequently.of_forall fun _ =>
          (h.either (m trivial)).resolve_left (hn _))
      exact hc.future x ⟨k.right_mem, (h.shadow_sub_before hb k).trans (hc.mem _).2⟩
        (upperEnd_univ (α := ℝ) ▸ lim)
    have hb : ∃ t, c t ∈ X.before := by
      by_contra! hn
      obtain ⟨x, ha, k, lim⟩ := h.lower hc.causalOn ordConnected_univ m (mem_univ 0)
        (by rw [lowerEnd_univ]; exact Frequently.of_forall fun _ =>
          (h.either (m trivial)).resolve_right (hn _))
      exact hc.past x ⟨k.left_mem, (h.shadow_sub_after ha k).trans (hc.mem _).2⟩
        (lowerEnd_univ (α := ℝ) ▸ lim)
    obtain ⟨_, ⟨t, _, rfl⟩, p, e⟩ :=
      h.cross (isPreconnected_univ.image _ hc.causalOn.continuousOn)
        m.image_subset ⟨_, mem_image_of_mem _ trivial, hb.choose_spec⟩
        ⟨_, mem_image_of_mem _ trivial, ha.choose_spec⟩
    exact ⟨t, p, h.domain_mark.mp (e ▸ hc.mem _), e⟩

lemma connected_domain (ho : IsOpen E) (hc : IsConnected E) :
    IsConnected (X.domain E) :=
  h.cauchy_domain.isConnected (h.toGoodOn.mono domain_sub) (h.open_domain ho)
    (hc.image _ h.embedding.continuous.continuousOn)

end Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Mission
