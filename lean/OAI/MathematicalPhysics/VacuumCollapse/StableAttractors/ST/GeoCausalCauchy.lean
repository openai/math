module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBoundary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalGlobalDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.ThickSub
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapping -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalFaces -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCompact -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalGlobal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGlueRelative -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasSub -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone

-- internal

/-!
# From Cauchy to global hyperbolicity

Working in open regular second-countable spacetimes:
* Assuming a set is Cauchy, we show that spacetime splits into two closed
  sides, its causal future and causal past. Each is a good subspacetime.
  When in addition `Slice` is assumed, they have spacelike boundary.
* The future side is one-sided Cauchy (`Based`); similarly for the past.
  We combine compactness results on each side from the file `Global`
  to deduce global hyperbolicity of the spacetime (`Cauchy.gh`).

Also two constructions:
* Gluing two one-sided Cauchy pieces to get the Cauchy property.
* Local existence of Cauchy patches (`TempoAt.exists_cauchy`).

A supplement in `More`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology

variable {S : ST} {A K : Set S} {p : S}

-- begin internal

private lemma cross_closed {B C : Set S} {x : ℝ → S} {I : Set ℝ} {a b : ℝ}
    (hx : S.Causal x I) (hi : IsPreconnected I)
    (hb : RelClosed S.pts B) (hc : RelClosed S.pts C) (hu : B ∪ C = S.pts)
    (ha : a ∈ I) (hd : b ∈ I) (hx₁ : x a ∈ B) (hx₂ : x b ∈ C) :
    ∃ t ∈ I, x t ∈ B ∩ C := by
  have cu : x '' I ⊆ closure B ∪ closure C :=
    hx.maps.image_subset.trans (hu ▸ union_subset_union subset_closure subset_closure)
  obtain ⟨_, ⟨t, ht, rfl⟩, htb, htc⟩ := isPreconnected_closed_iff.mp (hi.image x hx.cont)
    _ _ isClosed_closure isClosed_closure cu
    ⟨_, mem_image_of_mem _ ha, subset_closure hx₁⟩ ⟨_, mem_image_of_mem _ hd, subset_closure hx₂⟩
  exact ⟨t, ht, hb.of_closure (hx.maps ht) htb, hc.of_closure (hx.maps ht) htc⟩

-- end internal

namespace Cauchy

-- begin internal
-- Endless above p, staying strictly above it.

private lemma future_curve (hs : S.Regular 1) (ho : S.Open) (hc : S.SC) (hp : p ∈ S.pts) :
    ∃ x, S.Causal x (Ici 0) ∧ x 0 = p ∧ ¬ S.Ends x atTop ∧ ∀ t > 0, S.Lt p (x t) := by
  obtain ⟨q, hq⟩ := (hs.freq_lt (hs.good.open_iff.mp ho _ hp)).exists
  obtain ⟨_, ⟨y, v, hy, -, rfl, rfl⟩, -⟩ := hq.first_arc
  obtain ⟨z, hz, he, hn⟩ := exists_future_endless hs ho hc (hy.maps (right_mem_Icc.mpr zero_le_one))
  let g (t : ℝ) := t-1
  refine ⟨fun t => if t ≤ 1 then y t else z (g t), ?_, ite_eq_left zero_le_one, ?_, ?_⟩
  · apply (hy.causal hs ordConnected_Icc).ite
    · exact hz.comp (g := g) (by unfold g; fun_prop) (fun _ h => sub_nonneg.mpr (mem_Ici.mp h.2))
        (fun _ _ _ _ h => sub_le_sub_right h 1)
    · simp only [g, sub_self, he]
  · rintro ⟨r, hr, ht⟩
    refine hn ⟨r, hr, (ht.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Function.comp_apply, id, ite_eq_right (not_le.mpr (lt_add_of_pos_left 1 ht)), g,
      add_sub_cancel_right]
  · intro t ht
    beta_reduce
    split
    · exact hy.lt ht (Icc_subset_Icc le_rfl ‹_›)
    · apply (hy.lt zero_lt_one Subset.rfl).trans_le hs (hs.gated ho)
      rw [← he]
      exact hz.le (sub_nonneg.mpr (le_of_not_ge ‹_›)) Icc_subset_Ici_self

-- Extend in both directions to apply the Cauchy property.

private lemma to_dom (h : S.Cauchy A) (hs : S.Regular 1) (ho : S.Open) (hc : S.SC)
    (hp : p ∈ S.pts) (hn : p ∉ S.rev.Chron A) : p ∈ S.DomPlus A := by
  obtain ⟨y, hy, ey, ny, ly⟩ := future_curve hs ho hc hp
  refine ⟨hp, fun x hx ex nx => ?_⟩
  have hz : S.Causal (fun t => if t ≤ 0 then x t else y t) univ :=
    (hx.mono inter_subset_right).ite (hy.mono inter_subset_right) (ex.trans ey.symm)
  obtain ⟨t, ht⟩ := h.hit _ hz
    (by
      rintro ⟨q, hq, ht⟩
      refine nx ⟨q, hq, ht.congr' ?_⟩
      filter_upwards [eventually_le_atBot 0] with _ ht using ite_eq_left ht)
    (by
      rintro ⟨q, hq, ht⟩
      refine ny ⟨q, hq, ht.congr' ?_⟩
      filter_upwards [eventually_gt_atTop 0] with _ ht using ite_eq_right ht.not_ge)
  split at ht
  · exact ⟨t, ‹_›, ht⟩
  · exact (hn ⟨y t, ht, (ly t (lt_of_not_ge ‹_›)).rev⟩).elim

private lemma of_dom (hs : S.Regular 1) (ho : S.Open) (hc : S.SC) : S.DomPlus A ⊆ S.J A := by
  intro p hp
  obtain ⟨x, hx, rfl, hn⟩ := exists_past_endless hs ho hc hp.1
  obtain ⟨t, ht, ha⟩ := hp.2 x hx rfl hn
  exact ⟨_, ha, hx.le ht Icc_subset_Iic_self⟩

-- end internal

lemma inter (h : S.Cauchy A) (hs : S.Regular 1) :
    S.J A ∩ S.rev.J A = A := /-impl-/ by
  refine Subset.antisymm ?_ (subset_inter (subset_J h.sub) (subset_J (S := S.rev) h.sub))
  rintro p ⟨⟨x, hx, hl⟩, y, hy, hl'⟩
  exact (h.acausal hx hy hl (hl'.unrev hs)) ▸ hx

variable (h : S.Cauchy A) (hs : S.Regular 1) (ho : S.Open) (hc : S.SC)
include h hs ho hc

lemma J_eq_sdiff : S.J A = S.pts \ S.rev.Chron A := /-impl-/ by
  apply Subset.antisymm
  · rintro p ⟨x, hx, hl⟩
    refine ⟨hl.right, ?_⟩
    rintro ⟨y, hy, ht⟩
    exact h.acausal.not_lt hs hx hy (hl.trans_lt hs (hs.gated ho) ht.unrev)
  · exact fun _ hp => of_dom hs ho hc (h.to_dom hs ho hc hp.1 hp.2)

lemma split (hp : p ∈ S.pts) :
    p ∈ A ∨ p ∈ S.Chron A ∨ p ∈ S.rev.Chron A := /-impl-/ by
  by_cases hf : p ∈ S.Chron A
  · exact .inr (.inl hf)
  by_cases hb : p ∈ S.rev.Chron A
  · exact .inr (.inr hb)
  refine .inl ?_
  rw [← h.inter hs, h.J_eq_sdiff hs ho hc, (h.rev hs).J_eq_sdiff hs.rev ho hc,
    Chron_rev_rev]
  exact ⟨⟨hp, hb⟩, hp, hf⟩

lemma exists_lt_J (hp : p ∈ S.pts) :
    ∃ q ∈ S.J A, S.Lt p q := /-impl-/ by
  by_cases hn : p ∈ S.rev.Chron A
  · obtain ⟨q, hq, hl⟩ := hn
    exact ⟨q, subset_J h.sub hq, hl.unrev⟩
  have hpj : p ∈ S.J A := by rw [h.J_eq_sdiff hs ho hc]; exact ⟨hp, hn⟩
  obtain ⟨q, hq⟩ := (hs.freq_lt (hs.good.open_iff.mp ho _ hp)).exists
  exact ⟨q, (hq.le hs).mem_J hpj, hq⟩

lemma J_eq : S.J A = A ∪ S.Chron A := /-impl-/ by
  refine Subset.antisymm ?_ (union_subset (subset_J h.sub) (Chron_subset_J hs))
  rw [h.J_eq_sdiff hs ho hc]
  intro p hp
  exact (h.split hs ho hc hp.1).imp_right (fun h => h.resolve_right hp.2)

lemma relClosed_J : RelClosed S.pts (S.J A) := /-impl-/ by
  rw [h.J_eq_sdiff hs ho hc]
  exact (relOpen_Chron hs.rev (hs.rev.gated ho) A).relClosed_diff

lemma relClosed : RelClosed S.pts A := /-impl-/ by
  rw [← h.inter hs]
  exact (h.relClosed_J hs ho hc).inter ((h.rev hs).relClosed_J hs.rev ho hc)

lemma domPlus : S.DomPlus A = S.J A := /-impl-/ by
  refine Subset.antisymm (of_dom hs ho hc) ?_
  rw [h.J_eq_sdiff hs ho hc]
  exact fun _ hp => h.to_dom hs ho hc hp.1 hp.2

lemma union : S.J A ∪ S.rev.J A = S.pts := /-impl-/ by
  refine Subset.antisymm (union_subset J_subset (J_subset (S := S.rev))) ?_
  rw [h.J_eq_sdiff hs ho hc]
  intro p hp
  by_cases hn : p ∈ S.rev.Chron A
  · exact .inr (Chron_subset_J hs.rev hn)
  · exact .inl ⟨hp, hn⟩

set_option linter.unusedSectionVars false in -- keep uniform arguments
lemma thickSub_J : S.ThickSub (S.J A) := /-impl-/ by
  apply (relOpen_Chron hs (hs.gated ho) A).thickSub.sandwich
  · exact inter_subset_right.trans (Chron_subset_J hs)
  · rw [inter_eq_self_of_subset_right Chron_subset]
    exact inter_subset_right.trans (J_subset_closure hs ho)

set_option linter.unusedSectionVars false in -- keep uniform arguments
lemma interior_J : (S.sub (S.J A)).Interior p ↔ p ∈ S.Chron A := /-impl-/ by
  refine (Atlas.interior_sub_iff hs.good).trans ⟨?_, ?_⟩
  · rintro ⟨hp, hn⟩
    obtain ⟨q, hq, x, hx, hl⟩ := ((hs.freq_gt hp).and_eventually hn).exists
    exact ⟨x, hx, hl.trans_lt hs (hs.gated ho) hq⟩
  · intro hp
    exact ⟨hs.good.open_iff.mp ho _ (Chron_subset hp),
      mem_of_superset ((relOpen_Chron hs (hs.gated ho) A).2 p hp) (Chron_subset_J hs)⟩

-- begin internal

omit h hc in
private lemma side_pos (hp : p ∈ S.pts)
    (ha : p ∈ A) {f : S → ℝ} (hf : S.TempoAt f p)
    (he : ∀ᶠ q in 𝓝[S.pts] p, q ∈ A ↔ f q = 0) :
    ∀ᶠ q in 𝓝[S.pts] p, 0 ≤ f q → q ∈ S.J A := by
  obtain ⟨D, hd, hdp, hi⟩ := exists_relOpen hp (he.and (hf.eventually hs hp))
  obtain ⟨r, -, hl⟩ := ((inGate_out hs (hs.good.open_iff.mp ho _ hp)).freq_ltIn hs.rev hp (hd.2 p hdp)).exists
  have ht : ∀ x ∈ D, S.TempoAt f x := fun _ hx => (hi hx).2
  have hfr : f r ≤ 0 := ((hl.unrev.leIn hs).tempo ht).trans_eq ((hi hdp).1.mp ha)
  have ct : ContinuousOn f D := fun _ hx =>
    ((ht _ hx).reg.continuousWithinAt hs.good (hd.1 hx)).mono hd.1
  obtain ⟨U, hu, V, hv, hv'⟩ := hl.unrev.near hs (hs.gated ho) hd
  filter_upwards [hv] with q hq hpos
  obtain ⟨x, hx, hm, rfl, rfl⟩ := (hv' r (mem_of_mem_nhdsWithin hl.right hu) q hq).leIn hs
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one (ct.comp hx.cont hm)
    (show 0 ∈ _ from ⟨hfr, hpos⟩)
  exact ⟨x t, (hi (hm ht)).1.mpr he, hx.le ht.2 (Icc_subset_Icc ht.1 le_rfl)⟩

-- end internal

set_option linter.unusedSectionVars false in -- keep uniform arguments
/-- Near a point where the slice is a temporal level, the future side is
the corresponding superlevel set. -/
lemma side (hp : p ∈ A) {f : S → ℝ} (hf : S.TempoAt f p)
    (he : ∀ᶠ q in 𝓝[S.pts] p, q ∈ A ↔ f q = 0) :
    ∀ᶠ q in 𝓝[S.pts] p, q ∈ S.J A ↔ 0 ≤ f q := /-impl-/ by
  have hp' := h.sub hp
  have hf' := side_pos hs ho hp' hp hf he
  have hb' := side_pos hs.rev ho hp' hp (hf.rev hs hp') (by
    simpa only [Pi.neg_apply, neg_eq_zero] using he)
  filter_upwards [he, hf', hb'] with q he hf hb
  refine ⟨fun hq => ?_, hf⟩
  rcases le_total 0 (f q) with hy | hy
  · exact hy
  · exact le_of_eq (he.mp ((h.inter hs) ▸ (show q ∈ _ from ⟨hq, hb (neg_nonneg.mpr hy)⟩))).symm

lemma base (ha : S.Slice A) :
    (S.sub (S.J A)).Base A := /-impl-/ by
  have hr := hs.sub (h.thickSub_J hs ho hc)
  have hl := (hs.gated ho).lc.sub_closed (h.relClosed_J hs ho hc)
  have hi (x) (hx : x ∈ (S.sub (S.J A)).pts) (hn : x ∉ A) :
      (S.sub (S.J A)).Interior x := by
    rw [h.interior_J hs ho hc]
    have hx' := hx.2
    rw [h.J_eq hs ho hc] at hx'
    exact hx'.resolve_left hn
  have hm : A ⊆ (S.sub (S.J A)).pts := subset_inter h.sub (subset_J h.sub)
  refine ⟨hm, ?_, hi⟩
  intro p hp
  obtain ⟨f, hf, he⟩ := ha.defines p hp
  have ht := hf.sub hs hr (hm hp)
  refine ⟨f, ⟨hm hp, hp, ht.reg, ?_, ?_, ?_, hl _ (hm hp), ?_⟩, ht⟩
  · have hv := (hr.oriented p (hm hp)).timelike_dual
    exact ⟨_, (ht.pos _ hv.future hv.ne).ne'⟩
  · exact he.filter_mono (nhdsWithin_mono _ inter_subset_left)
  · filter_upwards [(h.side hs ho hc hp hf he).filter_mono
      (nhdsWithin_mono _ inter_subset_left), self_mem_nhdsWithin] with q hq hqm
    exact hq.mp hqm.2
  · filter_upwards [self_mem_nhdsWithin] with q hq using hi q hq

lemma based : (S.sub (S.J A)).Based := /-impl-/ by
  have hr := hs.sub (h.thickSub_J hs ho hc)
  intro x hx
  obtain ⟨hx, hm⟩ := (sub_causal hs hr).mp hx
  by_cases he : S.Ends x atBot
  · obtain ⟨p, hp, ht⟩ := he
    have hp' := (h.relClosed_J hs ho hc).of_closure hp (mem_closure_of_tendsto ht
      ((eventually_le_atBot 0).mono fun _ h => hm h))
    exact ⟨p, ⟨hp, hp'⟩, ht⟩
  · have hj := hm self_mem_Iic
    rw [← h.domPlus hs ho hc] at hj
    obtain ⟨t, ht, ha⟩ := hj.2 x hx rfl he
    apply (he _).elim
    refine ⟨x t, h.sub ha, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_le_atBot t] with s hs
    obtain ⟨p, hp, hl⟩ := hm (hs.trans ht)
    have hst := hx.le hs (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr ht))
    exact (h.acausal.eq hp ha (hl.trans hst)).symm.trans (h.acausal hp ha hl hst)

-- begin internal

section

variable {q : S}

private lemma cross_aux (hpq : S.Le p q) (hp : p ∈ S.rev.J A) (hq : q ∈ S.J A) :
    ∃ r ∈ A, S.Le p r ∧ S.Le r q := by
  obtain ⟨x, hx, -, rfl, rfl⟩ := hpq
  obtain ⟨t, ht, ha⟩ := cross_closed hx isPreconnected_Icc (h.relClosed_J hs ho hc)
    ((h.rev hs).relClosed_J hs.rev ho hc) (h.union hs ho hc)
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one) hq hp
  rw [h.inter hs] at ha
  exact ⟨_, ha, hx.le ht.1 (Icc_subset_Icc le_rfl ht.2),
    hx.le ht.2 (Icc_subset_Icc ht.1 le_rfl)⟩

private lemma sub_le_J (hp : p ∈ S.J A) (hl : S.Le p q) :
    (S.sub (S.J A)).Le p q :=
  (sub_le hs (hs.sub (h.thickSub_J hs ho hc))).mpr
    (causalConvex_J.leIn hp (hl.mem_J hp) hl)

private lemma antisymm_J (hp : p ∈ S.J A) (hl : S.Le p q) (hl' : S.Le q p) : p = q :=
  (h.based hs ho hc).antisymm (h.sub_le_J hs ho hc hp hl)
    (h.sub_le_J hs ho hc (hl.mem_J hp) hl')

variable {ι : Type} {l : Ultrafilter ι} {x y z : ι → S}

private lemma limit_J (hq : q ∈ S.pts) (hy : Tendsto y (l : Filter ι) (𝓝 q))
    (hx : ∀ᶠ i in (l : Filter ι), x i ∈ S.J A)
    (he : ∀ᶠ i in (l : Filter ι), S.Le (x i) (y i)) :
    ∃ p ∈ S.J A, S.Le p q ∧ Tendsto x (l : Filter ι) (𝓝 p) := by
  have hr := hs.sub (h.thickSub_J hs ho hc)
  have cl := h.relClosed_J hs ho hc
  have hq' := cl.of_closure hq
    (mem_closure_of_tendsto hy ((he.and hx).mono (fun _ hi => hi.1.mem_J hi.2)))
  have : SecondCountableTopology S.pts := hc
  have hsc : (S.sub (S.J A)).SC :=
    (IsEmbedding.inclusion (show (S.sub (S.J A)).pts ⊆ S.pts from inter_subset_left)
    ).isInducing.secondCountableTopology
  obtain ⟨p, hpq, ht⟩ := (h.based hs ho hc).limit_past hr ((hs.gated ho).lc.sub_closed cl)
    hsc ⟨hq, hq'⟩ hy ((hx.and he).mono fun _ hi => h.sub_le_J hs ho hc hi.1 hi.2)
  exact ⟨p, hpq.left.2, ((sub_le hs hr).mp hpq).le, ht⟩

private lemma split_eventually (hx : ∀ᶠ i in (l : Filter ι), x i ∈ S.pts) :
    (∀ᶠ i in (l : Filter ι), x i ∈ S.J A) ∨ (∀ᶠ i in (l : Filter ι), x i ∈ S.rev.J A) :=
  Ultrafilter.eventually_or.mp (hx.mono fun i hi => show x i ∈ S.J A ∪ S.rev.J A by
    rw [h.union hs ho hc]; exact hi)

-- Verify the compactness condition of gh_of_limits when y is on the
-- future side. Use both one-sided results when x is on the past side:
-- factor through points on A via cross_aux, then use limit_J on each side
-- (so these intermediate points also have a limit).

private lemma bound_J (hp : p ∈ S.pts) (hq : q ∈ S.pts)
    (hx : Tendsto x (l : Filter ι) (𝓝 p)) (hz : Tendsto z (l : Filter ι) (𝓝 q))
    (hxy : ∀ᶠ i in (l : Filter ι), S.Le (x i) (y i))
    (hyz : ∀ᶠ i in (l : Filter ι), S.Le (y i) (z i))
    (hye : ∀ᶠ i in (l : Filter ι), y i ∈ S.J A) :
    ∃ r, S.Le p r ∧ S.Le r q ∧ Tendsto y (l : Filter ι) (𝓝 r) := by
  obtain ⟨r, -, hrq, hy⟩ := h.limit_J hs ho hc hq hz hye hyz
  refine ⟨r, ?_, hrq, hy⟩
  rcases h.split_eventually hs ho hc (hxy.mono fun _ hi => hi.left) with hx' | hx'
  · obtain ⟨p', -, hl, ht⟩ := h.limit_J hs ho hc hrq.left hy hx' hxy
    exact tendsto_nhds_unique ht hx ▸ hl
  · have he : ∀ᶠ i in (l : Filter ι), ∃ a ∈ A, S.Le (x i) a ∧ S.Le a (y i) := by
      filter_upwards [hxy, hx', hye] with i hl hx hy using h.cross_aux hs ho hc hl hx hy
    obtain ⟨b, he⟩ := he.choice
    simp only [eventually_and] at he
    obtain ⟨hb, hxb, hby⟩ := he
    obtain ⟨a, -, har, ha⟩ := h.limit_J hs ho hc hrq.left hy
      (hb.mono fun _ hi => subset_J h.sub hi) hby
    obtain ⟨a', -, hap, ha'⟩ := (h.rev hs).limit_J hs.rev ho hc hp hx
      (hb.mono fun _ hi => subset_J (S := S.rev) h.sub hi)
      (hxb.mono fun _ hi => hi.rev hs)
    obtain rfl := tendsto_nhds_unique ha ha'
    exact (hap.unrev hs).trans har

end

-- end internal

lemma gh : S.GH := /-impl-/ by
  apply gh_of_limits hs
  · intro p q hpq hqp
    have hp : p ∈ S.J A ∪ S.rev.J A := by rw [h.union hs ho hc]; exact hpq.left
    rcases hp with hp | hp
    · exact h.antisymm_J hs ho hc hp hpq hqp
    · exact (h.rev hs).antisymm_J hs.rev ho hc hp (hqp.rev hs) (hpq.rev hs)
  · intro _ _ x y z p q hp hq hx hz hxy hyz
    rcases h.split_eventually hs ho hc (hyz.mono fun _ hi => hi.left) with he | he
    · exact h.bound_J hs ho hc hp hq hx hz hxy hyz he
    · obtain ⟨r, hqr, hrp, hy⟩ := (h.rev hs).bound_J hs.rev ho hc hq hp hz hx
        (hyz.mono fun _ hi => hi.rev hs) (hxy.mono fun _ hi => hi.rev hs) he
      exact ⟨r, hrp.unrev hs, hqr.unrev hs, hy⟩

lemma compact_trunc_past (hk : K ⊆ S.pts) (hK : IsCompact K) :
    IsCompact (S.rev.J K ∩ S.J A) := /-impl-/ by
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro l he
  obtain ⟨he, hx⟩ := inter_mem_iff.mp (le_principal_iff.mp he)
  obtain ⟨q, hq, y, hy, he⟩ := pick_J (S := S.rev) hK he
  obtain ⟨p, hp, hpq, ht⟩ := h.limit_J hs ho hc (x := id) (hk hq) hy hx
    (he.mono fun _ hi => hi.unrev hs)
  exact ⟨p, ⟨⟨q, hq, hpq.rev hs⟩, hp⟩, tendsto_id'.mp ht⟩

lemma compact_trunc_future (hk : K ⊆ S.pts) (hK : IsCompact K) :
    IsCompact (S.J K ∩ S.rev.J A) := /-impl-/ by
  rw [← J_rev_rev S K]
  exact (h.rev hs).compact_trunc_past hs.rev ho hc hk hK

end Cauchy

-- begin internal

private lemma emb_minimal {T : ST} (hs : S.Regular 1) (ht : T.Regular 1)
    {B : Set T} (hb : T.Base B) {i : T → S} (hi : T.ConeEmb S i)
    {p q : S} (hpq : S.LeIn (i '' T.pts) p q) (hq : q ∈ i '' B) :
    p = q := by
  obtain ⟨x, hx, rfl⟩ := hpq.left_mem
  obtain ⟨y, hy, rfl⟩ := hq
  exact congrArg i ((hb.face y hy).minimal ht
    ((hi.leIn ht hs Subset.rfl hx (hb.sub hy)).mp hpq))

-- The past piece D in a gluing is indeed a past set.

private lemma past_other {T : ST} (hs : S.Regular 1) (ht : T.Regular 1)
    {B : Set T} (hb : T.Base B) {i : T → S} (hi : T.ConeEmb S i)
    {D : Set S} (cd : RelClosed S.pts D) (ci : RelClosed S.pts (i '' T.pts))
    (cover : D ∪ i '' T.pts = S.pts) (seam : D ∩ i '' T.pts = i '' B)
    {p q : S} (hpq : S.Le p q) (hq : q ∈ D) :
    p ∈ D := by
  rcases (show p ∈ D ∪ i '' T.pts from cover.symm ▸ hpq.left) with hp | hp
  · exact hp
  obtain ⟨E, cE, he⟩ := relClosed_iff.mp ci
  have h : ∃ r ∈ D, S.LeIn (S.pts ∩ E) p r := by
    rw [he] at hp
    rcases (hpq.rev hs).entry cE hp.2 with hl | ⟨r, hr, -, hl⟩
    · exact ⟨q, hq, hl.unrev hs⟩
    · refine ⟨r, cd.of_closure hl.left (closure_mono ?_ hr), hl.unrev hs⟩
      rintro x ⟨hx, hn⟩
      rcases (show x ∈ D ∪ i '' T.pts from cover.symm ▸ hx) with h | h
      · exact h
      · rw [he] at h
        exact (hn h.2).elim
  rw [← he] at h
  obtain ⟨r, hr, hl⟩ := h
  rwa [emb_minimal hs ht hb hi hl (by rw [← seam]; exact ⟨hr, hl.right_mem⟩)]

private lemma emb_escape {T : ST} (hs : S.Regular 1) (ht : T.Regular 1)
    (hb : T.Based) {i : T → S} (hi : T.ConeEmb S i) {x : ℝ → S}
    (hx : S.Causal x univ) (hn : ¬ S.Ends x atBot) :
    ∃ t, x t ∉ i '' T.pts := by
  by_contra! hm
  obtain ⟨y, hy, he⟩ := hi.lift ht hs hx univ_nonempty (fun _ _ => hm _)
  obtain ⟨q, hq, ht⟩ := hb y (hy.mono (subset_univ _))
  rw [← show i ∘ y = x from funext fun t => he (mem_univ t)] at hn
  exact hn ⟨i q, hi.emb.maps hq, (hi.emb.cont q hq).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht, .of_forall fun _ => hy.maps (mem_univ _)⟩)⟩

-- end internal

/-- Gluing a spacetime from two one-sided Cauchy pieces. -/
lemma cauchy_of_sides (hs : S.Regular 1)
    {P F : ST} (hp : P.Regular 1) (hf : F.Regular 1)
    {Ap : Set P} {Af : Set F}
    (hbp : P.Base Ap) (hbf : F.Base Af) (hep : P.Based) (hef : F.Based)
    {i : P → S} (hi : P.ConeEmb S.rev i) {j : F → S} (hj : F.ConeEmb S j)
    (ci : RelClosed S.pts (i '' P.pts)) (cj : RelClosed S.pts (j '' F.pts))
    (cover : i '' P.pts ∪ j '' F.pts = S.pts)
    (seam : i '' P.pts ∩ j '' F.pts = A)
    (ai : i '' Ap = A) (aj : j '' Af = A) :
    S.Cauchy A := /-impl-/ by
  have ha : A ⊆ i '' P.pts := by rw [← seam]; exact inter_subset_left
  refine ⟨ha.trans ci.subset, ?_, ?_⟩
  · intro x y z hx hz hxy hyz
    have hl : S.LeIn (i '' P.pts) x y := by
      apply hxy.shrink
      intro w _ hw
      exact past_other hs hf hbf hj ci cj cover (seam.trans aj.symm) (hw.trans hyz) (ha hz)
    exact (emb_minimal hs.rev hp hbp hi (hl.rev hs) (by rwa [ai])).symm
  · intro x hx nb nt
    obtain ⟨t, ht⟩ := emb_escape hs hf hef hj hx nb
    have hr : S.rev.Causal (fun t => x (-t)) univ :=
      hx.comp_rev hs continuous_neg.continuousOn (mapsTo_univ _ _) (fun _ _ _ _ h => neg_le_neg h)
    obtain ⟨u, hu⟩ := emb_escape hs.rev hp hep hi hr (by
      rintro ⟨q, hq, ht⟩
      exact nt ⟨q, hq, by simpa only [Function.comp_def, neg_neg] using! ht.comp tendsto_neg_atTop_atBot⟩)
    have hm (t) : x t ∈ i '' P.pts ∪ j '' F.pts := by rw [cover]; exact hx.maps (mem_univ _)
    obtain ⟨v, -, hv⟩ := cross_closed hx isPreconnected_univ ci cj cover (mem_univ t) (mem_univ (-u))
      ((hm t).resolve_right ht) ((hm (-u)).resolve_left hu)
    exact ⟨v, seam ▸ hv⟩

-- begin internal
-- Get an endpoint by monotonicity relative to a closed comparison relation.

private lemma compact_end {x : ℝ → S} (ck : IsCompact K) (hm : ∀ t, x t ∈ K)
    {R : S → S → Prop} (cl : IsClosed {z : S × S | R z.1 z.2})
    (ha : ∀ {p q}, R p q → R q p → p = q)
    {l : Filter ℝ} [l.NeBot] (hx : ∀ t, ∀ᶠ s in l, R (x s) (x t)) :
    ∃ p ∈ K, Tendsto x l (𝓝 p) ∧ ∀ t, R p (x t) := by
  have he : ∀ᶠ t in l, x t ∈ K := .of_forall hm
  have bound {q} (hq : MapClusterPt q l x) (t) : R q (x t) :=
    (cl.preimage (continuous_id.prodMk continuous_const)).mem_of_mapClusterPt hq (hx t)
  have bound' {q r} (hq : MapClusterPt q l x) (hr : MapClusterPt r l x) : R q r :=
    (cl.preimage (continuous_const.prodMk continuous_id)).mem_of_mapClusterPt hr
      (.of_forall (bound hq))
  obtain ⟨p, hp, hcp⟩ := ck.exists_mapClusterPt (le_principal_iff.mpr he)
  exact ⟨p, hp, ck.tendsto_nhds_of_unique_mapClusterPt he
    (fun _ _ hq => ha (bound' hq hcp) (bound' hcp hq)), bound hcp⟩

-- A small open lower set around a minimal point, inside K.

private lemma lower_patch (hp : p ∈ S.pts) (hn : K ∈ 𝓝[S.pts] p)
    (hk : K ⊆ S.pts) (ck : IsCompact K)
    {R : S → S → Prop} (cl : IsClosed {z : S × S | R z.1 z.2})
    (tr : ∀ {x y z}, R x y → R y z → R x z)
    (ha : ∀ {x}, R x p → x = p) :
    ∃ D, RelOpen S.pts D ∧ p ∈ D ∧ D ⊆ K ∧
      ∀ {x y}, x ∈ K → R x y → y ∈ D → x ∈ D := by
  obtain ⟨V, hv, hpv, hi⟩ := mem_nhdsWithin.mp hn
  refine ⟨{y ∈ V ∩ S.pts | ∀ x ∈ K, R x y → x ∈ V},
    ⟨fun _ h => h.1.2, fun y hy => ?_⟩,
    ⟨⟨hpv, hp⟩, fun _ _ h => ha h ▸ hpv⟩, fun _ h => hi h.1,
    ?_⟩
  · have he : ∀ᶠ z in 𝓝 y, ∀ x ∈ K, R x z → x ∈ V := by
      refine ck.eventually_forall_of_forall_eventually fun x hx => ?_
      by_cases h : R x y
      · filter_upwards [continuous_snd.continuousAt (hv.mem_nhds (hy.2 x hx h))]
          with _ hz _ using hz
      · filter_upwards [continuous_swap.continuousAt (cl.isOpen_compl.mem_nhds h)]
          with _ hz hr using (hz hr).elim
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [hv.mem_nhds hy.1.1, he] with _ hz h hz' using ⟨⟨hz, hz'⟩, h⟩
  · exact fun hx h hy => ⟨⟨hy.2 _ hx h, hk hx⟩, fun _ hz g => hy.2 _ hz (tr g h)⟩

-- end internal

/-- Small Cauchy patches around a temporal slice. -/
lemma TempoAt.exists_cauchy {f : S → ℝ} (hf : S.TempoAt f p) (hs : S.Regular 1)
    (hp : p ∈ S.pts) (hl : S.LCAt p)
    {U : Set S} (hu : U ∈ 𝓝[S.pts] p) :
    ∃ D, RelOpen S.pts D ∧ p ∈ D ∧ D ⊆ U ∧
      (S.sub D).Cauchy {q ∈ D | f q = f p} := /-impl-/ by
  obtain ⟨K, hn, hi, ck⟩ := hl.exists_compact hp (inter_mem hu (hf.eventually hs hp))
  have hk : K ⊆ S.pts := hi.trans inter_subset_left
  have ht : ∀ x ∈ K, S.TempoAt f x := fun _ hx => (hi hx).2.2
  have ct : ContinuousOn f K := fun _ hx =>
    ((ht _ hx).reg.continuousWithinAt hs.good (hk hx)).mono hk
  have cl := compact_leIn hs hk ck ht
  have eq {x y} (hl : S.LeIn K x y) (he : f y ≤ f x) : x = y :=
    by_contra fun hne => (hl.strict hs ht hne).not_ge he
  -- Order by causal steps away from the slice; on each side this is
  -- just causal order (restricted to K) or its opposite.
  let R x y :=
    (x ∈ K ∧ f p ≤ f x) ∧ S.LeIn K x y ∨
    (x ∈ K ∧ f x ≤ f p) ∧ S.LeIn K y x
  have cr : IsClosed {z : S × S | R z.1 z.2} := by
    have half {A : Set ℝ} (hA : IsClosed A) : IsClosed {z : S × S | z.1 ∈ K ∧ f z.1 ∈ A} :=
      (ct.preimage_isClosed_of_isClosed ck.isClosed hA).preimage continuous_fst
    exact ((half isClosed_Ici).inter cl.isClosed).union
      ((half isClosed_Iic).inter (cl.isClosed.preimage continuous_swap))
  have tr : ∀ {x y z}, R x y → R y z → R x z := by
    rintro x y z (⟨hx, h⟩ | ⟨hx, h⟩) (⟨hy, g⟩ | ⟨hy, g⟩)
    · exact .inl ⟨hx, h.trans g⟩
    · obtain rfl := eq h (hy.2.trans hx.2)
      exact .inr ⟨hy, g⟩
    · obtain rfl := eq h (hx.2.trans hy.2)
      exact .inl ⟨hy, g⟩
    · exact .inr ⟨hx, g.trans h⟩
  have antisym : ∀ {x y}, R x y → R y x → x = y := by
    rintro x y (⟨hx, h⟩ | ⟨hx, h⟩) (⟨hy, g⟩ | ⟨hy, g⟩)
    · exact eq h (g.tempo ht)
    · exact eq h (hy.2.trans hx.2)
    · exact (eq h (hx.2.trans hy.2)).symm
    · exact eq g (h.tempo ht)
  obtain ⟨D, hd, hpd, hdk, down⟩ := lower_patch hp hn hk ck cr tr (by
    rintro x (⟨hx, h⟩ | ⟨hx, h⟩)
    · exact eq h hx.2
    · exact (eq h hx.2).symm)
  have hr := hs.sub hd.thickSub
  refine ⟨D, hd, hpd, fun _ hx => (hi (hdk hx)).2.1,
    ⟨fun _ hx => ⟨hd.1 hx.1, hx.1⟩, ?_, ?_⟩⟩
  · intro x y z hx hz hxy hyz
    have hl := ((sub_le hs hr).mp hyz).mono hdk
    apply eq (((sub_le hs hr).mp hxy).mono hdk)
    exact (hl.tempo ht).trans_eq (hz.2.trans hx.2.symm)
  · intro x hx nb nt
    obtain ⟨hx, hxd⟩ := (sub_causal hs hr).mp hx
    have hm (t) := hdk (hxd (mem_univ t))
    have le {s t} (h : s ≤ t) : S.LeIn K (x s) (x t) :=
      hx.leIn h (subset_univ _) (fun u _ => hm u)
    have endpoint {l : Filter ℝ} [l.NeBot] (hl : ∀ t, ∀ᶠ s in l, R (x s) (x t)) :
        (S.sub D).Ends x l := by
      obtain ⟨q, hq, ht, hb⟩ := compact_end ck hm cr antisym hl
      exact ⟨q, ⟨hk hq, down hq (hb 0) (hxd (mem_univ _))⟩, ht⟩
    -- Staying above gives a past endpoint; staying below gives a future one.
    obtain ⟨a, ha⟩ : ∃ a, f (x a) ≤ f p := by
      by_contra! hn
      exact nb (endpoint fun t => (eventually_le_atBot t).mono fun s h =>
        .inl ⟨⟨hm s, (hn s).le⟩, le h⟩)
    obtain ⟨b, hb⟩ : ∃ b, f p ≤ f (x b) := by
      by_contra! hn
      exact nt (endpoint fun t => (eventually_ge_atTop t).mono fun s h =>
        .inr ⟨⟨hm s, (hn s).le⟩, le h⟩)
    obtain ⟨t, ht, he⟩ := isPreconnected_univ.intermediate_value (mem_univ a) (mem_univ b)
      (ct.comp hx.cont fun t _ => hm t) (show f p ∈ _ from ⟨ha, hb⟩)
    exact ⟨t, hxd ht, he⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
