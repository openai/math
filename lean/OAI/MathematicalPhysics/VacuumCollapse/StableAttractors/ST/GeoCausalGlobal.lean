module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBoundary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalGlobalDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.GeoAtlasMaps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGlueRelative -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalEndpoints -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapping -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalFaces -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCompact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular

-- internal

/-!
# Global causal properties, one-sided developments

After some facts about causal convexity and global hyperbolicity (`GH`), we
introduce a past-descent technique to prove
* `exists_endless_of_pred`: continuous induction along the causal order;
* `Based.limit_past`: the main compactness theorem here; the one-sided
  Cauchy condition (`Based`) implies "properness" of the projection
  of the causal relation onto the later endpoint.

We deduce global hyperbolicity from `Based`. The full Cauchy → global
hyperbolicity implication will follow in the file `Cauchy`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology

variable {S T : ST} {p q r : S} {A B D K : Set S}

/-! ## Causal convexity -/

lemma CausalConvex.leIn (h : S.CausalConvex D) (hp : p ∈ D) (hq : q ∈ D) (hpq : S.Le p q) :
    S.LeIn D p q := /-impl-/ by
  exact hpq.shrink (fun _ => h hp hq)

lemma CausalConvex.ltIn (h : S.CausalConvex D) (hs : S.Regular 1)
    (hp : p ∈ D) (hq : q ∈ D) (hpq : S.Lt p q) :
    S.LtIn D p q := /-impl-/ by
  exact hpq.shrink hs (fun _ => h hp hq)

lemma CausalConvex.inter (h : S.CausalConvex A) (h' : S.CausalConvex B) :
    S.CausalConvex (A ∩ B) := /-impl-/ by
  exact fun _ _ _ hp hq ha hb => ⟨h hp.1 hq.1 ha hb, h' hp.2 hq.2 ha hb⟩

lemma CausalConvex.rev (h : S.CausalConvex D) (hs : S.Regular 1) : S.rev.CausalConvex D := /-impl-/ by
  exact fun _ _ _ hp hq ha hb => h hq hp (hb.unrev hs) (ha.unrev hs)

lemma causalConvex_J : S.CausalConvex (S.J A) := /-impl-/ by
  exact fun _ _ _ hp _ ha _ => ha.mem_J hp

lemma causalConvex_Chron (hs : S.Regular 1) (hg : S.Gated) :
    S.CausalConvex (S.Chron A) := /-impl-/ by
  exact fun _ _ _ hp _ ha _ => mem_Chron_of_le hs hg hp ha

lemma Strong.exists_causalConvex (h : S.Strong) (hp : p ∈ S.pts) (hd : D ∈ 𝓝[S.pts] p) :
    ∃ V ∈ 𝓝[S.pts] p, V ⊆ S.pts ∩ D ∧ S.CausalConvex V := /-impl-/ by
  obtain ⟨v, hv, hv'⟩ := h _ hp D hd
  refine ⟨{q | ∃ a ∈ v, ∃ c ∈ v, S.Le a q ∧ S.Le q c}, ?_, ?_, ?_⟩
  · filter_upwards [hv, self_mem_nhdsWithin] with q hq hq'
    exact ⟨q, hq, q, hq, .refl hq', .refl hq'⟩
  · rintro q ⟨a, ha, c, hc, ha', hc'⟩
    exact ⟨ha'.right, hv' ha hc ha' hc'⟩
  · rintro x y z ⟨a, ha, -, -, ha', -⟩ ⟨-, -, c, hc, -, hc'⟩ hxy hyz
    exact ⟨a, ha, c, hc, ha'.trans hxy, hyz.trans hc'⟩

lemma Strong.exists_causalConvex_open (h : S.Strong) (hs : S.Regular 1)
    (hg : S.Gated) (hp : S.Interior p) (hd : D ∈ 𝓝[S.pts] p) :
    ∃ V, RelOpen S.pts V ∧ p ∈ V ∧ V ⊆ D ∧ S.CausalConvex V := /-impl-/ by
  obtain ⟨v, hv, hv'⟩ := h _ hp.1 D hd
  obtain ⟨a, hap, ha⟩ := ((hs.freq_gt hp).and_eventually hv).exists
  obtain ⟨b, hpb, hb⟩ := ((hs.freq_lt hp).and_eventually hv).exists
  refine ⟨{q | S.Lt a q ∧ S.Lt q b}, ⟨fun q hq => hq.1.right, ?_⟩, ⟨hap, hpb⟩, ?_, ?_⟩
  · rintro q ⟨ha', hb'⟩
    exact (ha'.eventually_right hs hg).and (hb'.eventually_left hs hg)
  · exact fun q hq => hv' ha hb (hq.1.le hs) (hq.2.le hs)
  · rintro x y z hx hz hxy hyz
    exact ⟨hx.1.trans_le hs hg hxy, hyz.trans_lt hs hg hz.2⟩

/-! ## Compact order arguments -/

-- begin internal

private lemma limit_in {ι : Type*} {X : Type*} [TopologicalSpace X] {l : Ultrafilter ι}
    {K : Set X} {x : ι → X} (hc : IsCompact K) (he : ∀ᶠ i in (l : Filter ι), x i ∈ K) :
    ∃ p ∈ K, Tendsto x (l : Filter ι) (𝓝 p) :=
  isCompact_iff_ultrafilter_le_nhds.mp hc (l.map x) (le_principal_iff.mpr he)

/-- If we're eventually in J(K), extract a convergent family of K-predecessors. -/
private lemma pick_J {l : Ultrafilter S} (hc : IsCompact K) (he : S.J K ∈ l) :
    ∃ p ∈ K, ∃ x, Tendsto x (l : Filter S) (𝓝 p) ∧
      ∀ᶠ y in (l : Filter S), S.Le (x y) y := by
  change ∀ᶠ y in (l : Filter S), ∃ x ∈ K, S.Le x y at he
  obtain ⟨x, hx⟩ := he.choice
  obtain ⟨p, hp, ht⟩ := limit_in hc (eventually_and.mp hx).1
  exact ⟨p, hp, x, ht, (eventually_and.mp hx).2⟩

-- end internal

namespace GH

lemma le_of_tendsto (h : S.GH) {ι : Type*} {l : Filter ι} [l.NeBot] {x y : ι → S}
    (hp : p ∈ S.pts) (hq : q ∈ S.pts)
    (hx : Tendsto x l (𝓝 p)) (hy : Tendsto y l (𝓝 q))
    (he : ∀ᶠ i in l, S.Le (x i) (y i)) :
    S.Le p q := /-impl-/ by
  exact h.closed.of_closure ⟨hp, hq⟩ (mem_closure_of_tendsto (hx.prodMk_nhds hy) he)

lemma rev (h : S.GH) (hs : S.Regular 1) : S.rev.GH := /-impl-/ by
  refine ⟨h.strong.rev hs, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨x, y⟩ (hl : S.rev.Le x y)
    exact ⟨hl.left, hl.right⟩
  · rintro z ⟨hz, ha, hb⟩
    have hm : MapsTo Prod.swap {z : S × S | S.rev.Le z.1 z.2} {z | S.Le z.1 z.2} :=
      fun _ => (rev_le hs).mp
    exact (rev_le hs).mpr (h.closed.of_closure ⟨hb, ha⟩ (hm.closure continuous_swap hz))
  · intro A B ha ca hb cb
    rw [J_rev_rev, inter_comm]
    exact h.diamond hb cb ha ca

lemma relClosed_J (h : S.GH) (hk : K ⊆ S.pts) (hc : IsCompact K) :
    RelClosed S.pts (S.J K) := /-impl-/ by
  refine ⟨J_subset, ?_⟩
  rintro q ⟨hq, hq'⟩
  obtain ⟨l, he, hl⟩ := mem_closure_iff_ultrafilter.mp hq
  obtain ⟨p, hp, x, hx, he⟩ := pick_J hc he
  exact ⟨p, hp, h.le_of_tendsto (hk hp) hq' hx (tendsto_id'.mpr hl) he⟩

lemma minimal (h : S.GH) (hk : K ⊆ S.pts) (hc : IsCompact K) (hne : K.Nonempty) :
    ∃ p ∈ K, ∀ q ∈ K, S.Le q p → q = p := /-impl-/ by
  let : Preorder K :=
    { le := fun x y => S.Le y x
      le_refl := fun x => Le.refl (hk x.2)
      le_trans := fun _ _ _ h₁ h₂ => LeIn.trans h₂ h₁ }
  suffices hmax : ∃ p : K, IsMax p by
    obtain ⟨p, hp⟩ := hmax
    exact ⟨p, p.2, fun q hq hl => h.strong.antisymm hl (@hp ⟨q, hq⟩ hl)⟩
  apply zorn_le
  intro c hchain
  rcases c.eq_empty_or_nonempty with rfl | hc'
  · have : Nonempty K := hne.to_subtype
    exact bddAbove_empty
  · have : Nonempty c := hc'.to_subtype
    have : IsDirectedOrder c := ⟨directedOn_iff_directed.mp hchain.directedOn⟩
    let l := Ultrafilter.of (atTop : Filter c)
    obtain ⟨p, hp, hl⟩ := limit_in (l := l) (x := fun i => i.1.1) hc (.of_forall fun i => i.1.2)
    refine ⟨⟨p, hp⟩, fun q hq => ?_⟩
    exact h.le_of_tendsto (hk hp) (hk q.2) hl tendsto_const_nhds
      (Ultrafilter.of_le _ (eventually_ge_atTop (⟨q, hq⟩ : c)))

lemma minimal_prod (h : S.GH) (h' : T.GH)
    {L : Set (S × T)} (hl : L ⊆ S.pts ×ˢ T.pts) (hc : IsCompact L) (hne : L.Nonempty) :
    ∃ z ∈ L, ∀ w ∈ L, S.Le w.1 z.1 → T.Le w.2 z.2 → w = z := /-impl-/ by
  have hS : Prod.fst '' L ⊆ S.pts := image_subset_iff.mpr (fun _ hw => (hl hw).1)
  obtain ⟨_, ⟨w, hw, rfl⟩, h₁⟩ := h.minimal hS (hc.image continuous_fst) (hne.image _)
  let K := L ∩ Prod.fst ⁻¹' {w.1}
  have hK : IsCompact K := hc.inter_right (isClosed_singleton.preimage continuous_fst)
  have hT : Prod.snd '' K ⊆ T.pts := image_subset_iff.mpr (fun _ hw => (hl hw.1).2)
  obtain ⟨_, ⟨z, hz, rfl⟩, h₂⟩ := h'.minimal hT (hK.image continuous_snd)
    (Nonempty.image _ ⟨w, hw, rfl⟩)
  refine ⟨z, hz.1, fun a ha ha₁ ha₂ => ?_⟩
  have hz' : z.1 = w.1 := hz.2
  rw [hz'] at ha₁
  have he := h₁ _ (mem_image_of_mem _ ha) ha₁
  exact Prod.ext (he.trans hz'.symm) (h₂ _ (mem_image_of_mem _ ⟨ha, he⟩) ha₂)

end GH

/-! ## Past endpoints -/

-- begin internal
-- Concatenate causal steps backward.

private lemma descend {z : ℕ → S} (hz : ∀ n, S.LeIn D (z (n+1)) (z n)) :
    ∃ x, S.Causal x (Iic 0) ∧ MapsTo x (Iic 0) D ∧ ∀ n : ℕ, x (-n) = z n := by
  let a : ℕ → ℝ := fun n => -n
  have ha (n) : a (n+1) < a n := neg_lt_neg (by exact_mod_cast Nat.lt_succ_self n)
  choose y hy hym hy₁ hy₂ using fun n => (hz n).path (ha n)
  let x (t) := y ⌊-t⌋₊ t
  have hx (n) : x (a n) = z n := by simpa only [x, a, neg_neg, Nat.floor_natCast] using hy₂ n
  refine ⟨x, ?_, ?_, hx⟩
  · have eq (n) : EqOn x (y n) (Icc (a (n+1)) (a n)) := by
      rintro t ⟨ht, ht'⟩
      rcases ht.eq_or_lt with rfl | ht
      · rw [hx, hy₁]
      · unfold x
        have h : ⌊-t⌋₊ = n := by
          apply Nat.floor_eq_on_Ico
          exact ⟨le_neg.mp ht', by simpa using (neg_lt.mp ht)⟩
        rw [h]
    have hx' (n) : S.Causal x (Icc (a n) 0) := by
      induction n with
      | zero =>
        apply ((hy 0).congr (eq 0)).mono
        exact Icc_subset_Icc (ha 0).le (by simp [a])
      | succ n ih =>
        exact (((hy n).congr (eq n)).mono (fun _ h => ⟨h.1.1, h.2⟩)).join
          (ih.mono (fun _ h => ⟨h.2, h.1.2⟩))
    apply Causal.of_local
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (-t)
    exact ⟨_, inter_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (neg_lt.mp hn)))
      self_mem_nhdsWithin, hx' n⟩
  · intro t ht
    apply hym
    exact ⟨neg_le.mp (by simpa using (Nat.lt_floor_add_one (-t)).le),
      le_neg.mp (Nat.floor_le (neg_nonneg.mpr ht))⟩

/-- Schedule countably many past-descent requests infinitely often. -/
private lemma schedule (hp : p ∈ A) (R : ℕ → Set S)
    (step : ∀ k, ∀ x ∈ A, ∃ y ∈ A, y ∈ R k ∧ S.LeIn D y x) :
    ∃ x, S.Causal x (Iic 0) ∧ MapsTo x (Iic 0) D ∧ x 0 = p ∧
      ∀ k, ∃ᶠ t in atBot, x t ∈ R k := by
  choose g hg he hl using fun (n : ℕ) (x : A) => step n.unpair.1 x x.2
  let z : ℕ → A := Nat.rec ⟨p, hp⟩ (fun n x => ⟨g n x, hg n x⟩)
  obtain ⟨x, hx, hm, hz⟩ := descend (z := fun n => (z n).1) (fun n => hl n (z n))
  refine ⟨x, hx, hm, by simpa using! hz 0, fun k => ?_⟩
  have ht : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  refine ht.frequently (frequently_atTop.mpr fun n =>
    ⟨_, (Nat.right_le_pair k n).trans (Nat.le_succ _), ?_⟩)
  rw [hz]
  simpa only [Nat.unpair_pair] using he (Nat.pair k n) (z _)

-- To build a past-endless curve, it suffices to show each point has a neighborhood
-- that can be exited by a step. The steps should return to some set A; only require
-- steps from points there.

private lemma endless (hc : S.SC) (hp : p ∈ A) (hp' : p ∈ S.pts)
    (step : ∀ r ∈ S.pts, ∃ U ∈ 𝓝 r, ∀ x ∈ A, ∃ y ∈ A, y ∉ U ∧ S.LeIn D y x) :
    ∃ x, S.Causal x (Iic 0) ∧ MapsTo x (Iic 0) D ∧ x 0 = p ∧ ¬ S.Ends x atBot := by
  have : SecondCountableTopology S.pts := hc
  choose U hU hstep using fun r : S.pts => step _ r.2
  obtain ⟨F, hF, hcover⟩ := countable_cover_nhds (fun r =>
    continuous_subtype_val.continuousAt (interior_mem_nhds.mpr (hU r)))
  have cov (r : S.pts) : ∃ i, ∃ _ : i ∈ F, r ∈ Subtype.val ⁻¹' interior (U i) :=
    mem_iUnion₂.1 (by rw [hcover]; exact mem_univ r)
  obtain ⟨i, hi, -⟩ := cov ⟨p, hp'⟩
  obtain ⟨f, rfl⟩ := hF.exists_eq_range ⟨i, hi⟩
  obtain ⟨x, hx, hm, hx0, he⟩ := schedule hp (fun k => (U (f k))ᶜ) (fun k => hstep (f k))
  refine ⟨x, hx, hm, hx0, ?_⟩
  rintro ⟨r, hr, ht⟩
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := cov ⟨r, hr⟩
  exact not_eventually.mpr (he k) (ht.eventually (mem_interior_iff_mem_nhds.mp hk))

private lemma patch (hs : S.Regular 1) (hl : S.LC) (hp : p ∈ S.pts) :
    ∃ (t : S → ℝ) (K : Set S), K ⊆ S.pts ∧ IsCompact K ∧
      (closure (S.pts \ K))ᶜ ∈ 𝓝 p ∧ ∀ x ∈ K, S.TempoAt t x := by
  obtain ⟨t, ht⟩ := hs.exists_tempo hp
  obtain ⟨K, hn, hk, ck⟩ := (hl _ hp).exists_compact hp (ht.eventually hs hp)
  refine ⟨t, K, hk.trans inter_subset_left, ck, ?_, fun _ hx => (hk hx).2⟩
  rw [← interior_compl, interior_mem_nhds]
  exact (mem_nhdsWithin_iff_eventually.mp hn).mono (fun _ h hx => hx.2 (h hx.1))

-- end internal

/-- If a relatively closed subset allows a nontrivial causal step back from
each point, then every point of the subset is reached by a past endless curve
contained in it. -/
lemma exists_endless_of_pred (hs : S.Regular 1) (hl : S.LC) (hc : S.SC)
    (hd : RelClosed S.pts D) (step : ∀ p ∈ D, ∃ q ≠ p, S.LeIn D q p)
    (hp : p ∈ D) :
    ∃ x, S.Causal x (Iic 0) ∧ MapsTo x (Iic 0) D ∧ x 0 = p ∧ ¬ S.Ends x atBot := /-impl-/ by
  apply endless hc hp (hd.mem hp)
  intro r hr
  obtain ⟨t, K, hk, ck, hn, ht⟩ := patch hs hl hr
  refine ⟨_, hn, fun x hx => ?_⟩
  by_cases hxk : x ∈ K
  · -- Minimize time in the past of x, relative to D ∩ K
    have ci : IsCompact (D ∩ K) := by
      rw [inter_comm]
      exact (hd.restrict hk).isCompact ck
    have hti : ∀ y ∈ D ∩ K, S.TempoAt t y := fun _ hy => ht _ hy.2
    let L := K ∩ {y | S.LeIn (D ∩ K) y x}
    have cl : IsCompact L :=
      ck.inter_right ((compact_leIn hs (inter_subset_right.trans hk) ci hti).isClosed.preimage
        (continuous_id.prodMk continuous_const))
    have ct : ContinuousOn t K := fun _ hy =>
      ((ht _ hy).reg.continuousWithinAt hs.good (hk hy)).mono hk
    obtain ⟨z, ⟨zk, hz⟩, hzmin⟩ := cl.exists_isMinOn
      ⟨x, hxk, .refl (hk hxk) ⟨hx, hxk⟩⟩ (ct.mono inter_subset_left)
    change S.LeIn (D ∩ K) z x at hz
    obtain ⟨w, hne, hw⟩ := step z hz.left_mem.1
    rcases hw.entry ck.isClosed zk with h|⟨y, hy, -, h⟩
    · exact ((h.strict hs hti hne).not_ge (hzmin ⟨h.left_mem.2, h.trans hz⟩)).elim
    · exact ⟨y, h.left_mem.1, not_not.mpr hy, (h.trans hz).mono inter_subset_left⟩
  · exact ⟨x, hx, not_not.mpr (subset_closure ⟨hd.mem hx, hxk⟩), .refl (hd.mem hx) hx⟩

lemma exists_past_endless (hs : S.Regular 1) (ho : S.Open) (hc : S.SC)
    (hp : p ∈ S.pts) :
    ∃ x, S.Causal x (Iic 0) ∧ x 0 = p ∧ ¬ S.Ends x atBot := /-impl-/ by
  have step : ∀ r ∈ S.pts, ∃ q ≠ r, S.Le q r := by
    intro r hr
    obtain ⟨q, hq⟩ := (hs.freq_gt (hs.good.open_iff.mp ho _ hr)).exists
    obtain ⟨q', hne, -, hq'⟩ := (hq.split_right hs).exists
    exact ⟨q', hne, hq'.le hs⟩
  obtain ⟨x, hx, -, h₀, he⟩ := exists_endless_of_pred hs (hs.gated ho).lc hc
    ⟨Subset.rfl, inter_subset_right⟩ step hp
  exact ⟨x, hx, h₀, he⟩

lemma exists_future_endless (hs : S.Regular 1) (ho : S.Open) (hc : S.SC)
    (hp : p ∈ S.pts) :
    ∃ x, S.Causal x (Ici 0) ∧ x 0 = p ∧ ¬ S.Ends x atTop := /-impl-/ by
  have hr : S.rev.Regular 1 := hs.rev
  obtain ⟨x, hx, h₀, he⟩ := exists_past_endless hr ho hc hp
  refine ⟨fun t => x (-t), ?_, by simpa, ?_⟩
  · let P (τ) := ({ S with τ := τ } : ST).Causal (fun t => x (-t)) (Ici 0)
    change P S.τ
    rw [← neg_neg S.τ]
    exact hx.comp_rev hr (I' := Ici 0)
      continuous_neg.continuousOn (fun t ht => neg_nonpos.mpr (show 0 ≤ t from ht))
      (fun _ _ _ _ h => neg_le_neg h)
  · rintro ⟨q, hq, ht⟩
    apply he
    exact ⟨q, hq, by simpa only [Function.comp_def, neg_neg] using! ht.comp tendsto_neg_atBot_atTop⟩

namespace Based

lemma antisymm (h : S.Based) (hpq : S.Le p q) (hqp : S.Le q p) : p = q := /-impl-/ by
  -- The two points meet both requests (stay above both points, and visit one).
  let A := {x | S.Le p x ∧ S.Le q x}
  have hp : p ∈ A := ⟨.refl hpq.left, hqp⟩
  have hq : q ∈ A := ⟨hpq, .refl hpq.right⟩
  obtain ⟨x, hx, -, -, he⟩ := schedule (D := S.pts) hp (fun n => {if n = 0 then p else q})
    (by
      intro n x hx
      split
      · exact ⟨p, hp, rfl, hx.1⟩
      · exact ⟨q, hq, rfl, hx.2⟩)
  obtain ⟨r, -, ht⟩ := h x hx
  have hrp : r = p := isClosed_singleton.mem_of_frequently_of_tendsto (he 0) ht
  have hrq : r = q := isClosed_singleton.mem_of_frequently_of_tendsto (he 1) ht
  exact hrp.symm.trans hrq

/-- Compactness of the past, in ultrafilter form. -/
lemma limit_past (h : S.Based) (hs : S.Regular 1) (hl : S.LC) (hc : S.SC)
    {ι : Type*} {l : Ultrafilter ι} {x y : ι → S}
    (hp : p ∈ S.pts) (hx : Tendsto x (l : Filter ι) (𝓝 p))
    (he : ∀ᶠ i in (l : Filter ι), S.Le (y i) (x i)) :
    ∃ q, S.Le q p ∧ Tendsto y (l : Filter ι) (𝓝 q) := /-impl-/ by
  by_contra hn
  -- Descend among limit points of families still in the future of y.
  let A := {a | S.Le a p ∧ ∃ z, Tendsto z (l : Filter ι) (𝓝 a) ∧
    ∀ᶠ i in (l : Filter ι), S.Le (y i) (z i)}
  have hpA : p ∈ A := ⟨.refl hp, x, hx, he⟩
  suffices e : ∃ x, S.Causal x (Iic 0) ∧ MapsTo x (Iic 0) S.pts ∧ x 0 = p ∧ ¬ S.Ends x atBot by
    obtain ⟨x, hx, -, -, hh⟩ := e
    exact hh (h x hx)
  apply endless hc hpA hp
  intro r hr
  obtain ⟨t, K, hk, ck, hv, ht⟩ := patch hs hl hr
  let E := closure (S.pts \ K)
  refine ⟨Eᶜ, hv, fun a ha => ?_⟩
  by_cases hae : a ∈ E
  · exact ⟨a, ha, not_not.mpr hae, Le.refl ha.1.left⟩
  obtain ⟨hap, z, hz, he'⟩ := ha
  have cl := (compact_leIn hs hk ck ht).isClosed
  -- Enter K in a final leg. If often the whole segment is in K, finish
  -- by compactness there; otherwise extract the limit of the entry point
  -- (frontier, so outside our chosen neighborhood) as the next step.
  have hentry : ∀ᶠ i in (l : Filter ι), S.LeIn K (y i) (z i) ∨
      ∃ w ∈ E, S.Le (y i) w ∧ S.LeIn K w (z i) := by
    filter_upwards [he', hz (isClosed_closure.isOpen_compl.mem_nhds hae)] with i hi hn'
    have hzi : z i ∈ K := by
      by_contra hzi
      exact hn' (subset_closure ⟨hi.right, hzi⟩)
    simpa only [inter_eq_self_of_subset_right hk] using hi.entry ck.isClosed hzi
  rcases Ultrafilter.eventually_or.mp hentry with he | he
  · obtain ⟨q, -, hy⟩ := limit_in ck (he.mono (fun _ hi => hi.left_mem))
    have hq : S.LeIn K q a := cl.mem_of_tendsto (hy.prodMk_nhds hz) he
    exact (hn ⟨q, hq.le.trans hap, hy⟩).elim
  · obtain ⟨w, hw⟩ := he.choice
    obtain ⟨he, he'⟩ := eventually_and.mp hw
    obtain ⟨hew, hwz⟩ := eventually_and.mp he'
    obtain ⟨q, -, hw⟩ := limit_in ck (hwz.mono (fun _ hi => hi.left_mem))
    have hq : S.LeIn K q a := cl.mem_of_tendsto (hw.prodMk_nhds hz) hwz
    exact ⟨q, ⟨hq.le.trans hap, w, hw, hew⟩, not_not.mpr (isClosed_closure.mem_of_tendsto hw he), hq.le⟩

lemma compact_past (h : S.Based) (hs : S.Regular 1) (hl : S.LC) (hc : S.SC)
    (hk : K ⊆ S.pts) (hK : IsCompact K) :
    IsCompact (S.rev.J K) := /-impl-/ by
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro l he
  obtain ⟨p, hp, x, hx, he⟩ := pick_J (S := S.rev) hK (le_principal_iff.mp he)
  obtain ⟨q, hq, hy⟩ := h.limit_past hs hl hc (y := id) (hk hp) hx (he.mono fun _ hi => hi.unrev hs)
  exact ⟨q, ⟨p, hp, hq.rev hs⟩, tendsto_id'.mp hy⟩

/-- Consequently, futures of relatively closed sets are relatively closed. -/
lemma relClosed_J (h : S.Based) (hs : S.Regular 1) (hl : S.LC) (hc : S.SC)
    (hd : RelClosed S.pts D) :
    RelClosed S.pts (S.J D) := /-impl-/ by
  refine ⟨J_subset, ?_⟩
  rintro p ⟨hp', hp⟩
  obtain ⟨l, he, hx⟩ := mem_closure_iff_ultrafilter.mp hp'
  change ∀ᶠ x in (l : Filter S), ∃ y ∈ D, S.Le y x at he
  obtain ⟨y, he⟩ := he.choice
  obtain ⟨hed, he⟩ := eventually_and.mp he
  obtain ⟨q, hq, hy⟩ := h.limit_past hs hl hc hp (tendsto_id'.mpr hx) he
  exact ⟨q, hd.of_closure hq.left (mem_closure_of_tendsto hy hed), hq⟩

end Based

-- begin internal
-- Criterion via antisymmetry and compactness for endpoints converging:
-- points in the diamonds limit (along the ultrafilter) to a point
-- of the limiting diamond.

private lemma gh_of_limits (hs : S.Regular 1)
    (ha : ∀ {p q}, S.Le p q → S.Le q p → p = q)
    (hl : ∀ {ι : Type} {l : Ultrafilter ι} {x y z : ι → S}
      {p q}, p ∈ S.pts → q ∈ S.pts →
      Tendsto x (l : Filter ι) (𝓝 p) → Tendsto z (l : Filter ι) (𝓝 q) →
      (∀ᶠ i in (l : Filter ι), S.Le (x i) (y i)) →
      (∀ᶠ i in (l : Filter ι), S.Le (y i) (z i)) →
      ∃ r, S.Le p r ∧ S.Le r q ∧ Tendsto y (l : Filter ι) (𝓝 r)) :
    S.GH := by
  constructor
  · intro p hp u hu
    -- No bad endpoint pair near (p,p).
    let B := {z : S × S | ∃ y, S.Le z.1 y ∧ S.Le y z.2 ∧ y ∉ u}
    have hn : (p, p) ∉ closure B := by
      intro h
      obtain ⟨l, he, ht⟩ := mem_closure_iff_ultrafilter.mp h
      rw [nhds_prod_eq] at ht
      change ∀ᶠ z in (l : Filter (S × S)), ∃ y, S.Le z.1 y ∧ S.Le y z.2 ∧ y ∉ u at he
      obtain ⟨y, he⟩ := he.choice
      simp only [eventually_and] at he
      obtain ⟨he₁, he₂, he₃⟩ := he
      obtain ⟨r, hpr, hrp, hy⟩ := hl hp hp (tendsto_id'.mpr ht).fst (tendsto_id'.mpr ht).snd he₁ he₂
      obtain rfl := ha hpr hrp
      obtain ⟨i, hi, hi', hi''⟩ := (he₁.and (he₃.and (hy.eventually
        (mem_nhdsWithin_iff_eventually.mp hu)))).exists
      exact hi' (hi'' hi.right)
    obtain ⟨v, hv, w, hw, hi⟩ := mem_nhds_prod_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hn)
    refine ⟨v ∩ w, mem_nhdsWithin_of_mem_nhds (inter_mem hv hw), ?_⟩
    intro a b c ha hc hab hbc
    by_contra hb
    exact hi (show (a, c) ∈ v ×ˢ w from ⟨ha.1, hc.2⟩) (subset_closure ⟨b, hab, hbc, hb⟩)
  · refine ⟨fun _ (h : S.Le ..) => ⟨h.left, h.right⟩, ?_⟩
    rintro z ⟨hz, hp, hq⟩
    obtain ⟨l, he, ht⟩ := mem_closure_iff_ultrafilter.mp hz
    rw [nhds_prod_eq] at ht
    change ∀ᶠ z in (l : Filter (S × S)), S.Le z.1 z.2 at he
    obtain ⟨r, hpr, hrq, -⟩ := hl hp hq (tendsto_id'.mpr ht).fst (tendsto_id'.mpr ht).snd he
      (he.mono fun _ h => .refl h.right)
    exact hpr.trans hrq
  · intro A B ha ca hb cb
    apply isCompact_iff_ultrafilter_le_nhds.mpr
    intro l he
    obtain ⟨heA, heB⟩ := inter_mem_iff.mp (le_principal_iff.mp he)
    obtain ⟨p, hp, x, hx, heA⟩ := pick_J ca heA
    obtain ⟨q, hq, z, hz, heB⟩ := pick_J (S := S.rev) cb heB
    obtain ⟨r, hpr, hrq, hy⟩ := hl (y := id) (ha hp) (hb hq) hx hz heA
      (heB.mono fun _ hi => hi.unrev hs)
    exact ⟨r, ⟨⟨p, hp, hpr⟩, q, hq, hrq.rev hs⟩, tendsto_id'.mp hy⟩

-- end internal

namespace Based

lemma gh (h : S.Based) (hs : S.Regular 1) (hl : S.LC) (hc : S.SC) :
    S.GH := /-impl-/ by
  apply gh_of_limits hs h.antisymm
  intro _ _ x y z p q hp hq hx hz hxy hyz
  obtain ⟨r, hrq, hy⟩ := h.limit_past hs hl hc hq hz hyz
  obtain ⟨p', hpr, hx'⟩ := h.limit_past hs hl hc hrq.left hy hxy
  obtain rfl := tendsto_nhds_unique hx hx'
  exact ⟨r, hpr, hrq, hy⟩

lemma mem_J (h : S.Based) (hs : S.Regular 1) (hb : S.Base A) (hc : S.SC)
    (hp : p ∈ S.pts) : p ∈ S.J A := /-impl-/ by
  have hl := (hb.gated hs).lc
  have hK := h.compact_past hs hl hc (singleton_subset_iff.mpr hp) isCompact_singleton
  have hg := h.gh hs hl hc
  obtain ⟨q, hq, hmin⟩ := hg.minimal (J_subset (S := S.rev)) hK
    ⟨p, mem_J_singleton.mpr (.refl hp)⟩
  refine ⟨q, ?_, (mem_J_singleton.mp hq).unrev hs⟩
  by_contra hn
  obtain ⟨r, hr⟩ := (hs.freq_gt (hb.interior _ (J_subset (S := S.rev) hq) hn)).exists
  have := hmin r (Le.mem_J ((hr.le hs).rev hs) hq) (hr.le hs)
  subst r
  exact hg.strong.asymm hs hr (hr.le hs)

lemma mem_Chron (h : S.Based) (hs : S.Regular 1) (hb : S.Base A) (hc : S.SC)
    (hp : p ∈ S.pts) (hna : p ∉ A) : p ∈ S.Chron A := /-impl-/ by
  obtain ⟨q, hq⟩ := (hs.freq_gt (hb.interior _ hp hna)).exists
  obtain ⟨r, hr, hrq⟩ := h.mem_J hs hb hc hq.left
  exact ⟨r, hr, hrq.trans_lt hs (hb.gated hs) hq⟩

lemma sub_past (h : S.Based) (hs : S.Regular 1) (hd : (S.sub D).Regular 1)
    (past : ∀ ⦃p q⦄, S.Le p q → q ∈ D → p ∈ D) :
    (S.sub D).Based := /-impl-/ by
  intro x hx
  obtain ⟨hx, hm⟩ := (sub_causal hs hd).mp hx
  obtain ⟨p, hp, ht⟩ := h x hx
  refine ⟨p, ⟨hp, past (hx.le_bot hs ordConnected_Iic self_mem_Iic hp ?_) (hm self_mem_Iic)⟩, ht⟩
  simpa using ht

lemma sub_closed (h : S.Based) (hs : S.Regular 1) (hd : (S.sub D).Regular 1)
    (hc : RelClosed S.pts D) :
    (S.sub D).Based := /-impl-/ by
  intro x hx
  obtain ⟨hx, hm⟩ := (sub_causal hs hd).mp hx
  obtain ⟨p, hp, ht⟩ := h x hx
  exact ⟨p, ⟨hp, hc.of_closure hp (mem_closure_of_tendsto ht
    ((eventually_le_atBot 0).mono (fun _ h => hm h)))⟩, ht⟩

end Based

lemma based_of_compact (hs : S.Regular 1) (h : S.Strong)
    (hc : ∀ p ∈ S.pts, IsCompact (S.rev.J {p})) :
    S.Based := /-impl-/ by
  intro x hx
  apply h.ends_bot hx ordConnected_Iic (eventually_le_atBot _) (fun s _ => eventually_le_atBot s)
    (J_subset (S := S.rev)) (hc _ (hx.maps self_mem_Iic))
  apply Eventually.frequently
  filter_upwards [eventually_le_atBot 0] with t ht
  exact mem_J_singleton.mpr ((hx.le ht Icc_subset_Iic_self).rev hs)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
