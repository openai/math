module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.Limit.Param
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace

/-!
# One-sided limit curve theorem

`GoodOn.ray_or_limit` focuses on the causal relation; it is proved by
`ray_steps`, iterating a suitable compact-local result so as to produce
an inextendible curve. For the compact-local result we prove a limit
curve theorem in temporal regions (using temporal reparametrization and
a direct proof that limited temporal change controls displacement).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.Limit

set_option autoImplicit false
open Set Filter
open scoped Topology

section
variable {M : Mfd 4} {g : Lor M} {U W : Set M} {x y : M} {τ : M → ℝ}

/-! ## Local control by temporal functions -/

/-- A C¹ function with an isolated zero near x. -/
lemma isolated_zero (x : M) :
    ∃ f : M → ℝ, CdAt M line 1 f x ∧ f x = 0 ∧
      ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ (y ≠ x → 0 < f y) := by
  let e := M.chart x
  let h (z : V 4) : ℝ := ∑ i, (z i - e x i)^2
  have hh (z) : ContDiffAt ℝ 1 h z := ContDiffAt.sum fun i _ =>
    ((contDiffAt_apply ℝ ℝ i z).sub contDiffAt_const).pow 2
  have hd : CdAt (flat 4) line 1 h (e x) := by
    rw [cdAt_iff_target (line.isChart _) (line.mem _), cdAt_flat_iff]
    exact ⟨(hh _).continuousAt, contDiffAt_pi.mpr fun _ => hh _⟩
  have hx : x ∈ e.source := M.mem x
  refine ⟨h ∘ e, hd.comp x ((M.isChart _).cdAt hx), by simp [h], ?_⟩
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  refine ⟨(hh _).continuousAt.comp (e.continuousAt hy), fun ne => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ((e.injOn.ne hy hx) ne)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩

variable [PathTheory]

variable {ι : Type} {G : ι → Lor M}

omit [PathTheory] in
lemma constant_limit {l : Filter ι} (hg : g.GoodOn U) (x : M) (hx : x ∈ U) :
    g.ConeLimit (l ×ˢ 𝓝[U] x) (fun _ => g) Prod.snd x :=
  hg.coneLimit hx (tendsto_snd.mono_right nhdsWithin_le_nhds)
    (tendsto_snd.eventually self_mem_nhdsWithin)

lemma control_limit {l : Filter ι} (hτ : g.TemporalOn τ U) (hg : g.GoodOn U)
    (hx : x ∈ U) (hW : W ∈ 𝓝 x)
    (lim : g.ConeLimit (l ×ˢ 𝓝[U] x) (G ∘ Prod.fst) Prod.snd x)
    (hG : ∀ᶠ i in l, (G i).TemporalOn τ U) :
    ∃ A ∈ 𝓝 x, ∃ c > τ x, ∀ᶠ i in l, ∀ ⦃a b⦄,
      a ∈ A → (G i).Causal U a b → τ b < c → b ∈ W := by
  obtain ⟨f, hf, hfx, he⟩ := isolated_zero x
  obtain ⟨ε, hε, hσ⟩ := ((frequently_lt_nhds (0 : ℝ)).and_eventually
    ((hτ x hx).perturb (hg.good _ hx) hf)).exists
  let σ (y) := τ y + ε * f y
  -- Pick a compact test neighborhood with σ temporal throughout
  -- (relative to U). No closedness assumption on U is needed.
  obtain ⟨a, ha, b, hb, H⟩ := eventually_prod_iff.mp (hσ.eventually_limit lim)
  have hd := eventually_nhdsWithin_iff.mp hb
  obtain ⟨B, ho, hxB, hB, hc⟩ := exists_open_between_and_isCompact_closure isCompact_singleton
    isOpen_interior (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr
      (inter_mem (inter_mem hW hd) he)))
  replace hB := hB.trans interior_subset
  replace hxB := singleton_subset_iff.mp hxB
  have kf := hc.of_isClosed_subset isClosed_frontier (frontier_subset_closure (s := B))
  have cf : ContinuousOn f (frontier B) := fun _ hy =>
    (hB (frontier_subset_closure hy)).2.1.continuousWithinAt
  obtain ⟨d, hd, hz⟩ := kf.exists_forall_le' cf (a := 0) (by
    intro z hz
    rw [ho.frontier_eq] at hz
    exact (hB hz.1).2.2 (fun e => hz.2 (e.symm ▸ hxB)))
  -- Any path exiting must spend temporal budget by comparing σ at
  -- the start to σ at the exit.
  have hn := mul_neg_of_neg_of_pos hε hd
  have hA : σ ⁻¹' Ioi (τ x + ε * d / 2) ∈ 𝓝 x := hσ.cdAt.continuousAt (Ioi_mem_nhds (by
    rw [hfx]
    linarith only [hn]))
  refine ⟨_, inter_mem (ho.mem_nhds hxB) hA, τ x - ε * d / 2, by linarith only [hn], ?_⟩
  filter_upwards [ha, hG] with i ia hi
  have hσB : (G i).TemporalOn σ (U ∩ closure B) := fun y hy =>
    H ia ((hB hy.2).1.2 hy.1)
  intro a b ha hab hb
  by_contra n
  obtain ⟨z, hzB, haz, hzb⟩ := hab.exit ho ha.1
    (fun h => n (hB (subset_closure h)).1.1)
  have le := lt_of_lt_of_le ha.2 (haz.temporal_le hσB)
  unfold σ at le
  linarith only [le, hzb.temporal_le hi, hb,
    mul_le_mul_of_nonpos_left (hz z hzB) hε.le]

lemma control (hτ : g.TemporalOn τ U) (hg : g.GoodOn U) (hx : x ∈ U) (hW : W ∈ 𝓝 x) :
    ∃ A ∈ 𝓝 x, ∃ c > τ x, ∀ ⦃a b⦄, a ∈ A → g.Causal U a b → τ b < c → b ∈ W := by
  obtain ⟨A, hA, c, hc, ev⟩ := control_limit (l := pure ()) (G := fun _ => g) hτ hg hx hW
    (constant_limit hg _ hx) (.of_forall fun _ => hτ)
  exact ⟨A, hA, c, hc, eventually_pure.mp ev⟩

lemma stronglyCausal (hτ : g.TemporalOn τ U) (hg : g.GoodOn U) : g.StronglyCausal U := by
  intro x hx V hv
  obtain ⟨A, hA, c, hc, ha⟩ := control hτ hg hx hv
  refine ⟨_, inter_mem hA ((hτ x hx).cdAt.continuousAt (Iio_mem_nhds hc)), ?_⟩
  intro a ha' b hb z haz hzb
  exact ha ha'.1 haz (lt_of_le_of_lt (hzb.temporal_le hτ) hb.2)

lemma exists_compact_temporal (hg : g.GoodOn U) (hl : IsLocallyClosed U) (hx : x ∈ U)
    (hW : W ∈ 𝓝[U] x) :
    ∃ K ∈ 𝓝[U] x, IsCompact K ∧ K ⊆ U ∧ K ⊆ W ∧ ∃ τ, g.TemporalOn τ K := by
  obtain ⟨V, hv, τ, hτ⟩ := hg.exists_temporalOn hx
  obtain ⟨S, hs, h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (inter_mem hW hv)
  obtain ⟨O, C, ho, hc, rfl⟩ := hl
  obtain ⟨K, ⟨hk, ck⟩, he⟩ := (compact_basis_nhds x).mem_iff.mp (inter_mem hs (ho.mem_nhds hx.1))
  have sub : K ∩ C ⊆ S ∩ (O ∩ C) := fun _ hy => ⟨(he hy.1).1, (he hy.1).2, hy.2⟩
  exact ⟨_, inter_mem (nhdsWithin_le_nhds hk) (mem_of_superset self_mem_nhdsWithin
    inter_subset_right), ck.inter_right hc, sub.trans inter_subset_right,
    (sub.trans h).trans inter_subset_left, τ, hτ.mono ((sub.trans h).trans inter_subset_right)⟩

/-! ## Temporal reparametrization -/

variable {I : Set ℝ} {p : ℝ → M}

omit [PathTheory] in
lemma exists_Icc_nhds {s : ℝ} (hs : s ∈ I) : ∃ a ∈ I, ∃ b ∈ I, Icc a b ∈ 𝓝[I] s := by
  obtain ⟨a, ha, ha'⟩ : ∃ a ∈ I, Ici a ∈ 𝓝[I] s := by
    by_cases h : I ⊆ Ici s
    · exact ⟨s, hs, mem_of_superset self_mem_nhdsWithin h⟩
    obtain ⟨a, ha, hn⟩ := not_subset.mp h
    exact ⟨a, ha, nhdsWithin_le_nhds (Ici_mem_nhds (lt_of_not_ge hn))⟩
  refine ⟨a, ha, ?_⟩
  by_cases h : I ⊆ Iic s
  · exact ⟨s, hs, inter_mem ha' (mem_of_superset self_mem_nhdsWithin h)⟩
  obtain ⟨b, hb, hn⟩ := not_subset.mp h
  exact ⟨b, hb, inter_mem ha' (nhdsWithin_le_nhds (Iic_mem_nhds (lt_of_not_ge hn)))⟩

omit [PathTheory] in
lemma temporal_cont (hτ : g.TemporalOn τ U) : ContinuousOn τ U :=
  fun _ hx => (hτ _ hx).cdAt.continuousAt.continuousWithinAt

lemma reparam (hτ : g.TemporalOn τ U) (hg : g.GoodOn U) (hp : g.CausalOn p I)
    (hI : I.OrdConnected) (hm : MapsTo p I U) :
    ∃ q, g.CausalOn q ((τ ∘ p) '' I) ∧ ∀ t ∈ I, q (τ (p t)) = p t := by
  let f := τ ∘ p
  let q := p ∘ Function.invFunOn f I
  have hc : ContinuousOn f I := (temporal_cont hτ).comp hp.continuousOn hm
  have hm' : MonotoneOn f I := fun _ ha _ hb h =>
    (hp.causal_of_le hm h (hI.out ha hb)).temporal_le hτ
  have eq {a b} (ha : a ∈ I) (hb : b ∈ I) (h : f a = f b) : p a = p b := by
    by_contra n
    rcases le_total a b with le | le
    · exact ((hp.causal_of_le hm le (hI.out ha hb)).temporal_lt hg hτ n).ne h
    · exact ((hp.causal_of_le hm le (hI.out hb ha)).temporal_lt hg hτ (Ne.symm n)).ne h.symm
  have he : EqOn (q ∘ f) p I := by
    intro a ha
    have h : f a ∈ f '' I := mem_image_of_mem _ ha
    exact eq (Function.invFunOn_mem h) ha (Function.invFunOn_eq h)
  refine ⟨q, CausalOn.of_local ?_, fun _ ht => he ht⟩
  intro s hs
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩ := exists_Icc_nhds hs
  refine ⟨_, h, ?_⟩
  have aux {u v} (hu : u ∈ I) (hv : v ∈ I) (le : u ≤ v) : g.CausalOn q (Icc (f u) (f v)) :=
    ((hp.congr he).mono (hI.out hu hv)).of_reparam_Icc le
      (hc.mono (hI.out hu hv)) (hm'.mono (hI.out hu hv))
  rcases le_total a b with le | le
  · exact aux ha hb le
  · exact (aux hb ha le).mono (Icc_subset_Icc (hm' hb ha le) (hm' hb ha le))

/-- Standard representative with affine temporal coordinate. -/
public lemma causal_affine (hτ : g.TemporalOn τ U) (hg : g.GoodOn U) (h : g.Causal U x y) :
    ∃ p, g.CausalOn p (Icc 0 1) ∧ MapsTo p (Icc 0 1) U ∧ p 0 = x ∧ p 1 = y ∧
      EqOn (τ ∘ p) (AffineMap.lineMap (τ x) (τ y)) (Icc 0 1) := by
  have le := h.temporal_le hτ
  obtain ⟨p, hp, hm, rfl, rfl⟩ := h
  obtain ⟨q, hq, he⟩ := reparam hτ hg hp ordConnected_Icc hm
  let f : ℝ → ℝ := AffineMap.lineMap (τ (p 0)) (τ (p 1))
  have mon : Monotone f := AffineMap.lineMap_mono le
  have hf : MapsTo f (Icc 0 1) ((τ ∘ p) '' Icc 0 1) := by
    have sub := intermediate_value_Icc zero_le_one ((temporal_cont hτ).comp hp.continuousOn hm)
    refine MapsTo.mono_right ?_ sub
    simpa [f] using mon.mapsTo_Icc (a := 0) (b := 1)
  refine ⟨q ∘ f, hq.reparam hf AffineMap.lineMap_continuous.continuousOn (mon.monotoneOn _),
    ?_, ?_, ?_, ?_⟩
  · refine MapsTo.comp ?_ hf
    rintro _ ⟨t, ht, rfl⟩
    rw [Function.comp_apply, he _ ht]
    exact hm ht
  · simpa [f] using he _ (left_mem_Icc.mpr zero_le_one)
  · simpa [f] using he _ (right_mem_Icc.mpr zero_le_one)
  · intro s hs
    obtain ⟨t, ht, eq⟩ := hf hs
    change τ (q (f s)) = f s
    rw [← eq, Function.comp_apply, he _ ht]

/-! ## The compact-local result -/

lemma tendsto_of_comparable {l : Filter ι} {a b : ι → M}
    (hτ : g.TemporalOn τ U) (hg : g.GoodOn U) (hx : x ∈ U) (ha : Tendsto a l (𝓝 x))
    (hb : Tendsto (τ ∘ b) l (𝓝 (τ x)))
    (lim : g.ConeLimit (l ×ˢ 𝓝[U] x) (G ∘ Prod.fst) Prod.snd x)
    (hG : ∀ᶠ i in l, (G i).TemporalOn τ U)
    (hc : ∀ᶠ i in l, (G i).Causal U (a i) (b i) ∨ (G i).Causal U (b i) (a i)) :
    Tendsto b l (𝓝 x) := by
  intro V hv
  obtain ⟨A, hA, c, hxc, hcA⟩ := control_limit hτ hg hx hv lim hG
  obtain ⟨B, hB, d, hxd, hcB⟩ := control_limit (G := fun i => (G i).reverse) hτ.reverse
    (PathTheory.good_reverse hg) hx hv lim.reverse (hG.mono fun _ h => h.reverse)
  change ∀ᶠ i in l, b i ∈ V
  filter_upwards [ha hA, ha hB, hb (Iio_mem_nhds hxc), hb.neg (Iio_mem_nhds hxd),
    hc, hcA, hcB] with i h₁ h₂ h₃ h₄ h hcA hcB
  exact h.elim (fun hab => hcA h₁ hab h₃) (fun hba => hcB h₂ hba.reverse h₄)

lemma limit_curve {l : Filter ι} [l.NeBot] {P : ι → ℝ → M}
    (hτ : g.TemporalOn τ U) (hg : g.GoodOn U) (hI : I.OrdConnected)
    (conv : ∀ x ∈ U, g.ConeLimit (l ×ˢ 𝓝[U] x) (G ∘ Prod.fst) Prod.snd x)
    (hG : ∀ᶠ i in l, (G i).TemporalOn τ U)
    (hP : ∀ᶠ i in l, (G i).CausalOn (P i) I ∧ MapsTo (P i) I U) (hm : MapsTo p I U)
    (hp : ∀ t ∈ I, Tendsto (fun i => P i t) l (𝓝 (p t)))
    (ht : ∀ t ∈ I, Tendsto (fun z => τ (P z.1 z.2)) (l ×ˢ 𝓝[I] t) (𝓝 (τ (p t)))) :
    g.CausalOn p I := by
  have mem (t) : ∀ᶠ z in l ×ˢ 𝓝[I] t, z.2 ∈ I := tendsto_snd.eventually self_mem_nhdsWithin
  have lim (t) (hi : t ∈ I) : Tendsto (fun z => P z.1 z.2) (l ×ˢ 𝓝[I] t) (𝓝 (p t)) := by
    refine tendsto_of_comparable hτ hg (hm hi) ((hp _ hi).comp tendsto_fst) (ht _ hi)
      ?_ (tendsto_fst.eventually hG) ?_
    · exact (conv _ (hm hi)).comp ((tendsto_fst.comp tendsto_fst).prodMk tendsto_snd)
    filter_upwards [tendsto_fst.eventually hP, mem t] with z hz hj
    rcases le_total t z.2 with le | le
    · exact .inl (hz.1.causal_of_le hz.2 le (hI.out hi hj))
    · exact .inr (hz.1.causal_of_le hz.2 le (hI.out hj hi))
  have cont : ContinuousOn p I := by
    intro t hi S hs
    change ∀ᶠ u in 𝓝[I] t, p u ∈ S
    obtain ⟨C, hc, hc', sub⟩ := exists_mem_nhds_isClosed_subset hs
    obtain ⟨a, ha, b, hb, h⟩ := eventually_prod_iff.mp ((lim _ hi).eventually hc)
    filter_upwards [hb, self_mem_nhdsWithin] with u hu hj
    exact sub (hc'.mem_of_tendsto (hp _ hj) (ha.mono (fun _ ha => h ha hu)))
  refine PathTheory.causalOn_limit hg hm cont (hP.mono (fun _ h => h.1)) (fun t _ => mem t) ?_
  intro t hi
  refine (conv _ (hm hi)).comp (tendsto_fst.prodMk
    (tendsto_nhdsWithin_iff.mpr ⟨lim _ hi, ?_⟩))
  filter_upwards [tendsto_fst.eventually hP, mem t] with z hz hj
  exact hz.2 hj

variable {l : Ultrafilter ι} {a b : ι → M}

lemma compact_vary (hg : g.GoodOn U) (hc : IsCompact U) (hτ : g.TemporalOn τ U)
    (conv : ∀ x ∈ U, g.ConeLimit (l ×ˢ 𝓝[U] x) (G ∘ Prod.fst) Prod.snd x)
    (hG : ∀ᶠ i in l, (G i).GoodOn U ∧ (G i).TemporalOn τ U)
    (ha : Tendsto a l (𝓝 x)) (hab : ∀ᶠ i in l, (G i).Causal U (a i) (b i)) :
    ∃ y, Tendsto b l (𝓝 y) ∧ g.Causal U x y := by
  have : Nonempty M := ⟨x⟩
  let I : Set ℝ := Icc 0 1
  have hz : 0 ∈ I := left_mem_Icc.mpr zero_le_one
  have ho : 1 ∈ I := right_mem_Icc.mpr zero_le_one
  obtain ⟨P, hP⟩ := ((hab.and hG).mono fun _ h => causal_affine h.2.2 h.2.1 h.1).choice
  have (t) (ht : t ∈ I) : ∃ y ∈ U, Tendsto (fun i => P i t) l (𝓝 y) :=
    hc.ultrafilter_le_nhds' (l.map (fun i => P i t)) (hP.mono fun _ h => h.2.1 ht)
  choose! p hm hp using this
  have eq : p 0 = x := tendsto_nhds_unique_of_eventuallyEq (hp _ hz) ha
    (hP.mono fun _ h => h.2.2.1)
  subst x
  have hb : Tendsto b l (𝓝 (p 1)) := (hp _ ho).congr' (hP.mono fun _ h => h.2.2.2.1)
  refine ⟨_, hb, p, limit_curve hτ hg ordConnected_Icc conv (eventually_and.mp hG).2
    (hP.mono fun _ h => ⟨h.1, h.2.1⟩) (fun _ ht => hm _ ht) hp ?_, (fun _ ht => hm _ ht),
    rfl, rfl⟩
  intro t ht
  have cont (s) (hs : s ∈ I) := (hτ _ (hm s hs)).cdAt.continuousAt.tendsto
  have ta := (cont _ hz).comp ha
  have tb := (cont _ ho).comp hb
  rw [tendsto_nhds_unique_of_eventuallyEq ((cont _ ht).comp (hp _ ht))
    (ta.lineMap tb (tendsto_const_nhds (x := t))) (hP.mono fun _ h => h.2.2.2.2 ht)]
  refine ((ta.comp tendsto_fst).lineMap (tb.comp tendsto_fst)
    (tendsto_snd.mono_right nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [tendsto_fst.eventually hP, tendsto_snd.eventually self_mem_nhdsWithin]
    with z hz hj
  exact (hz.2.2.2.2 hj).symm

lemma compact_limit (hg : g.GoodOn U) (hc : IsCompact U) (hτ : g.TemporalOn τ U)
    (ha : Tendsto a l (𝓝 x)) (hab : ∀ᶠ i in l, g.Causal U (a i) (b i)) :
    ∃ y, Tendsto b l (𝓝 y) ∧ g.Causal U x y :=
  compact_vary hg hc hτ (constant_limit hg) (.of_forall fun _ => ⟨hg, hτ⟩) ha hab

/-- Compact causal stability. Suppose continuous metrics converge (also in
time-orientation) on a compact set and admit the same temporal function.
Limits of causal pairs there are causal pairs, even if curves touch the
boundary. -/
public lemma causal_limit {l : Filter ι} [l.NeBot]
    (hg : g.GoodOn U) (hc : IsCompact U) (hτ : g.TemporalOn τ U)
    (conv : ∀ x ∈ U, g.ConeLimit (l ×ˢ 𝓝[U] x) (G ∘ Prod.fst) Prod.snd x)
    (hG : ∀ᶠ i in l, (G i).GoodOn U ∧ (G i).TemporalOn τ U)
    (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y))
    (hab : ∀ᶠ i in l, (G i).Causal U (a i) (b i)) : g.Causal U x y := by
  have le := Ultrafilter.of_le l
  obtain ⟨z, hz, c⟩ := compact_vary hg hc hτ (fun x hx =>
    (conv x hx).comp (tendsto_id'.mpr (prod_mono le le_rfl))) (hG.filter_mono le)
    (ha.mono_left le) (hab.filter_mono le)
  rwa [tendsto_nhds_unique (hb.mono_left le) hz]

/-! ## The one-sided limit curve theorem -/

lemma ray_or_limit (hg : g.GoodOn U) (hl : IsLocallyClosed U)
    (hx : x ∈ U) (ha : Tendsto a l (𝓝 x)) (hab : ∀ᶠ i in l, g.Causal U (a i) (b i)) :
    (∃ r, g.Ray U r ∧ r 0 = x) ∨ ∃ y, Tendsto b l (𝓝 y) ∧ g.Causal U x y := by
  refine or_iff_not_imp_right.mpr fun hn => ?_
  -- Invariant: current vertex y of a ray under construction, which can
  -- be approximated by a family of starting points for curves ending at b.
  let S := {y | g.Causal U x y ∧ ∃ c, Tendsto c l (𝓝 y) ∧ ∀ᶠ i in l, g.Causal U (c i) (b i)}
  have sub : S ⊆ U := fun _ hy => hy.1.right_mem
  refine ray_steps sub ⟨.refl hx, a, ha, hab⟩ ?_
  -- Show we can advance the ray a locally definite amount.
  intro z hz
  obtain ⟨K, kn, kc, ku, _, τ, hτ⟩ := exists_compact_temporal hg hl hz self_mem_nhdsWithin
  obtain ⟨A, an, ak⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp kn
  obtain ⟨D, dn, dc, da⟩ := exists_mem_nhds_isClosed_subset an
  let W := interior D
  have ho : IsOpen W := isOpen_interior
  have hsub : U ∩ closure W ⊆ K := fun _ h =>
    ak ⟨da (closure_minimal interior_subset dc h.2), h.1⟩
  refine ⟨W, ho, mem_interior_iff_mem_nhds.mpr dn, ?_⟩
  rintro y ⟨hxy, c, hc, hcb⟩ hy
  -- Split at the first exit from W; if no exit we actually have
  -- convergence as desired.
  rcases Ultrafilter.eventually_or.mp ((hcb.and (hc.eventually (ho.mem_nhds hy))).mono
      (fun _ h => h.1.exit_or ho h.2)) with hstay | hexit
  · have sub : U ∩ W ⊆ K := fun _ h => hsub ⟨h.1, subset_closure h.2⟩
    obtain ⟨d, hd, hyd⟩ := compact_limit (hg.mono ku) kc hτ hc
      (hstay.mono fun _ h => h.mono sub)
    exact (hn ⟨d, hd, hxy.trans (hyd.mono ku)⟩).elim
  · obtain ⟨e, he⟩ := hexit.choice
    obtain ⟨d, hd, hyd⟩ := compact_limit (hg.mono ku) kc hτ hc
      (he.mono fun _ h => h.2.1.mono hsub)
    have hf := isClosed_frontier.mem_of_tendsto hd (he.mono fun _ h => h.1)
    rw [ho.frontier_eq] at hf
    exact ⟨d, ⟨hxy.trans (hyd.mono ku), e, hd, he.mono fun _ h => h.2.2⟩, hf.2, hyd.mono ku⟩

lemma strongAt_of_no_ray (hg : g.GoodOn U) (hl : IsLocallyClosed U) (hx : x ∈ U)
    (hn : ∀ r, g.Ray U r → r 0 ≠ x) : g.StrongAt U x := by
  intro V hv
  suffices h : ∀ᶠ i in 𝓝 (x, x), ∀ z, g.Causal U i.1 z → g.Causal U z i.2 → z ∈ V by
    obtain ⟨A, an, B, bn, h⟩ := mem_nhds_prod_iff.mp h
    exact ⟨_, inter_mem an bn, fun a ha b hb => @h (a, b) ⟨ha.1, hb.2⟩⟩
  refine mem_iff_ultrafilter.mpr ?_
  intro l hlx
  by_contra n
  have bad : ∀ᶠ i : M × M in l, ¬ ∀ z, g.Causal U i.1 z → g.Causal U z i.2 → z ∈ V :=
    Ultrafilter.compl_mem_iff_notMem.mpr n
  push Not at bad
  obtain ⟨z, hz⟩ := bad.choice
  have h := tendsto_id'.mpr hlx
  rw [nhds_prod_eq] at h
  rcases ray_or_limit hg hl hx h.fst (hz.mono fun _ h => h.1) with ⟨p, hp, e⟩ | ⟨y, hy, hxy⟩
  · exact hn p hp e
  rcases ray_or_limit hg hl hxy.right_mem hy (hz.mono fun _ h => h.2.1)
    with ⟨p, hp, rfl⟩ | ⟨x', hx', hyx⟩
  · obtain ⟨q, hq, hm, h0, h1⟩ := hxy
    obtain ⟨r, hr, e, _⟩ := prepend hp zero_le_one hq hm h1
    exact hn r hr ((e (left_mem_Icc.mpr zero_le_one)).trans h0)
  have : x' = x := tendsto_nhds_unique hx' h.snd
  subst x'
  have ne : x ≠ y := by
    rintro rfl
    obtain ⟨_, ⟨_, _, h₁⟩, h₂⟩ := (hz.and (hy.eventually hv)).exists
    exact h₁ h₂
  obtain ⟨p, hp, e⟩ := ray_loop hxy hyx ne
  exact hn p hp e

/-- Provider for `LimitAPI`. -/
public theorem api : LimitAPI where
  reverse_line := reverse_line
  reverse_strongAt := reverse_strongAt
  causal_upper := causal_upper
  causal_lower := causal_lower
  reparam_ray := reparam_ray
  reparam_line := reparam_line
  restrict_line := restrict_line
  prepend := prepend
  glue := glue
  exists_timelike_line := exists_timelike_line
  extend := extend
  tendsto_upper := tendsto_upper
  tendsto_lower := tendsto_lower
  exists_compact_temporal := exists_compact_temporal
  control := control
  stronglyCausal := stronglyCausal
  reparam := reparam
  ray_or_limit := ray_or_limit
  strongAt_of_no_ray := strongAt_of_no_ray

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Lor.Limit.api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.Limit
