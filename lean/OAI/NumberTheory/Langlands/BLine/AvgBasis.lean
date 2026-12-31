module

public import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-! # Basis criterion by comparison with boundary averages

The maximum argument needs to know propagation past a maximizer even
if a chosen basis box has other stems. We avoid explicitly describing
the support of its boundary weights. We use an extreme-set argument:
coordinates separate points and themselves satisfy all mean
inequalities; hence a minimal compact set invariant under jumps to
the boundary with positive probability must be a singleton. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BLine

open Set Filter Topology

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]

private lemma side_sh (a : K) (x : BLine K) : SHPt (fun y => y a) x := by
  constructor
  · exact (continuous_eval a).continuousAt.upperSemicontinuousAt
  rcases (x.nonneg a).eq_or_lt with hx|hx
  · exact ⟨_, univ_mem, fun b hb _ =>
      b.const_le_avg (interior_subset hb) (fun y _ => hx ▸ y.nonneg a)⟩
  refine ⟨{y | 0 < y a}, (continuous_eval a).continuousAt.eventually
    (lt_mem_nhds hx), ?_⟩
  intro b hm h
  have hb := interior_subset hm
  let u := fun y : BLine K => Real.log (y a)
  have hm : u x = b.avg u x := by
    apply b.log_eq_sum _ hb
    intro he
    simpa using show 0 < (pt a) a from h he
  calc
    x a = b.avg (fun y => x a * ((u y - u x) + 1)) x := by
        rw [b.avg_const_mul, b.avg_add, b.avg_sub, b.avg_const hb, b.avg_const hb,
          ← hm, sub_self, zero_add, mul_one]
    _ ≤ _ := by
      apply b.avg_le hb
      intro y hy
      have he := Real.add_one_le_exp (u y - u x)
      dsimp only [u] at he
      rw [Real.exp_sub, Real.exp_log (h (b.bd_subset hy)), Real.exp_log hx] at he
      exact (le_div_iff₀' hx).mp he

private lemma all_top {b : Box K} {x : BLine K} {u : BLine K → ℝ}
    (hx : x ∈ b.set) (h : u x ≤ b.avg u x)
    (hb : ∀ y ∈ b.bd, 0 < b.weight x y → u y ≤ u x) :
    ∀ y ∈ b.bd, 0 < b.weight x y → u y = u x := by
  intro y hy hp
  by_contra hn
  apply h.not_gt
  rw [← b.avg_const hx (u x)]
  refine Finset.sum_lt_sum ?_ ⟨y, hy, mul_lt_mul_of_pos_left ((hb _ hy hp).lt_of_ne hn) hp⟩
  intro z hz
  rcases (b.weight_nonneg hx z).eq_or_lt with h|h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (hb _ hz h) h.le

private lemma exit {S : Set (BLine K)} (hc : IsCompact S) (hne : S.Nonempty)
    (b : BLine K → Box K) (hb : ∀ x ∈ S, x ∈ interior (b x).set)
    (h : ∀ x ∈ S, ∀ y ∈ (b x).bd, 0 < (b x).weight x y → y ∈ S) : False := by
  let P := {T : Set (BLine K) | T.Nonempty ∧ IsCompact T ∧
    ∀ x ∈ T, ∀ y ∈ (b x).bd, 0 < (b x).weight x y → y ∈ T}
  obtain ⟨T, hT, hm⟩ : ∃ T ⊆ S, Minimal (· ∈ P) T := by
    apply zorn_superset_nonempty P _ S ⟨hne, hc, h⟩
    intro c hs hc' hne'
    obtain ⟨a, ha⟩ := hne'
    have : Nonempty c := ⟨⟨a, ha⟩⟩
    let t : c → Set (BLine K) := Subtype.val
    have hn (i : c) := (hs i.property).1
    have hk (i : c) := (hs i.property).2.1
    have hl (i : c) := (hk i).isClosed
    refine ⟨⋂ i, t i, ⟨?_, ?_, ?_⟩, fun s hs => iInter_subset t ⟨s, hs⟩⟩
    · refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        t ?_ hn hk hl
      intro i j
      rcases hc'.total i.property j.property with h|h
      · exact ⟨i, le_refl _, h⟩
      exact ⟨j, h, le_refl _⟩
    · exact (hk ⟨a, ha⟩).of_isClosed_subset (isClosed_iInter hl)
        (iInter_subset t ⟨a, ha⟩)
    · exact fun x hx y hy hw => mem_iInter.mpr fun i =>
        (hs i.property).2.2 x (mem_iInter.mp hx i) y hy hw
  obtain ⟨ht, hk, hi⟩ := hm.prop
  have uniq (x : BLine K) (hx : x ∈ T) (y : BLine K) (hy : y ∈ T) : x = y := by
    ext a
    obtain ⟨z, hz, he⟩ := hk.exists_isMaxOn ht (continuous_eval a).continuousOn
    let E := {w : BLine K | w a = z a}
    suffices T ∩ E ∈ P by
      have h : T ⊆ T ∩ E := hm.2 this inter_subset_left
      exact (h hx).2.trans (h hy).2.symm
    refine ⟨⟨z, hz, rfl⟩, hk.inter_right (isClosed_eq (continuous_eval _) continuous_const), ?_⟩
    rintro u ⟨hu, hm⟩ v hv hw
    have hib := interior_subset (hb u (hT hu))
    refine ⟨hi u hu _ hv hw, ?_⟩
    change v a = z a
    exact (all_top hib (SHPt.le_avg (fun _ _ => side_sh a _) hib)
      (fun v hv hw => (he (hi u hu v hv hw)).trans_eq hm.symm) v hv hw).trans hm
  obtain ⟨x, hx⟩ := ht
  have hib := hb x (hT hx)
  have hi' : ∑ y ∈ (b x).bd, (b x).weight x y = 0 := by
    refine Finset.sum_eq_zero fun y hy => ?_
    rcases ((b x).weight_nonneg (interior_subset hib) y).eq_or_lt with h|h
    · exact h.symm
    · have := uniq y (hi x hx y hy h) x hx
      subst y
      rw [(b x).interior_set] at hib
      exact (hib.2 hy).elim
  rw [(b x).sum_weight (interior_subset hib)] at hi'
  exact one_ne_zero hi'

private lemma maximum {b : Box K} {u : BLine K → ℝ}
    (up : ∀ x ∈ b.set, UpperSemicontinuousAt u x) (bd : ∀ x ∈ b.bd, u x ≤ 0)
    (basis : ∀ x ∈ interior b.set,
      ∃ c : Box K, x ∈ interior c.set ∧ c.set ⊆ b.set ∧ u x ≤ c.avg u x) :
    ∀ x ∈ b.set, u x ≤ 0 := by
  intro x hx
  by_contra! h
  have : Nonempty (Box K) := ⟨b⟩
  choose! c hm hs he using basis
  have hu : UpperSemicontinuousOn u b.set :=
    fun _ hy => (up _ hy).upperSemicontinuousWithinAt _
  obtain ⟨z, hz, hg⟩ := hu.exists_isMaxOn ⟨x, hx⟩ b.isCompact
  let S := b.set ∩ {y | u z ≤ u y}
  have hc : IsCompact S := by
    apply b.isCompact.of_isClosed_subset _ inter_subset_left
    apply isOpen_compl_iff.mp
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    by_cases hy' : y ∈ b.set
    · have lt : u y < u z := lt_of_not_ge fun h => hy ⟨hy', h⟩
      exact (up _ hy' _ lt).mono fun _ hw hw' => hw.not_ge hw'.2
    · exact mem_of_superset (b.isCompact.isClosed.isOpen_compl.mem_nhds hy')
        (compl_subset_compl.mpr inter_subset_left)
  have hs' : S ⊆ interior b.set := by
    rw [b.interior_set]
    rintro y ⟨hy, hzy⟩
    exact ⟨hy, fun hbd => h.not_ge ((hg hx).trans (hzy.trans (bd _ hbd)))⟩
  refine exit hc ⟨z, hz, le_refl (u z)⟩ c (fun _ hy => hm _ (hs' hy)) ?_
  intro y hy v hv hw
  have hy' := hs' hy
  have mem : ∀ v ∈ (c y).bd, v ∈ b.set := fun _ hv => hs _ hy' ((c y).bd_subset hv)
  have hval := all_top (interior_subset (hm _ hy')) (he _ hy')
    (fun v hv _ => (hg (mem _ hv)).trans hy.2) v hv hw
  exact ⟨mem _ hv, le_trans hy.2 hval.ge⟩

variable {U : Set (BLine K)} {f : K → ℝ}

/-- It suffices to compare the extension at a single point in each basis box. -/
theorem wpshOn_of_basis (hU : IsOpen U)
    (hb : ∀ x ∈ U, BoundedAt x f)
    (hu : ∀ z, pt z ∈ U → UpperSemicontinuousAt f z)
    (basis : ∀ x ∈ U, ∀ V ∈ 𝓝 x, ∃ c : Box K, x ∈ interior c.set ∧ c.set ⊆ V ∧
      extend f x ≤ c.avg (extend f) x) :
    WPSHOn U f := by
  refine BoundPSH.wpshOn ⟨hb, hu, ?_⟩ hU
  intro b hs g hg hbd z hz
  rw [← (hb _ (hs hz)).extend_pt (hu z (hs hz)), ← (hg _ hz).extend_pt]
  refine sub_nonpos.mp
    (maximum (u := fun x => extend f x - extend g x) ?_ ?_ ?_ _ hz)
  · intro x hx
    simp only [sub_eq_add_neg]
    exact (hb x (hs hx)).upper.add (hg x hx).continuousAt.neg.upperSemicontinuousAt
  · intro x hx
    exact sub_nonpos.mpr ((hb x (hs (b.bd_subset hx))).extend_mono
      (hg x (b.bd_subset hx)).boundedAt (hbd x hx))
  · intro x hx
    obtain ⟨c, hm, hsub, he⟩ := basis x (hs (interior_subset hx)) _ (mem_interior_iff_mem_nhds.mp hx)
    refine ⟨c, hm, hsub, ?_⟩
    rw [c.avg_sub]
    exact sub_le_sub he ((hg.mono hsub).extend_eq_sum (interior_subset hm)).ge

theorem wpshOn_of_basis_classical (hU : IsOpen U)
    (hb : ∀ x ∈ U, BoundedAt x f)
    (hu : ∀ z, pt z ∈ U → UpperSemicontinuousAt f z)
    (basis : ∀ x ∈ U, ∀ V ∈ 𝓝 x, ∃ c : Box K, x ∈ interior c.set ∧ c.set ⊆ V ∧
      ∀ z, pt z ∈ c.set → f z ≤ c.avg (extend f) (pt z)) :
    WPSHOn U f := by
  refine wpshOn_of_basis hU hb hu ?_
  intro x hx V hV
  obtain ⟨c, hm, hsub, he⟩ := basis x hx V hV
  refine ⟨c, hm, hsub, le_of_forall_gt_imp_ge_of_dense fun r hr => (hb x hx).extend_le ?_⟩
  filter_upwards [tendsto_pt_cn x (mem_interior_iff_mem_nhds.mp hm),
    ((c.continuousAt_avg (extend f) (interior_subset hm)).tendsto.comp (tendsto_pt_cn x))
      (gt_mem_nhds hr)] with z hz h using (he z hz).trans (le_of_lt h)

end OAI.NumberTheory.Langlands.BLine
