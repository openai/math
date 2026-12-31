module

public import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.NumberTheory.Langlands.BLine.PSH
import OAI.NumberTheory.Langlands.BLine.Trap

/-!
# Compact testing and limits

Trap lemmas let us test against compact *classical* collars.
Thus approximants only need an upper bound there (strictly
relaxed), plus some point-value nearly reaching that of the
proposed limit. In particular limits under local boundedness
and classical equicontinuity are WPSH.
-/

public section

namespace OAI.NumberTheory.Langlands.BLine

open Filter Topology Set

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [IsAlgClosed K] [CompleteSpace K]
  {x : BLine K} {b B : Box K}
  {U : Set (BLine K)}

/-- Compact collar control, with a little room between the bound on
the compact and the propagated bound. -/
theorem Box.compact_test
    (hb : b.set ⊆ interior B.set) (hU : ∀ x ∈ b.bd, U ∈ 𝓝 x)
    {r t : ℝ} (hrt : r < t) (M : ℝ) :
    ∃ C : Set K, IsCompact C ∧ C ⊆ pt ⁻¹' (U ∩ b.set) ∧
      ∀ g : K → ℝ, WPSHOn B.set g → (∀ z, pt z ∈ B.set → g z ≤ M) →
        (∀ z ∈ C, g z < r) → ∀ x ∈ b.set, extend g x ≤ t := by
  classical
  choose A hc hp hA htrap using fun i : b.bd =>
    Box.exists_trap_bound hb (b.bd_subset i.prop) isOpen_interior
      (fun x hx => mem_interior_iff_mem_nhds.mpr (hU x hx)) hrt M
  refine ⟨⋃ i, pt ⁻¹' A i, isCompact_iUnion (fun i => ?_), iUnion_subset (fun i => ?_), ?_⟩
  · exact isEmbedding_pt.isCompact_iff.mpr (by rw [image_preimage_eq_of_subset (hp i)]; exact hc i)
  · exact fun z hz => ⟨interior_subset (hA i hz).1, (hA i hz).2⟩
  · intro g hg hM hC x hx
    refine ((hg.mono (hb.trans interior_subset)).extend_le_sum hx).trans
      (b.avg_le_const hx (fun y hy => le_of_lt (htrap ⟨y, hy⟩ (extend g) ?_ ?_ ?_)))
    · intro c hyc hc
      exact (hg.mono hc).extend_le_sum (interior_subset hyc)
    · intro y hy
      exact ((hg _ (B.bd_subset hy)).extend_mono_of_box (wpshAt_const M)
        (B.bd_subset hy) hM).trans_eq (extend_const ..)
    · intro z hz
      obtain ⟨z, rfl⟩ := hp _ hz
      have hw := hg _ (interior_subset (hb (hA _ hz).2))
      have hv : extend g (pt z) < r :=
        hw.extend_pt.trans_lt (hC _ (mem_iUnion_of_mem (⟨y, hy⟩ : b.bd) hz))
      exact (hw.upper r hv).mono fun _ hr => le_of_lt hr

variable {f : K → ℝ}

theorem wpshOn_of_approx
    (hU : IsOpen U)
    (hb : ∀ x ∈ U, ∃ M : ℝ, ∀ᶠ z in x.cn, |f z| ≤ M)
    (hu : ∀ z, pt z ∈ U → UpperSemicontinuousAt f z)
    (M : ℝ)
    (ha : ∀ (C : Set K), IsCompact C → C ⊆ pt ⁻¹' U →
      ∀ (g : K → ℝ), ContinuousOn g C → (∀ y ∈ C, f y < g y) →
        ∀ z, pt z ∈ U → ∀ c < f z, ∀ V ∈ 𝓝 z,
          ∃ w, WPSHOn U w ∧ (∀ y, pt y ∈ U → w y ≤ M) ∧
            (∀ y ∈ C, w y < g y) ∧ ∃ t ∈ V, c < w t) :
    WPSHOn U f := by
  refine BoundPSH.wpshOn ⟨hb, hu, ?_⟩ hU
  intro b hbu h hh hbd z hz
  by_contra! hlt
  obtain ⟨c, hc, hc'⟩ := exists_between hlt
  obtain ⟨t, ht, ht'⟩ := exists_between (sub_pos.mpr hc)
  obtain ⟨r, hr, hrt⟩ := exists_between ht
  obtain ⟨B, hbB, hB⟩ := b.exists_larger (fun x hx =>
    inter_mem (hU.mem_nhds (hbu hx)) (hh x hx).eventually)
  have hBU := hB.trans inter_subset_left
  have hhB : HarmOn B.set h := fun _ hx => (hB hx).2
  obtain ⟨N, hN⟩ := hhB.neg.wpshOn.exists_bound B.isCompact
  have hcts (y) (hy : pt y ∈ b.set) : ContinuousAt h y := by
    have hh := hh _ hy
    simpa only [ContinuousAt, cn_pt, hh.extend_pt] using hh.tendsto
  obtain ⟨C, hC, hsub, htrap⟩ := Box.compact_test hbB
    (fun x hx => eventually_comap.mp (hbd x hx)) hrt (M+N)
  obtain ⟨w, hw, hM, hg, y, ⟨hy, hc⟩, hyw⟩ := ha C hC (fun _ hy => hbu (hsub hy).2) (fun y => h y + r)
    (fun _ hy => ((hcts _ (hsub hy).2).add continuousAt_const).continuousWithinAt)
    (fun _ hy => lt_of_le_of_lt ((hsub hy).1 _ rfl) (lt_add_of_pos_right _ hr))
    z (hbu hz) c hc' _
    (inter_mem (continuous_pt.continuousAt
      (mem_interior_iff_mem_nhds.mp (b.pt_mem_interior hz)))
      ((hcts z hz) (gt_mem_nhds (show h z < c-t from lt_sub_comm.mp ht'))))
  let g y := w y + -h y
  have hps : WPSHOn B.set g := (hw.mono hBU).add hhB.neg.wpshOn
  have hyt : g y ≤ t := by
    refine (hps _ (interior_subset (hbB hy))).extend_pt.symm.trans_le
      (htrap g hps (fun z hz => add_le_add (hM z (hBU hz)) ?_)
        (fun z hz => ?_) _ hy)
    · exact (hhB.neg _ hz).extend_pt.symm.trans_le (abs_le.mp (hN _ hz)).2
    · exact sub_lt_iff_lt_add'.mpr (hg z hz)
  exact hyt.not_gt (lt_sub_iff_add_lt'.mpr ((lt_sub_iff_add_lt.mp hc).trans hyw))

variable {ι : Type*} {F : Filter ι} {w : ι → K → ℝ}

/-- Upper relaxed limit. -/
theorem wpshAt_of_limsup (hU : U ∈ 𝓝 x) (hw : ∀ᶠ i in F, WPSHOn U (w i))
    (hb : ∃ M : ℝ, ∀ᶠ p in F ×ˢ x.cn, |w p.1 p.2| ≤ M)
    (hup : ∀ z, pt z ∈ U → ∀ c > f z, ∀ᶠ p in F ×ˢ 𝓝 z, w p.1 p.2 < c)
    (hlo : ∀ z, pt z ∈ U → ∀ c < f z, ∃ᶠ p in F ×ˢ 𝓝 z, c < w p.1 p.2)
    [NeBot F] :
    WPSHAt x f := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨I, hI, S, hS, hb⟩ := mem_prod_iff.mp hM
  obtain ⟨V, hV, hS⟩ := hS
  let T := interior (U ∩ V)
  have hT (z : K) (hz : pt z ∈ T) := interior_subset hz
  have hev (z : K) (hz : pt z ∈ T) : ∀ᶠ p in F ×ˢ 𝓝 z, |w p.1 p.2| ≤ M :=
    mem_prod_iff.mpr ⟨I, hI, _, continuous_pt.continuousAt (isOpen_interior.mem_nhds hz),
      fun p hp => hb ⟨hp.1, hS (hT _ hp.2).2⟩⟩
  refine wpshOn_of_approx (U := T) isOpen_interior ?_ ?_ M ?_ x
    (mem_interior_iff_mem_nhds.mpr (inter_mem hU hV))
  · intro y hy
    refine ⟨M, ?_⟩
    filter_upwards [tendsto_pt_cn y (isOpen_interior.mem_nhds hy)] with z hz
    rw [abs_le]
    constructor
    · by_contra! he
      obtain ⟨_, h₁, h₂⟩ := ((hev z hz).and (hup z (hT z hz).1 _ he)).exists
      exact h₂.not_ge (abs_le.mp h₁).1
    · by_contra! he
      obtain ⟨_, h₁, h₂⟩ := ((hlo z (hT z hz).1 _ he).and_eventually (hev z hz)).exists
      exact h₁.not_ge (abs_le.mp h₂).2
  · intro z hz c hc
    obtain ⟨d, hd, hd'⟩ := exists_between hc
    obtain ⟨I, hI, S, hS, h⟩ := mem_prod_iff.mp (hup z (hT z hz).1 d hd)
    filter_upwards [continuous_pt.continuousAt (isOpen_interior.mem_nhds hz),
      eventually_eventually_nhds.mpr hS] with y hy hy'
    refine lt_of_le_of_lt (le_of_not_gt (fun he => ?_)) hd'
    obtain ⟨_, h₁, h₂⟩ := ((hlo y (hT y hy).1 d he).and_eventually
      (eventually_mem_set.mpr (prod_mem_prod hI hy'))).exists
    exact h₁.not_gt (h h₂)
  · intro C hC hCT g hg hfg z hz c hc V hV
    have he : ∀ᶠ p in F ×ˢ (𝓝ˢ C), p.2 ∈ C → w p.1 p.2 < g p.2 := by
      apply hC.mem_prod_nhdsSet_of_forall
      intro y hy
      obtain ⟨d, hd, hd'⟩ := exists_between (hfg y hy)
      have hdy : ∀ᶠ v in 𝓝 y, v ∈ C → d < g v :=
        eventually_nhdsWithin_iff.mp (hg y hy (lt_mem_nhds hd'))
      exact ((hup y (hT y (hCT hy)).1 d hd).and (tendsto_snd.eventually hdy)).mono
        fun _ hp h => hp.1.trans (hp.2 h)
    obtain ⟨⟨i, y⟩, hi, ⟨hw, hiI, hC⟩, hy⟩ :=
      ((hlo z (hT z hz).1 c hc).and_eventually
        ((tendsto_fst.eventually (hw.and ((eventually_mem_set.mpr hI).and he.curry))).and
          (tendsto_snd.eventually (eventually_mem_set.mpr hV)))).exists
    exact ⟨_, hw.mono (interior_subset.trans inter_subset_left),
      fun t ht => (abs_le.mp (hb (show (i, t) ∈ I ×ˢ S from ⟨hiI, hS (hT _ ht).2⟩))).2,
      fun _ ht => hC.self_of_nhdsSet _ ht ht, y, hy, hi⟩

theorem wpshAt_of_tendsto [NeBot F] (hU : U ∈ 𝓝 x)
    (hw : ∀ᶠ i in F, WPSHOn U (w i))
    (hb : ∃ M : ℝ, ∀ᶠ p in F ×ˢ x.cn, |w p.1 p.2| ≤ M)
    (h : ∀ z, pt z ∈ U →
      Tendsto (fun p => w p.1 p.2) (F ×ˢ 𝓝 z) (𝓝 (f z))) :
    WPSHAt x f :=
  wpshAt_of_limsup hU hw hb
    (fun z hz _ hc => h z hz (gt_mem_nhds hc))
    (fun z hz _ hc => ((h z hz).eventually (lt_mem_nhds hc)).frequently)

end OAI.NumberTheory.Langlands.BLine
