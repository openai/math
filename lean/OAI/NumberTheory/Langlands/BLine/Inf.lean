module

public import OAI.NumberTheory.Langlands.BLine.PSHBasic
public import Mathlib.Analysis.Convex.Combination

/-! # Taking the infimum over a real parameter

Construct the infimum function on nonclassical points by first taking constant
parameter extensions. This avoids any assumption of continuity in the base.
-/

@[expose] public section

noncomputable section

open Topology Filter Set

namespace OAI.NumberTheory.Langlands.BLine

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [IsAlgClosed K] [CompleteSpace K]

variable {U : Set (BLine K)} {x : BLine K} {f g : K → ℝ} {I : Set ℝ}
variable {F : K → ℝ → ℝ} {L : NNReal}

omit [CompleteSpace K] in
theorem BoundedAt.extend_eq_of_dist (hf : BoundedAt x f) (hg : BoundedAt x g)
    (h : Tendsto (fun z => dist (f z) (g z)) x.cn (𝓝 0)) :
    extend f x = extend g x := by
  suffices ∀ a b, extend f x < a → extend g x < b →
      extend f x ≤ b ∧ extend g x ≤ a by
    obtain ⟨a, ha⟩ := exists_gt (extend f x)
    obtain ⟨b, hb⟩ := exists_gt (extend g x)
    exact le_antisymm (le_of_forall_gt_imp_ge_of_dense fun _ hc => (this _ _ ha hc).1)
      (le_of_forall_gt_imp_ge_of_dense fun _ hc => (this _ _ hc hb).2)
  intro a b ha hb
  obtain ⟨a', ha', haa⟩ := exists_between ha
  obtain ⟨b', hb', hbb⟩ := exists_between hb
  constructor
  · apply hf.extend_le
    filter_upwards [hg.eventually_lt hb', h.eventually
      (gt_mem_nhds (sub_pos.mpr hbb))] with z hz (hd : dist (f z) (g z) < b - b')
    rw [Real.dist_eq, abs_lt] at hd
    linarith only [hd.2, hz]
  · apply hg.extend_le
    filter_upwards [hf.eventually_lt ha', h.eventually
      (gt_mem_nhds (sub_pos.mpr haa))] with z hz (hd : dist (f z) (g z) < a - a')
    rw [Real.dist_eq, abs_lt] at hd
    linarith only [hd.1, hz]

omit [CompleteSpace K] in
theorem extend_eval
    (hU : U ∈ 𝓝 x)
    (hL : ∀ z, pt z ∈ U → LipschitzOnWith L (F z) I)
    {t : ℝ} (ht : I ∈ 𝓝 t) (hg : Tendsto g x.cn (𝓝 t))
    (hc : BoundedAt x (fun z => F z t))
    (hv : BoundedAt x (fun z => F z (g z))) :
    extend (fun z => F z (g z)) x = extend (fun z => F z t) x := by
  apply hv.extend_eq_of_dist hc
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg))
    (g := fun z => L * dist (g z) t)
  · filter_upwards [tendsto_pt_cn x hU, hg ht] with z hz hzg
    exact (hL z hz).dist_le_mul _ hzg _ (mem_of_mem_nhds ht)
  · simpa only [dist_self, mul_zero] using (hg.dist (tendsto_const_nhds (x := t))).const_mul (L : ℝ)

/-- Open-interval infimum principle; no assumption of convexity in the parameter.
Also gives the extension formula. -/
theorem wpshOn_of_inf_ext
    (hU : IsOpen U) (ho : IsOpen I) (hc : Convex ℝ I) (hne : I.Nonempty)
    (hL : ∀ z, pt z ∈ U → LipschitzOnWith L (F z) I)
    (hF : ∀ V : Set (BLine K), IsOpen V → V ⊆ U →
      ∀ t, HarmOn V t → (∀ z, pt z ∈ V → t z ∈ I) →
      WPSHOn V (fun z => F z (t z)))
    (h : ∀ z, pt z ∈ U → IsGLB (F z '' I) (f z))
    (hl : ∀ y ∈ U, ∃ c, ∀ᶠ z in y.cn, c ≤ f z) :
    WPSHOn U f ∧ ∀ y ∈ U,
      IsGLB ((fun t => extend (fun z => F z t) y) '' I) (extend f y) := by
  have hor t (ht : t ∈ I) := hF _ hU .rfl _ (harmOn_const t) (fun _ _ => ht)
  let H y t := extend (fun z => F z t) y
  let u y := sInf (H y '' I)
  have glb y (hy : y ∈ U) : IsGLB (H y '' I) (u y) := by
    obtain ⟨c, hc⟩ := hl y hy
    refine isGLB_csInf (hne.image _) ⟨c, ?_⟩
    rintro _ ⟨t, ht, rfl⟩

    apply (hor _ ht y hy).boundedAt.le_extend
    apply Eventually.frequently
    filter_upwards [tendsto_pt_cn y (hU.mem_nhds hy), hc] with z hz hz'
    exact hz'.trans ((h z hz).1 ⟨t, ht, rfl⟩)
  have up y (hy : y ∈ U) : UpperSemicontinuousAt u y := by
    intro a ha
    obtain ⟨_, ⟨t, ht, rfl⟩, -, hta⟩ := (glb y hy).exists_between ha
    filter_upwards [hU.mem_nhds hy, (hor _ ht y hy).upper a hta] with w hw hwa
    exact lt_of_le_of_lt ((glb w hw).1 ⟨t, ht, rfl⟩) hwa
  suffices sh : ∀ y ∈ U, SHPt u y by
    have both y (hy : y ∈ U) : WPSHAt y f ∧ extend f y = u y := by
      refine wpshAt_of_rep ?_ (mem_of_superset (hU.mem_nhds hy) fun w hw => sh w hw) ?_
      · obtain ⟨t, ht⟩ := hne
        obtain ⟨C, hC⟩ := (hor _ ht y hy).boundedAt
        obtain ⟨c, hc⟩ := hl y hy
        apply BoundedAt.of_bounds (b := C) hc
        filter_upwards [tendsto_pt_cn y (hU.mem_nhds hy), hC] with z hz hz'
        exact le_trans ((h z hz).1 ⟨t, ht, rfl⟩) (abs_le.mp hz').2
      · filter_upwards [tendsto_pt_cn y (hU.mem_nhds hy)] with z hz
        have eq : H (pt z) '' I = F z '' I :=
          image_congr fun t ht => (hor t ht _ hz).extend_pt
        exact (h z hz).unique (eq ▸ glb _ hz)

    exact ⟨fun y hy => (both y hy).1, fun y hy => by
      rw [(both y hy).2]; exact glb y hy⟩
  intro y hy
  refine ⟨up y hy, U, hU.mem_nhds hy, ?_⟩
  intro b hi hsub
  have hb := interior_subset hi
  apply le_of_forall_pos_le_add
  intro ε hε
  have ap w (hw : w ∈ b.bd) : ∃ t ∈ I, H w t ≤ u w + ε := by
    obtain ⟨_, ⟨t, ht, rfl⟩, -, hte⟩ :=
      (glb w (hsub (b.bd_subset hw))).exists_between (lt_add_of_pos_right _ hε)
    exact ⟨t, ht, hte.le⟩
  choose! φ hφ ap using ap
  let t := b.interp φ
  have ht : HarmOn b.set t := b.harmOn_interp φ
  have ti w (hw : w ∈ b.set) : extend t w ∈ I := by
    unfold t
    rw [b.extend_interp φ hw]
    exact hc.sum_mem (fun v _ => b.weight_nonneg hw v) (b.sum_weight hw) hφ
  let g z := F z (t z)
  have hg : WPSHOn b.set g := by
    intro w hw
    have hn : ∀ᶠ v in 𝓝 w, extend t v ∈ I :=
      (ht w hw).continuousAt (ho.mem_nhds (ti w hw))
    obtain ⟨V, hV, hVo, hv⟩ := mem_nhds_iff.mp
      (inter_mem (hU.mem_nhds (hsub hw)) ((ht w hw).eventually.and hn))
    apply hF V hVo (fun _ h => (hV h).1) t (fun _ h => (hV h).2.1) _ w hv

    intro z hz
    rw [← (hV hz).2.1.extend_pt]
    exact (hV hz).2.2
  have eg w (hw : w ∈ b.set) : extend g w = H w (extend t w) :=
    extend_eval (hU.mem_nhds (hsub hw)) hL (ho.mem_nhds (ti w hw)) (ht w hw).tendsto
      (hor _ (ti w hw) w (hsub hw)).boundedAt (hg w hw).boundedAt
  calc
    u y ≤ extend g y := by
      rw [eg y hb]
      exact (glb y hy).1 ⟨_, ti y hb, rfl⟩
    _ ≤ b.avg (extend g) y := hg.extend_le_sum hb
    _ ≤ b.avg (fun w => u w + ε) y := by
      apply b.avg_le hb
      intro w hw
      have et : extend t w = φ w := b.extend_interp_of_mem_bd φ hw
      rw [eg w (b.bd_subset hw), et]
      exact ap w hw
    _ = _ := by rw [b.avg_add u (fun _ => ε), b.avg_const hb]

/-- Closed-interval version. Only need harmonic tests valued in the interior. -/
theorem wpshOn_of_inf_Icc {a b : ℝ}
    (hU : IsOpen U) (hab : a < b)
    (hL : ∀ z, pt z ∈ U → LipschitzOnWith L (F z) (Icc a b))
    (hF : ∀ V : Set (BLine K), IsOpen V → V ⊆ U →
      ∀ t, HarmOn V t → (∀ z, pt z ∈ V → t z ∈ Ioo a b) →
      WPSHOn V (fun z => F z (t z)))
    (h : ∀ z, pt z ∈ U → IsGLB (F z '' Icc a b) (f z)) :
    WPSHOn U f := by
  have ne := nonempty_Ioo.mpr hab
  refine (wpshOn_of_inf_ext hU isOpen_Ioo (convex_Ioo a b) ne
    (fun z hz => (hL z hz).mono Ioo_subset_Icc_self) hF ?_ ?_).1
  · intro z hz
    refine ⟨fun x hx => (h z hz).1 (image_mono Ioo_subset_Icc_self hx), ?_⟩
    intro x hx
    apply (h z hz).2
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
    have : NeBot (𝓝[Ioo a b] t) := mem_closure_iff_nhdsWithin_neBot.mp ht'
    apply ge_of_tendsto (((hL z hz).continuousOn t ht).mono Ioo_subset_Icc_self)
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact hx ⟨v, hv, rfl⟩

  · intro y hy
    obtain ⟨t, ht⟩ := ne
    obtain ⟨C, hC⟩ := (hF _ hU .rfl _ (harmOn_const t) (fun _ _ => ht) y hy).boundedAt
    refine ⟨-C - L * (b - a), ?_⟩
    filter_upwards [tendsto_pt_cn y (hU.mem_nhds hy), hC] with z hz hz'
    apply (h z hz).2
    rintro _ ⟨v, hv, rfl⟩
    have hvt : dist v t ≤ b - a := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith only [hv.1, hv.2, ht.1, ht.2]
    have hL' := ((hL z hz).dist_le_mul v hv t (Ioo_subset_Icc_self ht)).trans
      (mul_le_mul_of_nonneg_left hvt L.coe_nonneg)
    rw [Real.dist_eq, abs_le] at hL'
    linarith only [hL'.1, (abs_le.mp hz').1]

end OAI.NumberTheory.Langlands.BLine
