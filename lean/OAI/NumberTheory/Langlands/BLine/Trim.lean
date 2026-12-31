module

public import OAI.NumberTheory.Langlands.BLine.HighBasic
public import OAI.NumberTheory.Langlands.BLine.BoxBasic
public import OAI.NumberTheory.Langlands.BLine.HarmBasic

import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Trimming lemma and comparison

Around any point of a compact inside an open, fit a box whose boundary
avoids the compact. This gives the maximum principle from a SINGLE box
(test a positive excess on the compact closure of its positivity locus).
Thus approximate box comparison entails the interior bound, with no
accumulation of error.
-/

public section

namespace OAI.NumberTheory.Langlands.BLine

open Filter Topology Set
variable {K : Type*} [NontriviallyNormedField K]
  [IsUltrametricDist K] [IsAlgClosed K]
  {x y : BLine K} {S U : Set (BLine K)}

private theorem push_radius (d : Disk K)
    (hU : U ∈ 𝓝 d.g) :
    (∀ t < d.r, ∃ d' : Disk K, d'.g ∈ U ∧ d'.c = d.c ∧ t < d'.r ∧ d'.r < d.r) ∧
    (∀ t > d.r, ∃ d' : Disk K, d'.g ∈ U ∧ d'.c = d.c ∧ d.r < d'.r ∧ d'.r < t) := by
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (show (gauss d.c) ⁻¹' U ∈ 𝓝 d.r from d.continuous_vertex.continuousAt hU)
  have hmem (e : Disk K) (he : e.c = d.c) (ha : a < e.r) (hb : e.r < b) :
      e.g ∈ U := by
    simpa [Disk.g, he] using hab (show e.r ∈ Ioo a b from ⟨ha, hb⟩)
  constructor
  · intro t ht
    obtain ⟨e, he, h₁, h₂⟩ := Disk.exists_between d.c (le_max_left ..)
      (max_lt d.pos (max_lt ha ht))
    rw [max_lt_iff, max_lt_iff] at h₁
    exact ⟨e, hmem e he h₁.2.1 (h₂.trans hb), he, h₁.2.2, h₂⟩
  · intro t ht
    obtain ⟨e, he, h₁, h₂⟩ := Disk.exists_between d.c d.pos.le (lt_min hb ht)
    rw [lt_min_iff] at h₂
    exact ⟨e, hmem e he (ha.trans h₁) h₂.1, he, h₁, h₂.2⟩

omit [IsAlgClosed K] [IsUltrametricDist K] in
private theorem frontier_le {V : Set (BLine K)} (hU : frontier U ⊆ S)
    (hV : frontier V ⊆ S) : frontier (U ∩ V) ⊆ S :=
  (frontier_inter_subset ..).trans
    (union_subset (inter_subset_left.trans hU) (inter_subset_right.trans hV))

/-- Directed family of boxes with boundary avoiding S. -/
theorem trim (hS : IsCompact S) (hx : x ∈ S) (hU : ∀ y ∈ S, U ∈ 𝓝 y) :
    ∃ b : Box K, x ∈ b.set ∧ (∀ y ∈ b.bd, y ∉ S) ∧ b.set ⊆ U := by
  let I := {b : Box K // x ∈ b.set ∧ frontier b.set ⊆ Sᶜ}
  obtain ⟨i⟩ : Nonempty I := by
    obtain ⟨t, ht, hm⟩ := hS.exists_isMaxOn ⟨x, hx⟩ (continuous_eval 0).continuousOn
    obtain ⟨r, hr⟩ := exists_gt (t 0)
    obtain ⟨d, hd, h₁, _⟩ := Disk.exists_between (0 : K) (t.nonneg _) hr
    have h (y) (hy : y ∈ S) : y d.c < d.r := by rw [hd]; exact (hm hy).trans_lt h₁
    refine ⟨d.box, ?_⟩
    rw [Disk.box_set, d.frontier_closed, singleton_subset_iff]
    exact ⟨(h x hx).le, fun hy => d.g_c.not_lt (h _ hy)⟩
  have : Nonempty I := ⟨i⟩
  let g (j : I) := j.val.set
  have hdir : Directed (· ⊇ ·) g := by
    intro j k
    have hm := And.intro j.prop.1 k.prop.1
    obtain ⟨b, hb⟩ := j.val.exists_inter k.val ⟨x, hm⟩
    refine ⟨⟨b, ?_⟩, (hb.subset.trans inter_subset_left), (hb.subset.trans inter_subset_right)⟩
    rw [hb]
    exact ⟨hm, frontier_le j.prop.2 k.prop.2⟩
  have hsub : ⋂ j, g j ⊆ S := by
    intro y hy
    by_contra hn
    have hopen := hS.isClosed.isOpen_compl
    obtain ⟨b, hyb, hb⟩ := exists_box (hopen.mem_nhds hn)
    have hy' := interior_subset hyb
    have hx' : x ∉ b.set := fun h => hb h hx
    rw [b.mem_set, not_and_or] at hx'
    rcases hx' with hx' | hx'
    · obtain ⟨e, he, hc, h₁, h₂⟩ :=
        (push_radius _ (hopen.mem_nhds (hb b.outer_mem))).2 _ (lt_of_not_ge hx')
      rw [← hc] at h₂
      have hx₁ : x ∈ i.val.set ∩ e.openedᶜ := ⟨i.prop.1, h₂.not_gt⟩
      obtain ⟨c, hc'⟩ := i.val.exists_inter_opened_compl e ⟨x, hx₁⟩
      have hm : x ∈ c.set ∧ frontier c.set ⊆ Sᶜ := by
        rw [hc']
        refine ⟨hx₁, frontier_le i.prop.2 ?_⟩
        rwa [frontier_compl, e.frontier_opened, singleton_subset_iff]
      refine (hc'.subset (mem_iInter.mp hy ⟨c, hm⟩)).2 ?_
      change y e.c < _
      rw [hc]
      exact hy'.1.trans_lt h₁
    · push Not at hx'
      obtain ⟨d, hd, hx'⟩ := hx'
      obtain ⟨e, he, hc, h₁, h₂⟩ :=
        (push_radius _ (hopen.mem_nhds (hb (b.hole_mem hd)))).1 _ hx'
      rw [← hc] at h₁
      have hm : x ∈ e.box.set ∧ frontier e.box.set ⊆ Sᶜ := by
        rw [Disk.box_set, e.frontier_closed, singleton_subset_iff]
        exact ⟨h₁.le, he⟩
      have hm' : y ∈ e.box.set := mem_iInter.mp hy ⟨e.box, hm⟩
      rw [Disk.box_set] at hm'
      change y e.c ≤ _ at hm'
      rw [hc] at hm'
      exact (hy'.2 d hd).not_gt (hm'.trans_lt h₂)
  obtain ⟨j, hj⟩ := exists_subset_nhds_of_isCompact hdir (fun i => i.val.isCompact)
    (mem_nhdsSet_iff_forall.mpr fun x hx => hU x (hsub hx))
  exact ⟨j.val, j.prop.1, fun y hy => j.prop.2 (by simpa [Box.frontier_set]), hj⟩
end OAI.NumberTheory.Langlands.BLine

namespace OAI.NumberTheory.Langlands.BLine.Scale

open Filter Topology

variable (s : Scale) {a b : ℝ}

theorem rad_pos (a : ℝ) : 0 < s.rad a := Real.exp_pos _

theorem rad_anti : StrictAnti s.rad :=
  fun _ _ h => Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg h) s.pos)

@[simp] theorem dep_rad (a : ℝ) : s.dep (s.rad a) = a := by
  rw [dep, rad, Real.log_exp, neg_div, neg_neg, mul_div_cancel₀ _ s.pos.ne']

theorem dep_le (ha : 0 < a) (hab : a ≤ b) : s.dep b ≤ s.dep a :=
  mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log ha hab)) s.pos.le

theorem dep_lt (ha : 0 < a) (hab : a < b) : s.dep b < s.dep a :=
  mul_lt_mul_of_pos_left (neg_lt_neg (Real.log_lt_log ha hab)) s.pos

theorem dep_pos (ha : 0 < a) : 0 < s.dep a ↔ a < 1 := by
  rw [dep, mul_pos_iff_of_pos_left s.pos, neg_pos, Real.log_neg_iff ha]

variable {K : Type*} [NontriviallyNormedField K] {x : BLine K}

theorem cont (hx : 0 < x 0) : ContinuousAt s.v x :=
  continuousAt_const.mul (((continuous_eval _).continuousAt.log hx.ne').neg)

theorem isOpen_band (b : ℝ) : IsOpen (s.band b : Set (BLine K)) := by
  refine isOpen_iff_mem_nhds.mpr (fun x hx => ?_)
  filter_upwards [(continuous_eval _).continuousAt (lt_mem_nhds hx.1),
    s.cont hx.1 (lt_mem_nhds hx.2)] with y h k using ⟨h, k⟩

theorem band_anti (hab : a ≤ b) : s.band b ⊆ (s.band a : Set (BLine K)) :=
  fun _ h => ⟨h.1, hab.trans_lt h.2⟩

variable [IsUltrametricDist K]

@[simp] theorem v_pt (z : K) : s.v (pt z) = s.dep ‖z‖ := by simp [v]

theorem harm (hx : 0 < x 0) : HarmAt x (fun z => s.v (pt z)) :=
  (harmAt_log_dist hx).neg.const_mul _

variable [IsAlgClosed K]

open Set

/-- Punctured disk comparison with an error at the target; only needs the
single-box comparison where positivity isn't locally excluded. -/
theorem chamber {g : K → ℝ} (z : K) (hz : pt z ∈ s.band b)
    {E : ℝ} (he : 0 ≤ E)
    (U : Set (BLine K))
    (hgood : ∀ x ∈ s.band b,
      U ∈ 𝓝 x ∨ ∀ᶠ y in x.cn, g y ≤ 0)
    (hbox : ∀ B : Box K, pt z ∈ B.set → B.set ⊆ s.band b → B.set ⊆ U →
      ∀ h, HarmOn B.set h →
        (∀ x ∈ B.bd, ∀ᶠ y in x.cn, g y ≤ h y) → g z ≤ E + h z)
    (hbound : ∃ M, ∀ z, pt z ∈ s.band b → g z ≤ M)
    (hcollar : ∀ ε > (0 : ℝ), ∃ a > b, ∀ z, pt z ∈ s.band b → s.v (pt z) < a → g z ≤ ε) :
    g z ≤ E := by
  obtain ⟨M, hM⟩ := hbound
  have ht : Tendsto (fun ε => E + ε * (1 + (s.v (pt z)-b))) (𝓝[>] 0) (𝓝 E) := by
    have h : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (h.mul_const (1 + (s.v (pt z)-b))).const_add E
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  obtain ⟨a, ha, hcol⟩ := hcollar ε hε
  let h (z : K) := ε * (1 + (s.v (pt z) - b))
  have hpos (y : K) (hy : pt y ∈ s.band b) : ε ≤ h y :=
    le_mul_of_one_le_right hε.le (le_add_of_nonneg_right (sub_nonneg.mpr hy.2.le))
  rcases le_or_gt (g z) (h z) with hsmall | hbig
  · exact hsmall.trans (le_add_of_nonneg_left he)
  let S := pt '' {y | pt y ∈ s.band b ∧ h y < g y}
  let r := s.rad (M/ε + b)
  let C := {x : BLine K | x 0 ≤ s.rad a} ∩ {x | r ≤ x 0}
  have hc : IsCompact C :=
    (compact_eval_le ..).inter_right (isClosed_le continuous_const (continuous_eval 0))
  have hsub : closure S ⊆ C := by
    refine closure_minimal ?_ hc.isClosed
    rintro _ ⟨y, ⟨hy, hg⟩, rfl⟩
    constructor
    · exact le_of_not_gt fun hnr =>
        hg.not_ge ((hcol y hy ((s.dep_lt (s.rad_pos _) hnr).trans_eq (s.dep_rad a))).trans
          (hpos y hy))
    · refine le_of_not_gt fun hn : pt y 0 < r =>
        hg.not_ge ((hM y hy).trans ((div_le_iff₀' hε).mp ?_))
      have hv : M/ε + b < s.v (pt y) :=
        (s.dep_rad _).symm.trans_lt (s.dep_lt hy.1 hn)
      exact ((lt_sub_iff_add_lt.mpr hv).trans (lt_add_of_pos_left _ zero_lt_one)).le
  have hU : ∀ x ∈ closure S, s.band b ∩ U ∈ 𝓝 x := by
    intro x hx
    have hxpos : 0 < x 0 := (s.rad_pos _).trans_le (hsub hx).2
    have hx' : x ∈ s.band b :=
      ⟨hxpos, ha.trans_le ((s.dep_rad _).symm.trans_le (s.dep_le hxpos (hsub hx).1))⟩
    refine inter_mem ((s.isOpen_band b).mem_nhds hx') ?_
    rcases hgood x hx' with hu | hnon
    · exact hu
    · obtain ⟨V, hV, hV'⟩ := hnon
      obtain ⟨_, hyV, y, ⟨hy, hg⟩, rfl⟩ := mem_closure_iff_nhds.mp hx V hV
      exact ((hε.trans_le (hpos y hy)).trans hg).not_ge (hV' hyV) |>.elim
  obtain ⟨B, hzB, hbd, hB⟩ := trim (hc.of_isClosed_subset isClosed_closure hsub)
    (subset_closure (show pt z ∈ S from ⟨z, ⟨hz, hbig⟩, rfl⟩)) hU
  refine hbox B hzB (hB.trans inter_subset_left) (hB.trans inter_subset_right) h ?_ ?_
  · intro x hx
    exact ((harmAt_const _).add ((s.harm (hB hx).1.1).sub (harmAt_const _))).const_mul _
  · intro x hx
    filter_upwards [tendsto_pt_cn x
        ((s.isOpen_band b).mem_nhds (hB (B.bd_subset hx)).1),
      tendsto_pt_cn x
        (isClosed_closure.isOpen_compl.mem_nhds (hbd x hx))]
      with y hy hnot
    exact le_of_not_gt fun hn => hnot (subset_closure ⟨y, ⟨hy, hn⟩, rfl⟩)

/-- Punctured disk maximum principle. -/
theorem band_max {g : K → ℝ} (hg : WPSHOn (s.band b) g)
    (hbound : ∃ M, ∀ z, pt z ∈ s.band b → g z ≤ M)
    (hcollar : ∀ ε > (0 : ℝ), ∃ a > b, ∀ z, pt z ∈ s.band b → s.v (pt z) < a → g z ≤ ε)
    (z : K) (hz : pt z ∈ s.band b) : g z ≤ 0 := by
  refine s.chamber z hz le_rfl Set.univ (fun _ _ => .inl univ_mem) ?_ hbound hcollar
  intro B hzB hB _ h hh hb
  rw [zero_add]
  exact hg.boundPSH.compare B hB h hh hb z hzB

end OAI.NumberTheory.Langlands.BLine.Scale
