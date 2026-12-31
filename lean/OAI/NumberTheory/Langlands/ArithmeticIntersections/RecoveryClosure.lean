module

public import OAI.NumberTheory.Langlands.Profile.Jordan.JordanOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Recovery.Sandwich

/-!
# Construction of Jordan recovery sequences
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Set Filter _root_.MeasureTheory Function TimeGroup
open scoped NNReal ENNReal Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {h : Profile G → ℝ≥0∞} {w : ℝ} {c p : TimeGroup G → ℝ≥0} {R : G → G → Prop}


namespace Recovery
variable {f g B : Profile G}

section
omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

def trim (f : Profile G) (t : ℝ) : Profile G :=
  .ofBound (fun x ↦ max (f x - max t 0) 0)
    ((f.measurable.sub_const _).max measurable_const)
    (fun _ ↦ le_max_right ..)
    ⟨f, fun x ↦ max_le (sub_le_self _ (le_max_right ..)) (f.nonneg x)⟩

theorem trim_le (f : Profile G) (t : ℝ) : trim f t ≤ f :=
  fun x ↦ max_le (sub_le_self _ (le_max_right ..)) (f.nonneg x)

theorem trim_apply {t : ℝ} (ht : 0 ≤ t) (f : Profile G) (x) :
    trim f t x = max (f x - t) 0 :=
  show max (f x - max t 0) 0 = _ by rw [max_eq_left ht]

theorem trim_anti (f : Profile G) : Antitone (trim f) :=
  fun _ _ h _ ↦ max_le_max (sub_le_sub le_rfl (max_le_max h le_rfl)) le_rfl

theorem trim_zero (f : Profile G) : trim f 0 = f :=
  Profile.ext fun x ↦ by rw [trim_apply le_rfl, sub_zero, max_eq_left (f.nonneg_apply x)]

theorem tsupport_mono (h : f ≤ g) : tsupport f ⊆ tsupport g :=
  closure_mono fun x hx ↦ ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne (f.nonneg x)
    (Ne.symm hx)) (h x))

end

theorem continuous_trim (f : Profile G) : Continuous (trim f) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact Profile.tendsto_of_dominated f (.of_forall fun x ↦
    (by fun_prop : Continuous (fun t ↦ max (f x - max t 0) 0)).tendsto t)
    (.of_forall (trim_le f))

omit [CompactSpace G] in
theorem trim_shift (hf : Continuous f) (hc : Tendsto c (𝓝 1) (𝓝 1))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ∀ᶠ z in 𝓝 1, c z • (trim f t).left z ≤ trim f s := by
  have ht := hs.trans hst.le
  have hh : ∀ᶠ z in 𝓝 1, ∀ y ∈ tsupport f, c z * (f y - t) < f (z * y) - s := by
    refine f.hasCompactSupport.eventually_forall_of_forall_eventually fun y _ ↦ ?_
    have hc' := NNReal.continuous_coe.continuousAt.tendsto.comp hc
    let p := ((1 : TimeGroup G), y)
    have h1 := continuous_fst.tendsto p
    have h2 := continuous_snd.tendsto p
    exact ((hc'.comp h1).mul ((hf.continuousAt.tendsto.comp
      h2).sub_const _)).eventually_lt
      ((hf.continuousAt.tendsto.comp (h1.mul h2)).sub_const _)
      (by simpa [p] using hst)
  filter_upwards [hh] with z hz x
  rw [Profile.smul_apply, Profile.left_apply, trim_apply ht, trim_apply hs,
    mul_max_of_nonneg _ _ (c z).coe_nonneg, mul_zero]
  refine max_le ?_ (le_max_right ..)
  by_cases hx : f (z⁻¹ * x) = 0
  · rw [hx]
    exact le_max_of_le_right (mul_nonpos_of_nonneg_of_nonpos
      (c z).coe_nonneg (sub_nonpos.mpr ht))
  · have h := hz _ (subset_tsupport _ hx)
    rw [mul_inv_cancel_left] at h
    exact le_max_of_le_left h.le

theorem exists_roof {U : Set (TimeGroup G)} (hU : IsOpen U) (hfU : tsupport f ⊆ U) :
    ∃ B : Profile G, Continuous B ∧ f ≤ trim B 1 ∧ tsupport B ⊆ U := by
  obtain ⟨g, hg, hgc, hgU, hg'⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen f.hasCompactSupport hU hfU
  let b : Profile G := ⟨g, .of_continuous g.continuous hgc, fun x ↦ (hg' x).1⟩
  obtain ⟨C, hC, hCf⟩ := f.isSignal.bdd_pos
  let a : ℝ≥0 := ⟨C + 1, by positivity⟩
  refine ⟨a • b, continuous_const.mul g.continuous, fun x ↦ ?_, ?_⟩
  · by_cases hx : f x = 0
    · rw [hx]; exact Profile.nonneg_apply ..
    · rw [trim_apply zero_le_one, Profile.smul_apply, show b x = 1 from hg (subset_tsupport _ hx),
        mul_one, show (a : ℝ) = C + 1 from rfl, add_sub_cancel_right]
      exact le_max_of_le_left (by simpa only [Profile.norm_apply] using hCf x)
  · apply Set.Subset.trans _ hgU
    apply closure_mono
    intro x hx hx'
    exact hx (show (a • b) x = 0 by rw [Profile.smul_apply, show b x = 0 from hx', mul_zero])

variable [T2Space G] [SecondCountableTopology G]

private theorem exists_target {ε : ℝ} (hε : 0 < ε) (f : Profile G) :
    ∃ g : Profile G, Continuous g ∧ dist f g < ε := by
  obtain ⟨U, hU, hu⟩ := Profile.exists_nhds_convolve_dist_le f (half_pos hε)
  obtain ⟨b, hb, hs⟩ := exists_left_bump hU
  exact ⟨_, b.continuous_convolve f,
    by rw [dist_comm]; exact (hu b hb (hs.trans inter_subset_left)).1.trans_lt (half_lt_self hε)⟩

private theorem target_params (hf : h f ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) {C : ℝ≥0∞} (hC : h f < C) (hC' : C ≠ ∞) :
    ∃ M : ℝ, ∃ g : Profile G, ∃ δ : ℝ, 0 ≤ M ∧ Continuous g ∧ 0 < δ ∧
      ∀ t ∈ Ioo 0 δ, t ≤ 1 ∧ cost h M t (trim g t) f < C ∧
        ∀ x, cost h M t (trim g t) x < C → dist x f < ε := by
  obtain ⟨M, hM⟩ := exists_gt (C.toReal / (ε/2))
  have hM' : 0 < M := lt_of_le_of_lt (by positivity) hM
  have hg' : 0 < C.toReal - (h f).toReal := sub_pos.mpr ((ENNReal.toReal_lt_toReal hf hC').mpr hC)
  obtain ⟨g, hg, hfg⟩ := exists_target (div_pos hg' hM') f
  have ht0 : cost h M 0 (trim g 0) f < C := by
    rw [trim_zero, cost, penalty, zero_mul, add_zero]
    rw [← ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.mpr ⟨hf, by simp⟩) hC',
      ENNReal.toReal_add hf (by simp), ENNReal.toReal_ofReal (by positivity)]
    linarith only [(lt_div_iff₀ hM').mp hfg]
  have hcont : Continuous fun t ↦ cost h M t (trim g t) f :=
    continuous_const.add (ENNReal.continuous_ofReal.comp
      ((continuous_const.mul (continuous_const.dist (continuous_trim g))).add
        (continuous_id.mul continuous_const)))
  obtain ⟨δ, hδ, ht⟩ := Metric.eventually_nhds_iff.mp (((hcont.tendsto 0).eventually
    (gt_mem_nhds ht0)).and (eventually_lt_nhds zero_lt_one))
  refine ⟨M, g, δ, hM'.le, hg, hδ, fun t htδ ↦ ?_⟩
  obtain ⟨htf, ht1⟩ := ht (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos htδ.1]; exact htδ.2)
  have hlow x (hx : cost h M t (trim g t) x < C) : dist x (trim g t) < ε/2 := by
    have hpen := (ENNReal.toReal_lt_toReal (by simp) hC').mpr
      ((show ENNReal.ofReal _ ≤ cost h M t (trim g t) x from le_add_self).trans_lt hx)
    rw [ENNReal.toReal_ofReal (penalty_nonneg hM'.le htδ.1.le), penalty] at hpen
    have hlo := (div_lt_iff₀ (half_pos hε)).mp hM
    exact lt_of_mul_lt_mul_left
      ((le_add_of_nonneg_right (mul_nonneg htδ.1.le x.mass_nonneg)).trans_lt (hpen.trans hlo)) hM'.le
  refine ⟨ht1.le, htf, fun x hx ↦ ?_⟩
  exact (dist_triangle_right x f _).trans_lt
    ((add_lt_add (hlow x hx) (hlow f htf)).trans_eq (add_halves ε))

theorem exists_approx (hi : RecoveryInput w h c p)
    (hf : h f ≠ ∞) (hw : f.mass < w) (hR : LocalLabels R) (hRf : LabelRespect R f)
    (hB : Continuous B) (hBf : f ≤ trim B 1) {ε : ℝ} (hε : 0 < ε)
    {C : ℝ≥0∞} (hC : h f < C) (hC' : C ≠ ∞) :
    ∃ y ≤ B, LabelRespect R y ∧ y.Jordan ∧ dist y f < ε ∧ h y < C := by
  let r := min ε ((w - f.mass)/2)
  have hr : 0 < r := lt_min hε (half_pos (sub_pos.mpr hw))
  obtain ⟨M, g, δ, hM, hg, hδ, ht⟩ := target_params hf hr hC hC'
  have hfit {x y} (hx : dist x f < r) (hy : dist y f < r) : (x ⊔ y).mass < w := by
    have hr' : r ≤ (w - f.mass)/2 := min_le_right ..
    linarith only [hx, hy, hr', Profile.mass_le_dist_add (x ⊔ y) f, Profile.dist_sup_le_add x y f]
  have hX t (htδ : t ∈ Ioo 0 δ) :
      ∃ x, Minimal h M R t (trim g t) (trim B t) x ∧ dist x f < r ∧ h x < C := by
    obtain ⟨ht1, hcost, hlow⟩ := ht t htδ
    have hmem : f ∈ domain R (trim B t) := ⟨hBf.trans (trim_anti B ht1), hRf⟩
    obtain ⟨x, hx⟩ := exists_minimal hi hM htδ.1.le hmem hcost
      (fun x y hx hy ↦ hfit (hlow x hx) (hlow y hy))
    have hxc := (hx.min _ hmem).trans_lt hcost
    exact ⟨x, hx, hlow _ hxc, le_cost.trans_lt hxc⟩
  choose! X hX hXd hXc using hX
  obtain ⟨t, htδ, y, hy, hRy, hJ, hd⟩ := sandwich hi.scale hR hδ hB X
    (fun t ht ↦ (hX t ht).mem.1.trans (trim_le B t)) (fun t ht ↦ (hX t ht).mem.2)
    fun s hs t ht hst ↦ (hX t ht).compare hi hR hM hs.1.le hst (hX s hs)
      (hfit (hXd t ht) (hXd s hs)) (trim_shift hg hi.scale hs.1.le hst)
      (trim_shift hB hi.scale hs.1.le hst)
  refine ⟨y, hy, hRy, hJ, ?_, ?_⟩
  · have hh := dist_triangle y (X t) f
    rw [hd, zero_add] at hh
    exact hh.trans_lt ((hXd t htδ).trans_le (min_le_left ..))
  · have hty : Tendsto (fun _ : Unit ↦ X t) (pure ()) (𝓝 y) := by
      rw [tendsto_iff_dist_tendsto_zero]
      simpa only [dist_comm (X t), hd] using tendsto_const_nhds (x := (0 : ℝ))
    exact lt_of_le_of_lt ((hi.lsc.isClosed_preimage _).mem_of_tendsto hty
      (.of_forall fun _ ↦ show h (X t) ≤ _ from le_rfl)) (hXc t htδ)

theorem recovery (hi : RecoveryInput w h c p)
    (hf : h f ≠ ∞) (hw : f.mass < w) (hR : LocalLabels R) (hRf : LabelRespect R f)
    {U : Set (TimeGroup G)} (hU : IsOpen U) (hfU : tsupport f ⊆ U)
    {P : Profile G → Prop} (hP : ∀ y, LabelRespect R y → tsupport y ⊆ U → P y) :
    HasJordanRecovery h f P := by
  obtain ⟨B, hB, hBf, hBU⟩ := exists_roof hU hfU
  obtain ⟨ε, -, hε, hε'⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨C, -, hC, hC'⟩ := exists_seq_strictAnti_tendsto' (lt_top_iff_ne_top.mpr hf)
  choose y hy hRy hJ hd hh using fun n ↦ exists_approx hi hf hw hR hRf hB hBf
    (hε n).1 (hC n).1 (hC n).2.ne
  have ht : Tendsto y atTop (𝓝 f) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hd n).le) hε')
  refine ⟨B, y, hBf.trans (trim_le B 1), hy, hJ, ht, tendsto_order.mpr ⟨?_, ?_⟩,
    fun n ↦ hP _ (hRy n) ((tsupport_mono (hy n)).trans hBU)⟩
  · exact fun a ha ↦ ht.eventually (hi.lsc f a ha)
  · exact fun _ ha ↦ (hC'.eventually (gt_mem_nhds ha)).mono fun n hn ↦ (hh n).trans hn

theorem recovery_support (hi : RecoveryInput w h c p)
    (hf : h f ≠ ∞) (hw : f.mass < w)
    {U : Set (TimeGroup G)} (hU : IsOpen U) (hfU : tsupport f ⊆ U)
    {P : Profile G → Prop} (hP : ∀ y : Profile G, tsupport y ⊆ U → P y) :
    HasJordanRecovery h f P :=
  recovery hi hf hw (R := fun _ _ ↦ False) (.of_forall fun _ _ _ ↦ id)
    (fun _ _ ↦ False.elim) hU hfU (fun y _ ↦ hP y)

theorem recoverable (hi : RecoveryInput w h c p) : JordanRecoverable w h :=
  fun _ hw hf ↦ recovery_support hi hf hw isOpen_univ (subset_univ _) (fun _ _ ↦ trivial)

omit [T2Space G] [SecondCountableTopology G] in
theorem left_covariant
    (hp : Tendsto p (𝓝 1) (𝓝 1)) (hl : LowerSemicontinuous h)
    (hs : ∀ f g : Profile G, (f ⊔ g).mass < w → h (f ⊔ g) + h (f ⊓ g) ≤ h f + h g)
    (hc : ∀ f : Profile G, f.mass < w → ∀ z, h (f.left z) = p z * h f) :
    RecoveryInput w h (fun _ ↦ 1) p := by
  refine ⟨hl, tendsto_const_nhds, hp, .of_forall fun z _ f g hw ↦ ?_⟩
  rw [one_smul, inv_one, one_smul, ← hc f hw,
    ← hc _ ((Profile.mass_le_mass inf_le_left).trans_lt hw),
    Profile.left_inf, Profile.left_inv_cancel']
  exact hs _ _

omit [T2Space G] [SecondCountableTopology G] in
theorem check (hr : JordanRecoverable w (fun f ↦ h f.check)) : JordanRecoverable w h := by
  intro f hw hf
  obtain ⟨B, y, hb, hy, hJ, ht, hh, -⟩ := hr f.check (by simpa) (by simpa)
  exact ⟨B.check, fun n ↦ (y n).check, by simpa using Profile.check_mono hb,
    fun n ↦ Profile.check_mono (hy n), fun n ↦ (hJ n).check, by
      have hm := Profile.continuous_check.continuousAt.tendsto.comp ht
      rw [Profile.check_check] at hm
      exact hm, by simpa using hh, fun _ ↦ trivial⟩

theorem right_covariant
    (hp : Tendsto p (𝓝 1) (𝓝 1)) (hl : LowerSemicontinuous h)
    (hs : ∀ f g : Profile G, (f ⊔ g).mass < w → h (f ⊔ g) + h (f ⊓ g) ≤ h f + h g)
    (hc : ∀ f : Profile G, f.mass < w → ∀ z, h (f.right z) = p z * h f) :
    JordanRecoverable w h := by
  refine check (recoverable (left_covariant (p := fun z ↦ p z⁻¹) ?_
    (hl.comp Profile.continuous_check) ?_ ?_))
  · exact hp.comp (by simpa using continuous_inv.tendsto (1 : TimeGroup G))
  · intro f g hw
    rw [Profile.check_sup, Profile.check_inf]
    exact hs _ _ (by rw [← Profile.check_sup, Profile.mass_check]; exact hw)
  · intro f hw z
    rw [Profile.check_left, hc _ (by simpa)]

end Recovery

theorem recoveryTheory : RecoveryTheory where
  left hi := Recovery.recoverable hi
  left_support hi _ hw hf _ hU hfU :=
    Recovery.recovery_support hi hf hw hU hfU (fun _ ↦ id)
  left_labels hi _ hw hf _ hR hRf :=
    Recovery.recovery hi hf hw hR hRf isOpen_univ (subset_univ _) (fun _ hy _ ↦ hy)
  of_right_covariant := Recovery.right_covariant

end OAI.NumberTheory.Langlands.ArithmeticIntersections
