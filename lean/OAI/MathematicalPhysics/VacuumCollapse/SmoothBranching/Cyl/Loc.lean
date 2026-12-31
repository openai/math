module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.DilationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev

/-!
# Uniformly local Sobolev estimates

Further properties of `loc`, in particular with Sobolev weights:

* Embeddings between `cdGauge` and `loc` with the expected indices,
  compactness of balls for pointwise convergence.
* Boundedness of localization `look`, insertion `patch`, scale-sum
  `patchSum`, and dilation (uniform in positive dilation).
* Radially weighted derivatives `rpd`, raising and lowering estimates.
* A smoothing operator `trimLoc` and frequency-splitting estimates.

This is infrastructure as in
the C-method on cylinders (see manuscript Zb).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

set_option autoImplicit false

public section

open Filter Set Micro
open scoped ContDiff Topology FastInstances FastInstances.Normed
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

variable {n k : ℕ} {w : Wt (Λ n)} {r s t : ℝ}

/-! ## Elementary properties -/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V n → E}

theorem LocBall.mem (hf : LocBall w f r) : (loc w).mem f := ⟨_, hf⟩

theorem LocBall.eq_zero (hf : LocBall w f 0) : f = 0 :=
  spot_ext hf.at_zero rfl fun j => (hf.bound j).eq_zero.trans (map_zero _).symm

theorem loc_separated (w : Wt (Λ n)) : (loc (E := E) w).Separated :=
  fun _ => LocBall.eq_zero

theorem LocBall.isCd (hf : LocBall w f r) : IsCd 0 f :=
  (isCd_iff_spot zero_le).mpr
    ⟨hf.at_zero, fun j => contDiff_zero.mpr (hf.bound j).continuous⟩

theorem LocBall.recenter (hf : LocBall w f r) (i : ℤ) :
    LocBall w (Cyl.recenter i f) r :=
  ⟨by rw [recenter_apply, dy, smul_zero, hf.at_zero], fun j => by
    rw [spot_recenter]; exact hf.bound _⟩

theorem LocBall.of_le (hf : LocBall (sob s) f r) (ht : t ≤ s) :
    LocBall (sob t) f r := hf.wmono (sob_mono ht)

theorem LocBall.interp {a b θ : ℝ} (ha : LocBall (sob s) f a) (hb : LocBall (sob t) f b)
    (hθ : θ ∈ Icc 0 1) :
    LocBall (sob ((1 - θ) * s + θ * t)) f (a ^ (1 - θ) * b ^ θ) :=
  ⟨ha.at_zero, fun j => by rw [← mix_sob]; exact (ha.bound j).interp (hb.bound j) hθ⟩

theorem spot_clm (f : V n → E) (L : E →L[ℝ] F) (j : ℤ) :
    spot j (fun x => L (f x)) = fun x => L (spot j f x) :=
  look_map j _ _ L.toLinearMap

theorem LocBall.clm (hf : LocBall w f r) (L : E →L[ℝ] F) :
    LocBall w (fun x => L (f x)) (‖L‖ * r) :=
  ⟨by rw [hf.at_zero, map_zero], fun j => by
    rw [spot_clm f L]
    exact (hf.bound j).clm L⟩

theorem spot_fst (f : V n → E × F) (j : ℤ) :
    spot j (fun x => (f x).1) = (fun x => (spot j f x).1) :=
  spot_clm f (ContinuousLinearMap.fst ℝ E F) j

theorem spot_snd (f : V n → E × F) (j : ℤ) :
    spot j (fun x => (f x).2) = (fun x => (spot j f x).2) :=
  spot_clm f (ContinuousLinearMap.snd ℝ E F) j

theorem loc_prod_exact {f : V n → E × F} :
    LocBall w f r ↔ LocBall w (fun x => (f x).1) r ∧ LocBall w (fun x => (f x).2) r := by
  constructor
  · intro h
    exact ⟨⟨congrArg Prod.fst h.at_zero, fun j => by
      rw [spot_fst]; exact (tor_prod_exact.mp (h.bound j)).1⟩,
      ⟨congrArg Prod.snd h.at_zero, fun j => by
        rw [spot_snd]; exact (tor_prod_exact.mp (h.bound j)).2⟩⟩
  · rintro ⟨ha, hb⟩
    exact ⟨Prod.ext ha.at_zero hb.at_zero, fun j => by
      rw [tor_prod_exact, ← spot_fst, ← spot_snd]; exact ⟨ha.bound j, hb.bound j⟩⟩

theorem LocBall.prod {g : V n → F} (hf : LocBall w f r) (hg : LocBall w g r) :
    LocBall w (fun x => (f x, g x)) r :=
  loc_prod_exact.mpr ⟨hf, hg⟩

variable {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, NormedSpace ℝ (G i)]

theorem spot_pi (u : V n → (i : ι) → G i) (i : ι) (j : ℤ) :
    spot j (fun x => u x i) = (fun x => spot j u x i) :=
  spot_clm u (ContinuousLinearMap.proj i) j

theorem LocBall.apply {u : V n → (i : ι) → G i} (hu : LocBall w u r) (i : ι) :
    LocBall w (fun x => u x i) r :=
  ⟨congrFun hu.at_zero i, fun j => by rw [spot_pi]; exact (hu.bound j).apply i⟩

theorem loc_pi_exact {u : V n → (i : ι) → G i} :
    LocBall w u r ↔ 0 ≤ r ∧ ∀ i : ι, LocBall w (fun x => u x i) r := by
  refine ⟨fun h => ⟨h.nonneg, h.apply⟩, fun h => ⟨funext fun i => (h.2 i).at_zero, fun j => ?_⟩⟩
  exact tor_pi_exact.mpr ⟨h.1, fun i => by rw [← spot_pi]; exact (h.2 i).bound j⟩

end

/-! ## Embedding and compactness -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : V n → E} {ι : Type*} {l : Filter ι} {u : ι → V n → E}

theorem cd_loc_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r} {f : V n → E}, CdBall k f r → LocBall (sob k) f (C * r) := by
  obtain ⟨C, hC, hb⟩ := look_cd_bound (E := E) (n := n) mask_spotIn k
  refine ⟨(n + 1 : ℝ) ^ k * C + 1, by positivity, fun {r f} hf =>
    ⟨hf.isCd.at_zero, fun j => ?_⟩⟩
  refine (torBall_of_jnorm (tPer_spot j f) (hf.isCd.contDiff_spot
    (WithTop.coe_le_coe.mpr le_top) j) (hb j f r hf)).mono ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hf.nonneg

theorem loc_mem_of_cd (hf : (cdGauge k).mem f) (hs : s ≤ k) :
    (loc (sob s)).mem f :=
  let ⟨_, _, hb⟩ := cd_loc_bound (E := E) (n := n) k
  ((hb hf.choose_spec).of_le hs).mem

theorem LocBall.of_tendsto [l.NeBot] (hs : (n : ℝ) / 2 < s)
    (ht : Tendsto u l (𝓝 f)) (hb : ∀ᶠ i in l, LocBall (sob s) (u i) r) :
    LocBall (sob s) f r :=
  ⟨tendsto_nhds_unique_of_eventuallyEq (tendsto_pi_nhds.mp ht 0)
      tendsto_const_nhds (hb.mono fun _ h => h.at_zero),
    fun j => TorBall.of_tendsto (fits_one_sob hs)
      (((continuous_spot_map j).tendsto _).comp ht) (hb.mono fun _ h => h.bound j)⟩

theorem loc_isClosed (hs : (n : ℝ) / 2 < s) (r : ℝ) :
    IsClosed {f : V n → E | LocBall (sob s) f r} :=
  isClosed_iff_forall_filter.mpr fun _ _ _ hb ht =>
    LocBall.of_tendsto hs (tendsto_id'.mpr ht) (le_principal_iff.mp hb)

theorem tor_tendsto_spot (hs : (n : ℝ) / 2 < s) (hts : t < s)
    (ht : Tendsto u l (𝓝 f)) (hb : ∀ᶠ i in l, LocBall (sob s) (u i) r) (j : ℤ) :
    (torGauge (sob t)).Tendsto (fun i => spot j (u i)) l (spot j f) :=
  tor_tendsto_sob hs hts (((continuous_spot_map j).tendsto _).comp ht)
    (hb.mono fun _ h => h.bound j)

variable [FiniteDimensional ℝ E]

theorem loc_cd_bound (hs : (k : ℝ) + n / 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r} {f : V n → E}, LocBall (sob s) f r → CdBall k f (C * r) := by
  obtain ⟨C, hC, hb⟩ := of_spot_cd_bound (E := E) (n := n) k
  have := jetEmbedC_pos n k s
  refine ⟨C * jetEmbedC n k s + 1, by positivity, fun {r f} hf =>
    (hb f _ hf.at_zero (fun j => (hf.bound j).contDiff hs)
      (fun j => (hf.bound j).jnorm_le hs)).mono ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hf.nonneg

theorem cd_mem_of_loc (hf : (loc (sob s)).mem f) (hs : (k : ℝ) + n / 2 < s) :
    (cdGauge k).mem f :=
  let ⟨_, _, hb⟩ := loc_cd_bound (E := E) hs
  ⟨_, hb hf.choose_spec⟩

theorem LocBall.isCd_of_lt (hf : LocBall (sob s) f r) (hs : (k : ℝ) + n / 2 < s) :
    IsCd k f :=
  (cd_mem_of_loc hf.mem hs).choose_spec.isCd

theorem loc_isCompact (hs : (n : ℝ) / 2 < s) (r : ℝ) :
    IsCompact {f : V n → E | LocBall (sob s) f r} := by
  obtain ⟨C, _, hb⟩ := loc_cd_bound (E := E) (n := n) (k := 0) (s := s) (by simpa using hs)
  exact (isCompact_pi_infinite fun _ => isCompact_closedBall (0 : E) (C * r)).of_isClosed_subset
    (loc_isClosed hs r) fun _ hf x => by simpa using (hb hf).eval x

theorem loc_complete (hs : (n : ℝ) / 2 < s) :
    (loc (E := E) (n := n) (sob s)).Complete :=
  (loc_valid _).complete_of_compact (loc_isCompact hs)

theorem tendsCOn_of_loc [l.NeBot] (hs : (k : ℝ) + n / 2 < s)
    (ht : Tendsto u l (𝓝 f)) (hb : ∀ᶠ i in l, LocBall (sob s) (u i) r) :
    TendsCOn k l u f {0}ᶜ := by
  have hf := LocBall.of_tendsto ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans_lt hs) ht hb
  have h : TendsCOn k l (fun i => putSpots fun j => spot j (u i))
      (putSpots fun j => spot j f) {0}ᶜ := by
    refine tendsCOn_patchSum mask_spotOut.annular
      (mask_spotOut.isCd.of_le (WithTop.coe_le_coe.mpr le_top)) ?_
    intro j x _
    refine TendsCAt.of_tendsto_jnorm_sub ((hf.bound j).contDiff hs).contDiffAt
      ((tendsto_fst.eventually hb).mono fun _ hi => ((hi.bound j).contDiff hs).contDiffAt)
      (Metric.tendsto_nhds.mpr fun ε hε => ?_)
    filter_upwards [tendsto_fst.eventually (tor_tendsto_jnorm_of_pointwise hs
      (((continuous_spot_map j).tendsto _).comp ht)
      (hb.mono fun _ hi => hi.bound j) (half_pos hε))] with z hz
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (jnorm_nonneg ..)]
    exact (hz.2 z.2).trans_lt (half_lt_self hε)
  rw [putSpots_spot hf.at_zero] at h
  exact fun x hx => (h x hx).congr
    ((tendsto_fst.eventually hb).mono fun z hz => congrFun (putSpots_spot hz.at_zero) z.2) .rfl

end

/-! ## Localization -/

variable {η θ : V n → ℝ}

theorem rpd_patchSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin n) (hη : Mask η) {U : ℤ → V n → E} (hU : ∀ j, ContDiff ℝ 1 (U j)) :
    rpd i (patchSum η U) =
      patchSum (rpd i η) U + patchSum (η * rad) (fun j => pd i (U j)) := by
  have hd : IsCd 1 η := hη.isCd.of_le (by simp)
  have ha := hη.annular
  have hr := (hη.rpd i).annular
  have hm := hη.mul_rad.annular
  funext x
  rw [Pi.add_apply]
  by_cases hx : x = 0
  · rw [hx, rpd_at_zero, patchSum_at_zero hr, patchSum_at_zero hm, add_zero]
  obtain ⟨K, hn, hc, h₀⟩ := tile_nhds hx
  obtain ⟨t, ht⟩ := tile_overlaps hc h₀ ha.compact ha.off_zero
  have hx' := mem_of_mem_nhds hn
  have he : patchSum η U =ᶠ[𝓝 x] fun y => ∑ j ∈ t, patch j η (U j) y :=
    (eventually_mem_set.mpr hn).mono fun y hy =>
      patchSum_eq ha U fun j hj => ht j y hy (subset_tsupport _ hj)
  rw [rpd_congr i he, rpd,
    pd_fun_sum (fun j _ => (isCd_patch hd j (hU j)).differentiableAt hx one_ne_zero),
    Finset.smul_sum, patchSum_eq hr _ (fun j hj => ht j x hx' (support_rpd i η hj)),
    patchSum_eq hm _ (fun j hj => ht j x hx' (subset_tsupport _ (left_ne_zero_of_mul hj))),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => congrFun (rpd_patch i hd (hU j) j) x

theorem patchSum_single {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (h : Annular η) (j : ℤ) (v : V n → E) :
    patchSum η (Pi.single j v) = patch j η v := by
  rw [patchSum_of_support_subset h (t := {j}) (fun _ hi =>
    Finset.mem_singleton.mpr (of_not_not fun h => hi (by rw [Pi.single_eq_of_ne h]))),
    Finset.sum_singleton, Pi.single_eq_same]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable [DilationAPI]

theorem cutScale_coarse (hη : Mask η) (s : ℝ) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a}, Portal a η → a ∈ Icc A⁻¹ A →
      ∀ {r} {v : V n → E}, TorBall (sob s) v r → TorBall (sob s) (cutScale a η v) (C * r) := by
  obtain ⟨M, hm⟩ := hη.annular.compact.exists_bound_of_continuous hη.smooth.continuous
  obtain ⟨C, _, hb⟩ := cutScale_bound hη hm s hA
  have hc : ContinuousOn (fun a => M * a ^ (s - n / 2) + C) (Icc A⁻¹ A) :=
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ ha =>
      .inl ((inv_pos.mpr hA).trans_le ha.1).ne')).add continuousOn_const
  obtain ⟨D, hd⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max D 1, by positivity, fun {_} hp ha {_ _} hv =>
    (hb hp ha hv (hv.wmono (sob_mono (sub_le_self _ zero_le_one)))).mono ?_⟩
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right
    ((hd (mem_image_of_mem _ ha)).trans (le_max_left ..)) hv.nonneg

theorem Portal.fixed_coarse {a : ℝ} (hp : Portal a η) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r} {v : V n → E},
      TorBall (sob s) v r → TorBall (sob s) (cutScale a η v) (C * r) := by
  obtain ⟨_, hc, hb⟩ := cutScale_coarse (E := E) hp.mask s
    (show 0 < max a⁻¹ a from lt_max_of_lt_right hp.pos)
  exact ⟨_, hc, hb hp ⟨inv_le_of_inv_le₀ hp.pos (le_max_left ..), le_max_right ..⟩⟩

private theorem look_patchSum_bound (hη : Mask η) (hθ : Mask θ) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r} {v : ℤ → V n → E},
      (∀ j, TorBall (sob s) (v j) r) → ∀ i,
      TorBall (sob s) (look i η (patchSum θ v)) (C * r) := by
  obtain ⟨t, ht⟩ := lookPatch_overlap (E := E) hη.annular hθ.annular
  choose C _ hb using fun j : ℤ =>
    (portal_mul (show (0 : ℝ) < 2 ^ ((0 : ℤ) - j) by positivity) hη hθ).fixed_coarse (E := E) s
  refine ⟨max (∑ j ∈ t, C j) 1, lt_max_of_lt_right zero_lt_one, fun hv i => ?_⟩
  refine TorBall.mono ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (hv 0).nonneg)
  rw [ht, Finset.sum_mul]
  exact TorBall.sum fun j _ => by rw [look_patch]; exact hb j (hv _)

theorem patchSum_loc_bound (hη : Mask η) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r} {v : ℤ → V n → E},
      (∀ j, TorBall (sob s) (v j) r) → LocBall (sob s) (patchSum η v) (C * r) :=
  let ⟨_, hc, hb⟩ := look_patchSum_bound (E := E) mask_spotIn hη s
  ⟨_, hc, fun hv => ⟨patchSum_at_zero hη.annular _, hb hv⟩⟩

theorem look_loc_bound (hη : Mask η) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r} {f : V n → E}, LocBall (sob s) f r → ∀ j,
      TorBall (sob s) (look j η f) (C * r) :=
  let ⟨_, hc, hb⟩ := look_patchSum_bound (E := E) hη mask_spotOut s
  ⟨_, hc, fun hf j => by rw [← putSpots_spot hf.at_zero]; exact hb hf.bound j⟩

theorem patch_loc_bound (hη : Mask η) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r} {v : V n → E}, TorBall (sob s) v r → ∀ j,
      LocBall (sob s) (patch j η v) (C * r) := by
  obtain ⟨_, hc, hb⟩ := patchSum_loc_bound (E := E) hη s
  refine ⟨_, hc, fun hv j => ?_⟩
  rw [← patchSum_single hη.annular]
  refine hb fun i => ?_
  by_cases h : i = j
  · rw [h, Pi.single_eq_same]; exact hv
  · rw [Pi.single_eq_of_ne h]; exact .zero_of_nonneg hv.nonneg

theorem tor_tendsto_look {ι : Type*} {l : Filter ι} {u : ι → V n → E} {f : V n → E}
    (hs : (n : ℝ) / 2 < s) (hts : t < s)
    (ht : Tendsto u l (𝓝 f)) (hb : ∀ᶠ i in l, LocBall (sob s) (u i) r)
    (hη : Mask η) (j : ℤ) :
    (torGauge (sob t)).Tendsto (fun i => look j η (u i)) l (look j η f) :=
  let ⟨_, _, hm⟩ := look_loc_bound (E := E) hη s
  tor_tendsto_sob hs hts (((continuous_look_map j η).tendsto _).comp ht)
    (hb.mono fun _ h => hm h j)

/-! ## Continuous range of scales -/

omit [DilationAPI] in
private theorem split_dilation {a : ℝ} (ha : 0 < a) :
    ∃ j : ℤ, ∃ b ∈ Icc (2 : ℝ)⁻¹ 1, a = b * 2 ^ j := by
  obtain ⟨i, hlo, hhi⟩ := exists_mem_Ioc_zpow ha one_lt_two
  have hp : 0 < (2 : ℝ) ^ (i + 1) := by positivity
  refine ⟨i + 1, a / _, ⟨(le_div_iff₀ hp).mpr ?_, (div_le_one hp).mpr hhi⟩,
    (div_mul_cancel₀ a hp.ne').symm⟩
  rw [zpow_add₀ two_ne_zero, zpow_one, mul_comm ((2 : ℝ) ^ i), inv_mul_cancel_left₀ two_ne_zero]
  exact hlo.le

omit [DilationAPI] in
private theorem Mask.enlarge_scales (h : Mask η) :
    ∃ θ, Mask θ ∧ ∀ b ∈ Icc (2 : ℝ)⁻¹ 1, ∀ x ∈ tsupport η, θ (b • x) = 1 := by
  let K := (fun p => p.1 • p.2) '' (Icc (2 : ℝ)⁻¹ 1 ×ˢ tsupport η)
  have hc : IsCompact K :=
    (isCompact_Icc.prod h.annular.compact).image (continuous_fst.smul continuous_snd)
  have hs : K ⊆ {x | x ≠ 0 ∧ ‖x‖ < 1 / 4} := by
    rintro _ ⟨⟨b, x⟩, ⟨hb, hx⟩, rfl⟩
    have hp := h.portal (lt_of_lt_of_le (by norm_num) hb.1) hb.2
    exact ⟨smul_ne_zero hp.pos.ne' (h.region hx).1, hp.small hx⟩
  obtain ⟨_, hθ, he, _⟩ := exists_mask hc hs
  exact ⟨_, hθ, fun b hb x hx => subset_of_mem_nhdsSet he ⟨(b, x), ⟨hb, hx⟩, rfl⟩⟩

theorem dilate_loc_bound (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r} {f : V n → E}, LocBall (sob s) f r → ∀ {a : ℝ}, 0 < a →
      LocBall (sob s) (fun x => f (a • x)) (C * r) := by
  obtain ⟨θ, hθ, h1⟩ := (mask_spotIn (n := n)).enlarge_scales
  obtain ⟨A, hA, hu⟩ := look_loc_bound (E := E) hθ s
  obtain ⟨B, hB, hv⟩ := cutScale_coarse (E := E) (n := n) mask_spotIn s zero_lt_two
  refine ⟨_, mul_pos hB hA, fun {r f} hf {a} ha =>
    ⟨by rw [smul_zero, hf.at_zero], fun i => ?_⟩⟩
  obtain ⟨j, b, hb, rfl⟩ := split_dilation ha
  have hp := (mask_spotIn (n := n)).portal (lt_of_lt_of_le (by norm_num) hb.1) hb.2
  have he : spot i (fun x => f ((b * 2 ^ j) • x)) = cutScale b spotIn (look (j + i) θ f) := by
    funext y
    rw [spot, look_apply, cutScale_apply]
    by_cases hy : spotIn (wrap y) = 0
    · rw [hy, zero_smul, zero_smul]
    have hs := subset_tsupport _ hy
    rw [look_eq _ _ _ ((hp.small hs).trans (by norm_num)), h1 _ hb _ hs, one_smul,
      dy, dy, smul_smul, smul_smul, mul_comm ((2 : ℝ) ^ (j + i)),
      zpow_add₀ two_ne_zero, mul_assoc]
  rw [he, mul_assoc]
  exact hv hp ⟨hb.1, hb.2.trans one_le_two⟩ (hu hf _)

/-! ## Radially weighted derivatives -/

omit [DilationAPI] in
theorem Mask.div_rad (h : Mask η) : Mask (η / rad) := by
  rw [div_eq_mul_inv]
  exact h.mul_off fun _ hx => (contDiffAt_rad hx).inv (rad_eq_zero.not.mpr hx)

private theorem look_pdMask_bound (hη : Mask η) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r} {f : V n → E}, LocBall (sob s) f r → ∀ i j,
      TorBall (sob s) (look j (pd i η) f) (C * r) := by
  choose C hC hb using fun i => look_loc_bound (E := E) (hη.pd i) s
  exact ⟨_, Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hC i).le), fun hf i j =>
    (hb i hf j).mono (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun k _ => (hC k).le) (Finset.mem_univ i)) hf.nonneg)⟩

theorem rpd_loc_bound (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r} {f : V n → E}, IsCd 1 f → LocBall (sob s) f r → ∀ i,
      LocBall (sob (s - 1)) (rpd i f) (C * r) := by
  have hη := (mask_spotIn (n := n)).mul_rad
  obtain ⟨A, hA, ha⟩ := look_loc_bound (E := E) hη s
  obtain ⟨B, hB, hb⟩ := look_pdMask_bound (E := E) hη (s - 1)
  refine ⟨A + B, by positivity, fun hc hf i => ⟨rpd_at_zero .., fun j => ?_⟩⟩
  rw [spot, look_rpd i mask_spotIn hc, add_mul]
  exact ((ha hf j).pd_lower (contDiff_look hη (by simp) j hc) i).sub
    (hb (hf.of_le (sub_le_self _ zero_le_one)) i j)

theorem of_rpd_bound (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r} {f : V n → E}, IsCd 1 f → LocBall (sob s) f r →
      (∀ i, LocBall (sob s) (rpd i f) r) → LocBall (sob (s + 1)) f (C * r) := by
  have hη := mask_spotIn (n := n)
  obtain ⟨A, _, ha⟩ := look_pdMask_bound (E := E) hη s
  obtain ⟨B, _, hb⟩ := look_loc_bound (E := E) hη.div_rad s
  refine ⟨(n + 1 : ℝ) * max 1 (A + B), by positivity, fun hc hf hp =>
    ⟨hf.at_zero, fun j => ?_⟩⟩
  rw [mul_assoc]
  refine ((hf.bound j).mono (le_mul_of_one_le_left hf.nonneg
    (le_max_left ..))).pd_higher (hc.contDiff_spot (by simp) j) fun i => ?_
  refine TorBall.mono ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hf.nonneg)
  rw [spot, pd_look i hη hc, add_mul]
  exact (ha hf i j).add (hb (hp i) j)

end

/-! ## A basic smoothing operator -/

noncomputable section

private def trimDiag (B : ℝ) : Arr (Λ n) :=
  {i | brk (freq i) < B}.indicator 1

private theorem trimDiag_finite (B : ℝ) : FinSupp (trimDiag (n := n) B) := by
  apply (freqBall n B).finite_toSet.subset
  exact (support_indicator_subset ..).trans fun _ hi =>
    mem_freqBall.mpr ((norm_le_brk _).trans hi.le)

private theorem flip_trimDiag (B : ℝ) :
    flipConj (trimDiag (n := n) B) = trimDiag B := by
  funext i
  simp [trimDiag, flipConj_apply, indicator, brk_neg]

variable [FiniteDimensional ℝ E]

private def trimTor (B : ℝ) : (V n → E) →ₗ[ℝ] V n → E :=
  Physical.lift (diagOp (trimDiag B))

/-- Smooth by retaining frequencies with bracket less than `B` in each spot. -/
def trimLoc (B : ℝ) : (V n → E) →ₗ[ℝ] V n → E :=
  putSpots ∘ₗ LinearMap.pi (fun j => trimTor B ∘ₗ spot j)

private theorem trimLoc_def (B : ℝ) (f : V n → E) :
    trimLoc B f = putSpots (fun j => trimTor B (spot j f)) := rfl

theorem recenter_trimLoc (B : ℝ) (f : V n → E) (j : ℤ) :
    recenter j (trimLoc B f) = trimLoc B (recenter j f) := by
  simp only [trimLoc_def, recenter_putSpots, spot_recenter]

theorem trimLoc_clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (B : ℝ) (f : V n → E) (L : E →L[ℝ] F) :
    trimLoc B (fun x => L (f x)) = fun x => L (trimLoc B f x) := by
  rw [trimLoc_def, trimLoc_def]
  exact (congrArg putSpots (funext fun j => by
    rw [spot_clm]; exact (Physical.lift_natural_any _ L _).symm)).trans
    (patchSum_map _ _ L.toLinearMap)

theorem isCd_trimLoc (B : ℝ) (f : V n → E) : IsCd ∞ (trimLoc B f) := by
  rw [trimLoc_def]
  exact isCd_putSpots le_rfl fun j =>
    smooth_lift_diag_finite (trimDiag_finite B) (flip_trimDiag B) _

private theorem trimSends (B : ℝ) (v : V n → E) :
    Physical.Sends (diagOp (trimDiag B)) v (trimTor B v) :=
  sends_diag_finite (trimDiag_finite B) (flip_trimDiag B) v

variable {B : ℝ} {v : V n → E}

/-- Projection cost without constant loss (on the torus). -/
private theorem trimTor_increase (hv : TorBall (sob s) v r) (hs : s ≤ t) (hB : 0 < B) :
    TorBall (sob t) (trimTor B v) (B ^ (t - s) * r) := by
  apply (trimSends B v).torBall hv
  have hp := Real.rpow_nonneg hB.le (t - s)
  refine bd_diagOp hp fun i => ?_
  by_cases h : i ∈ {j | brk (freq j) < B}
  · rw [trimDiag, indicator_of_mem h, Pi.one_apply, norm_one, mul_one,
      ← div_le_iff₀ ((sob _).pos _), ← Wt.div_apply, ← sob_sub, sob_apply]
    exact Real.rpow_le_rpow (brk_nonneg _) h.le (sub_nonneg.mpr hs)
  · rw [trimDiag, indicator_of_notMem h, norm_zero, mul_zero]
    exact mul_nonneg hp ((sob _).nonneg _)

private theorem trimTor_diff (hv : TorBall (sob s) v r) (ht : t ≤ s) (hB : 0 < B) :
    TorBall (sob t) (v - trimTor B v) (B ^ (t - s) * r) := by
  apply ((Physical.sends_id hv.per hv.continuous).sub (trimSends B v)).torBall hv
  have hp := Real.rpow_nonneg hB.le (t - s)
  have he : diagOp (1 : Arr (Λ n)) = LinearMap.id := by
    ext x i
    simp [diagOp_apply]
  rw [← he, ← map_sub]
  refine bd_diagOp hp fun i => ?_
  rw [Pi.sub_apply]
  by_cases h : i ∈ {j | brk (freq j) < B}
  · rw [trimDiag, indicator_of_mem h, sub_self, norm_zero, mul_zero]
    exact mul_nonneg hp ((sob _).nonneg _)
  · rw [trimDiag, indicator_of_notMem h, sub_zero, Pi.one_apply, norm_one, mul_one,
      ← div_le_iff₀ ((sob _).pos _), ← Wt.div_apply, ← sob_sub, sob_apply]
    exact Real.rpow_le_rpow_of_nonpos hB (not_lt.mp h) (sub_nonpos.mpr ht)

theorem trimLoc_bound [DilationAPI] (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B}, 0 < B → ∀ {s r} {f : V n → E}, LocBall (sob s) f r →
      (s ≤ t → LocBall (sob t) (trimLoc B f) (C * (B ^ (t - s) * r))) ∧
      (t ≤ s → LocBall (sob t) (f - trimLoc B f) (C * (B ^ (t - s) * r))) := by
  obtain ⟨_, hc, h⟩ := patchSum_loc_bound (E := E) (n := n) mask_spotOut t
  refine ⟨_, hc, fun {B} hB {s r f} hf => ?_⟩
  rw [trimLoc_def]
  constructor
  · exact fun hs => h (fun j => trimTor_increase (hf.bound j) hs hB)
  · intro ht
    nth_rw 1 [← putSpots_spot hf.at_zero]
    rw [← map_sub]
    exact h (fun j => trimTor_diff (hf.bound j) ht hB)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl
