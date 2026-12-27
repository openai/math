module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Trace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.ChargeLSC
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Local lower semicontinuity of CAT Dirichlet energy

Directional squared speed mass is approximated by finite translations (step r).
The finite version over compact K is at most speed mass over the r-thickening:
halve step, triangle inequality, and iterate. For fixed r, finite translations
see local uniform convergence.
-/



noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set _root_.Filter Filter Topology Metric
open MeasureTheory CAT
open scoped NNReal ENNReal Real


namespace DirLSC
variable {M : Type*} [MetricSpace M]
  {f : ℂ → M} {K L : Set ℂ} {v : ℂ} {r : ℝ}

def q (f : ℂ → M) (v : ℂ) (r : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((dist (f (z+r • v)) (f z) / r)^2)

def B (f : ℂ → M) (K : Set ℂ) (v : ℂ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in K, q f v r z

def D (f : ℂ → M) (K : Set ℂ) (v : ℂ) : ℝ≥0∞ :=
  ∫⁻ z in K, ENNReal.ofReal (speed f z v ^ 2)

lemma shift (z : ℂ) (hv : ‖v‖ = 1) (hr : 0 < r) : dist (z+r • v) z = r := by
  simp [dist_eq_norm,hv,abs_of_pos hr]

def short (f : ℂ → M) (v : ℂ) (r a : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((max 0 (dist (f (z+r • v)) (f z) / r - a))^2)

lemma continuous_short {a : ℝ} (hf : ContinuousOn f L) (h : K ⊆ L)
    (h' : MapsTo (· + r • v) K L) :
    ContinuousOn (short f v r a) K :=
  ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.sup
    ((((continuous_dist.comp_continuousOn
      ((hf.comp (continuousOn_id.add continuousOn_const) h').prodMk (hf.mono h)))).div_const r).sub
        continuousOn_const) |>.pow 2)

lemma short_zero (hr : 0 < r) (f : ℂ → M) (v : ℂ) :
    short f v r 0 = q f v r := by
  ext z; rw [short, sub_zero, max_eq_right (by positivity), q]

lemma tends_short (hK : IsCompact K) (hf : ∀ z ∈ K, LipAt f z) (hv : ‖v‖ = 1)
    {a : ℝ → ℝ} (ha : Tendsto a (𝓝[>] 0) (𝓝 0)) (h0 : ∀ r, 0 < r → 0 ≤ a r) :
    Tendsto (fun r ↦ ∫⁻ z in K, short f v r (a r) z) (𝓝[>] 0) (𝓝 (D f K v)) := by
  obtain ⟨δ,hδ,hl⟩ := hK.exists_cthickening_subset_open isOpen_lipAt (fun x hx ↦ hf x hx)
  obtain ⟨C,hC⟩ := lipschitz_compact hK.cthickening (fun x hx ↦ hl hx)
  have hk : K ⊆ cthickening δ K := self_subset_cthickening ..
  have hkr r (hr : r ∈ Ioc 0 δ) : MapsTo (· + r • v) K (cthickening δ K) :=
    fun z hz ↦ mem_cthickening_of_dist_le _ _ _ _ hz ((shift z hv hr.1).le.trans hr.2)
  refine tendsto_lintegral_filter_of_dominated_convergence' (fun _ ↦ ENNReal.ofReal ((C:ℝ)^2)) ?_ ?_ ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT hδ] with r hr
    exact (continuous_short hC.continuousOn hk (hkr r hr)).aemeasurable hK.measurableSet
  · filter_upwards [Ioc_mem_nhdsGT hδ] with r hr
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_left ..)
      (max_le C.coe_nonneg ((sub_le_self _ (h0 _ hr.1)).trans ((div_le_iff₀ hr.1).mpr ?_))) _)
    have h := hC.dist_le_mul _ (hkr _ hr hz) _ (hk hz)
    rwa [shift z hv hr.1] at h
  · rw [setLIntegral_const]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top).ne
  · filter_upwards [ae_hasSpeed_of_lip hf] with z hz
    have h := ENNReal.tendsto_ofReal (((tendsto_const_nhds (x:=(0:ℝ))).max ((hz.tendsto_speed v).sub ha)).pow 2)
    rwa [sub_zero,max_eq_right (hz.nonneg v)] at h

private lemma half_aux (a b c : M) (hr : 0 < r) :
    2 * ENNReal.ofReal ((dist c a / r)^2) ≤
      ENNReal.ofReal ((dist b a / (r/2))^2) + ENNReal.ofReal ((dist c b / (r/2))^2) := by
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  have h : 2 * (dist c a / r)^2 ≤ (dist b a / (r/2))^2 + (dist c b / (r/2))^2 := by
    have hs := pow_le_pow_left₀ dist_nonneg (dist_triangle c b a) 2
    field_simp
    nlinarith [sq_nonneg (dist c b - dist b a)]
  simpa [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)] using ENNReal.ofReal_le_ofReal h

lemma shrink (hv : ‖v‖ = 1) (hf : ContinuousOn f L) (hK : IsCompact K) (hr : 0 < r)
    (h : ∀ z ∈ K, closedBall z r ⊆ L) (n : ℕ) :
    B f K v r ≤ B f L v (r / 2^n) := by
  have hkl : K ⊆ L := fun z hz ↦ h z hz (mem_closedBall_self hr.le)
  induction n generalizing K r with
  | zero =>
    rw [pow_zero,div_one]
    exact lintegral_mono' (Measure.restrict_mono hkl le_rfl) le_rfl
  | succ n ih =>
    let g z := z + (r/2) • v

    have hr' := half_pos hr
    have hgk : IsCompact (g '' K) := hK.image (continuous_id.add continuous_const)
    have hg : MapsTo g K L := fun z hz ↦ h z hz ((shift z hv hr').le.trans (half_le_self hr.le))
    have hmp : MeasurePreserving g (volume.restrict K) (volume.restrict (g '' K)) := by
      have hm : MeasurePreserving g := measurePreserving_add_right ..
      have hm' := hm.restrict_preimage hgk.measurableSet
      rwa [preimage_image_eq _ (add_left_injective _)] at hm'
    have H : 2 * B f K v r ≤ B f K v (r/2) + B f (g '' K) v (r/2) := by
      have hc : ContinuousOn (q f v (r/2)) K := (short_zero hr' f v) ▸ continuous_short hf hkl hg
      unfold B
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.addRight _).measurableEmbedding,
        ← lintegral_add_left' (hc.aemeasurable hK.measurableSet), ← lintegral_const_mul' _ _ (by simp)]
      refine lintegral_mono fun z ↦ ?_
      unfold q
      rw [show g z + (r/2) • v = z + r • v by unfold g; rw [add_assoc,← add_smul,add_halves]]
      exact half_aux _ (f (g z)) _ hr
    rw [pow_succ',← div_div]
    refine (ENNReal.mul_le_mul_iff_right (a:=2) (by simp) (by simp)).mp (H.trans ?_)
    rw [two_mul]
    refine add_le_add (ih hK hr' (fun z hz ↦ (closedBall_subset_closedBall (half_le_self hr.le)).trans (h z hz)) hkl)
      (ih hgk hr' ?_ (image_subset_iff.mpr hg))

    rintro _ ⟨z,hz,rfl⟩ y hy
    exact h z hz ((dist_triangle y (g z) z).trans
      ((add_le_add (mem_closedBall.mp hy) (shift z hv hr').le).trans_eq (add_halves _)))

lemma B_le (hv : ‖v‖ = 1) (hL : IsCompact L) (hf : ∀ z ∈ L, LipAt f z)
    (hK : IsCompact K) (hr : 0 < r) (h : ∀ z ∈ K, closedBall z r ⊆ L) :
    B f K v r ≤ D f L v := by
  have ht : Tendsto (B f L v) (𝓝[>] 0) (𝓝 (D f L v)) := by
    refine (tends_short hL hf hv tendsto_const_nhds (fun _ _ ↦ le_rfl)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [B, short_zero ht]
  have hn : Tendsto (fun n : ℕ ↦ r / 2^n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)),
      .of_forall fun n ↦ show 0 < r / 2^n from by positivity⟩

  have hc : ContinuousOn f L := fun z hz ↦ (hf z hz).continuousAt.continuousWithinAt
  exact ge_of_tendsto (ht.comp hn) (.of_forall (shrink hv hc hK hr h))

variable {ι : Type*} {l : Filter ι} {F : ι → ℂ → M}

lemma D_lsc (hv : ‖v‖ = 1) (hL : IsCompact L) (hK : IsCompact K) (h : K ⊆ interior L)
    (hf : ∀ z ∈ L, LipAt f z) (hF : ∀ᶠ i in l, ∀ z ∈ L, LipAt (F i) z)
    (hc : TendstoUniformlyOn F f l L) :
    D f K v ≤ liminf (fun i ↦ D (F i) L v) l := by
  obtain ⟨δ,hδ,hδ'⟩ := hK.exists_cthickening_subset_open isOpen_interior h
  have hkl := h.trans interior_subset
  refine le_of_tendsto (tends_short hK (fun z hz ↦ hf z (hkl hz)) hv
    (tendsto_id.mono_right nhdsWithin_le_nhds) (fun _ h ↦ h.le)) ?_
  filter_upwards [Ioc_mem_nhdsGT hδ] with r hr
  have hr' z (hz : z ∈ K) : closedBall z r ⊆ L := fun y hy ↦ interior_subset (hδ'
    (mem_cthickening_of_dist_le _ z _ _ hz ((mem_closedBall.mp hy).trans hr.2)))
  refine le_liminf_of_le (h:= ?_)
  have hr0 := hr.1
  filter_upwards [hF, Metric.tendstoUniformlyOn_iff.mp hc (r^2/2) (by positivity)] with i hi hi'
  refine le_trans ?_ (B_le hv hL hi hK hr0 hr')
  refine lintegral_mono_ae ((ae_restrict_mem hK.measurableSet).mono fun z hz ↦ ?_)
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_left ..) (max_le (by positivity) ?_) _)
  simp only [id_eq]
  rw [sub_le_iff_le_add, div_le_iff₀ hr0, add_mul, div_mul_cancel₀ _ hr0.ne']
  have hz' := hr' z hz ((shift z hv hr0).le)
  linarith only [dist_triangle (f (z+r • v)) (F i (z+r • v)) (f z),
    dist_triangle (F i (z+r • v)) (F i z) (f z),dist_comm (f z) (F i z),
    hi' z (hkl hz),hi' _ hz']

variable [CAT0 M]
open Complex (I)

lemma mass_D (hK : MeasurableSet K) (hf : ∀ z ∈ K, LipAt f z) :
    2 * (dir M).mass f K = D f K 1 + D f K I := by
  rw [dir_mass hK hf, ← lintegral_const_mul' _ _ (by simp), D, D, ← lintegral_add_left'
    (((aemeasurable_speed hf 1).pow_const 2).ennreal_ofReal)]
  refine lintegral_congr_ae ((ae_hasSpeed_of_lip hf).mono fun z hz ↦ ?_)
  dsimp only
  rw [hz.trace, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), mul_div_cancel₀ _ (by norm_num)]


lemma mass_lsc {u : Set ℂ} (hu : IsOpen u) (hK : IsCompact K) (h : K ⊆ u)
    (hf : ∀ z ∈ u, LipAt f z) (hF : ∀ᶠ i in l, ∀ z ∈ u, LipAt (F i) z)
    (hc : TendstoLocallyUniformlyOn F f l u) :
    (dir M).mass f K ≤ liminf (fun i ↦ (dir M).mass (F i) u) l := by
  obtain ⟨L,hL,hkl,hlu⟩ := exists_compact_between hK hu h
  have hD v (hv : ‖v‖ = 1) := D_lsc hv hL hK hkl
    (fun z hz ↦ hf z (hlu hz)) (hF.mono fun i hi z hz ↦ hi z (hlu hz))
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hL).mp (hc.mono hlu))
  have H := (add_le_add (hD 1 (by simp)) (hD I (by simp))).trans (liminf_add_ge _ _)
  rw [← mass_D hK.measurableSet (fun z hz ↦ hf z (h hz))] at H
  have e {a b : ℝ≥0∞} : 2 * a < 2 * b ↔ a < b := ENNReal.mul_lt_mul_iff_right (by simp) (by simp)
  refine (le_liminf_iff).mpr fun a ha ↦ ?_
  filter_upwards [eventually_lt_of_lt_liminf ((e.mpr ha).trans_le H),hF] with i hi hi'
  rw [← mass_D hL.measurableSet (fun z hz ↦ hi' z (hlu hz))] at hi
  exact (e.mp hi).trans_le (measure_mono hlu)

variable {X : Type} [TopologicalSpace X] [Surface X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [T2Space X]

public lemma dir_lsc {F : ι → X → M} {f : X → M} {u : Set X}
    (hu : IsOpen u) (hf : ∀ x ∈ u, NiceAt f x)
    (hF : ∀ᶠ i in l, ∀ x ∈ u, NiceAt (F i) x)
    (hc : TendstoLocallyUniformlyOn F f l u) :
    (dir M).mass f u ≤ liminf (fun i ↦ (dir M).mass (F i) u) l := by
  let := Surface.locallyCompact X
  refine measure_lsc_local hu fun x _ ↦ ?_
  obtain ⟨c,hx⟩ := exists_chart x
  refine ⟨_,c.target_mem_nhds hx,fun K w hK hw hkw hwu hwc ↦ ?_⟩
  let t := c.symm '' w
  have ht : IsOpen t := c.symm.isOpen_image hw hwc
  have htc : t ⊆ c.source := image_subset_iff.mpr (fun _ hy ↦ c.map_target (hwc hy))
  have e : c '' t = w := by
    rw [show t = c.symm '' w from rfl,image_image]
    exact (image_congr (g:=id) (fun _ hy ↦ c.right_inv (hwc hy))).trans (image_id _)
  have hm : MapsTo c t u := mapsTo_iff_image_subset.mpr (e.subset.trans hwu)
  have hk : IsCompact (c.symm '' K) := hK.image_of_continuousOn
    (c.symm.continuousOn.mono (hkw.trans hwc))
  have ek : c '' (c.symm '' K) = K := by
    rw [image_image]
    exact (image_congr (g:=id) (fun _ hy ↦ c.right_inv (hwc (hkw hy)))).trans (image_id _)
  have hk' : c.symm '' K ⊆ t := image_mono hkw
  rw [← ek,(dir M).patch c f hk.measurableSet (hk'.trans htc),← e]
  simp_rw [(dir M).patch c _ ht.measurableSet htc]
  exact mass_lsc ht hk hk'
    (fun z hz ↦ (niceAt_chart c (htc hz)).mp (hf _ (hm hz)))
    (hF.mono fun _ hi z hz ↦ (niceAt_chart c (htc hz)).mp (hi _ (hm hz)))
    (hc.comp c hm (c.continuousOn.mono htc))

end DirLSC
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
