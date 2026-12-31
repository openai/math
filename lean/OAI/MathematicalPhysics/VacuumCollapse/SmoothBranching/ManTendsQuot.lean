module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stability of smooth division

When a regular quotient is taken near a point of simple vanishing of
the denominator, convergence of jets of the quotient can be shown by
integrating on segments. In some of our applications the hypotheses
only control the jets on a sheet, not a fixed neighborhood; in particular
one must choose suitable segments which stay there.

* `TendsJet.setIntegral`: convergence of joint jets along a compact fiber
  gives jet convergence of integrals.
* `TendsJet.quot`: quotient convergence with a difference representation
  of the numerator; allows the user to choose the segments.
* `TendsCAt.quot`: convergence in a neighborhood using a section, with
  varying numerator and denominator.
* `Division.jnorm_quot_of_section`: quantitative division estimate.
* `Division.jnorm_quot_zero`: vanishing jets give vanishing jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions

open MeasureTheory _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology FastInstances FastInstances.Normed

universe u
variable {ι : Type*} {l : Filter ι} {n : ℕ}
  {E F : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : ι → E} {x₀ : E}

/-! ## Compact-fiber integral -/

section Integral

variable {Y : Type*} [MeasurableSpace Y]

private theorem tendsto_integral [TopologicalSpace Y] [T2Space Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} [IsFiniteMeasureOnCompacts μ] {K : Set Y}
    {f : ι → Y → F} {f₀ : Y → F}
    (hK : IsCompact K) (hc : ∀ᶠ i in l, ContinuousOn (f i) K)
    (hc₀ : ContinuousOn f₀ K)
    (ht : ∀ y ∈ K, Tendsto (fun p => f p.1 p.2) (l ×ˢ 𝓝[K] y) (𝓝 (f₀ y))) :
    Tendsto (fun i => ∫ y in K, f i y ∂μ) l (𝓝 (∫ y in K, f₀ y ∂μ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * μ.real K < ε :=
    (eventually_mem_nhdsWithin.and
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
        ((continuousAt_id (x := (0 : ℝ))).mul continuousAt_const) (gt_mem_nhds (by simpa using hε)))).exists
  have hu : ∀ᶠ i in l, ∀ y ∈ K, ‖f i y - f₀ y‖ ≤ δ := by
    refine hK.eventually_forall_within fun y hy => ?_
    exact ((ht y hy).sub ((hc₀ y hy).tendsto.comp tendsto_snd)).norm
      (ge_mem_nhds (by simpa using hδ))
  filter_upwards [hu, hc] with i hi hc
  rw [dist_eq_norm, ← integral_sub (hc.integrableOn_compact hK) (hc₀.integrableOn_compact hK)]
  exact lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top hi) hδ'

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [MeasurableSpace Y] in
private lemma partial_jet {y : ι → Y} {y₀ : Y} {f : ι → E × Y → F} {f₀ : E × Y → F}
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (hf : TendsJet n l f (fun i => (x i, y i)) f₀ (x₀, y₀)) :
    TendsJet n l (fun i z => f i (z, y i)) x (fun z => f₀ (z, y₀)) x₀ :=
  ((TendsJet.id hx).prodMk (.const hy)).andThen hf

/-- Stability of jets of a compact integral. -/
public theorem TendsJet.setIntegral [OpensMeasurableSpace Y] {μ : Measure Y}
    [IsFiniteMeasureOnCompacts μ] {K : Set Y} {f : ι → E × Y → F} {f₀ : E × Y → F}
    (hK : IsCompact K) (hx : Tendsto x l (𝓝 x₀))
    (h : ∀ y ∈ K, TendsJet n (l ×ˢ 𝓝[K] y)
      (fun p => f p.1) (fun p => (x p.1, p.2)) f₀ (x₀, y)) :
    TendsJet n l (fun i z => ∫ y in K, f i (z, y) ∂μ) x
      (fun z => ∫ y in K, f₀ (z, y) ∂μ) x₀ := by
  have hc₀ y hy := (h y hy).cd
  have hc : ∀ᶠ i in l, ∀ y ∈ K, ContDiffAt ℝ n (f i) (x i, y) :=
    hK.eventually_forall_within fun y hy => (h y hy).eventually_cd
  refine ⟨contDiffAt_setIntegral_compact hK hc₀ (by simp), hc.mono fun i hi =>
    contDiffAt_setIntegral_compact hK hi (by simp), fun k hk => ?_⟩
  have aux {g : E × Y → F} {z} (hg : ∀ y ∈ K, ContDiffAt ℝ n g (z, y)) :
      ContinuousOn (fun y => iteratedFDeriv ℝ k (fun w => g (w, y)) z) K ∧
      (∫ y in K, iteratedFDeriv ℝ k (fun w => g (w, y)) z ∂μ) =
        iteratedFDeriv ℝ k (fun w => ∫ y in K, g (w, y) ∂μ) z := by
    refine ⟨fun y hy => ContinuousAt.continuousWithinAt ?_, (iteratedFDeriv_setIntegral_compact hK
      (fun y hy => (hg y hy).of_le (Nat.cast_le.mpr hk))).symm⟩
    exact (partial_jet tendsto_const_nhds tendsto_id
      ((hg y hy).tendsJet (tendsto_const_nhds.prodMk_nhds tendsto_id))).iter k hk
  rw [← (aux hc₀).2]
  refine (tendsto_integral hK (hc.mono fun i hi => (aux hi).1) (aux hc₀).1 (fun y hy => ?_)).congr'
    (hc.mono fun i hi => (aux hi).2)
  exact (partial_jet (hx.comp tendsto_fst) (tendsto_snd.mono_right nhdsWithin_le_nhds)
    (h y hy)).iter k hk

end Integral

/-! ## Division in integral form -/

namespace Division

variable {f : E → ℝ} {g : E → F} {G : E × ℝ → F}

private def kernel (f : E → ℝ) (G : E × ℝ → F) (p : E × ℝ) : F :=
  fderiv ℝ G (p.1, p.2 * f p.1) (0, 1)

private lemma quot_integral [CompleteSpace F] (hf : DifferentiableAt ℝ f x₀)
    (hn : fderiv ℝ f x₀ ≠ 0)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 G (x₀, t * f x₀))
    (he : ∀ᶠ y in 𝓝 x₀, g y = G (y, f y) - G (y, 0)) :
    quot f g x₀ = ∫ t in Icc (0 : ℝ) 1, kernel f G (x₀, t) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hz : f x₀ = 0
  · simp only [kernel, hz, mul_zero, intervalIntegral.integral_const, sub_zero, one_smul]
    have d := ((hG 0 (left_mem_Icc.mpr zero_le_one)).differentiableAt one_ne_zero).hasFDerivAt
    rw [zero_mul] at d
    have d' : HasFDerivAt G (fderiv ℝ G (x₀, 0)) (x₀, f x₀) := hz.symm ▸ d
    have a := d'.comp x₀ (f := fun y => (y, f y)) ((hasFDerivAt_id _).prodMk hf.hasFDerivAt)
    have b := d.comp x₀ (f := fun y => (y, 0)) ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
    refine quot_eq hz hn fun v => ?_
    rw [((a.sub b).congr_of_eventuallyEq he).fderiv]
    change (fderiv ℝ G _ (v, fderiv ℝ f x₀ v) - fderiv ℝ G _ (v, 0)) = _
    rw [← map_sub, ← map_smul]
    congr 1
    ext <;> simp
  rw [quot, ite_eq_right hz, inv_smul_eq_iff₀ hz, he.self_of_nhds, ← intervalIntegral.integral_smul]
  let u (t : ℝ) := (x₀, t * f x₀)
  have du t : HasDerivAt u (f x₀ • (0, 1)) t := by
    let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (f x₀)
    have h := ((hasFDerivAt_const x₀ t).prodMk L.hasFDerivAt).hasDerivAt
    change HasDerivAt u (0, (1 : ℝ) • f x₀) t at h
    simpa using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G ∘ u)]
  · simp [u]
  · intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simpa only [map_smul, kernel] using
      ((hG t ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (du t)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => (continuousAt_const.smul ((((hG t ht).continuousAt_fderiv one_ne_zero).comp (f := u)
      (du t).continuousAt).clm_apply continuousAt_const)).continuousWithinAt

private lemma eventually_integral [CompleteSpace F] (hf : ContDiffAt ℝ 1 f x₀)
    (hn : fderiv ℝ f x₀ ≠ 0)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 G (x₀, t * f x₀))
    (he : ∀ᶠ y in 𝓝 x₀, g y = G (y, f y) - G (y, 0)) :
    (fun y => ∫ t in Icc (0 : ℝ) 1, kernel f G (y, t)) =ᶠ[𝓝 x₀] quot f g := by
  have hc : ∀ᶠ y in 𝓝 x₀, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 G (y, t * f y) := by
    refine isCompact_Icc.eventually_all fun t ht => ?_
    exact (tendsto_fst.prodMk_nhds (tendsto_snd.mul (hf.continuousAt.tendsto.comp tendsto_fst))).eventually
      ((hG t ht).eventually (by simp))
  filter_upwards [hf.eventually (by simp), (hf.continuousAt_fderiv one_ne_zero).eventually_ne hn,
    hc, he.eventually_nhds] with y hf hn hG he
  exact (quot_integral (hf.differentiableAt one_ne_zero) hn hG he).symm

end Division

open Division

/-! ## Qualitative stability -/

section

variable [CompleteSpace F] {f : ι → E → ℝ} {f₀ : E → ℝ}
  {g : ι → E → F} {g₀ : E → F} {G : ι → E × ℝ → F} {G₀ : E × ℝ → F}

/-- Division stability from a difference representation of the numerator.
The only `G` jets we have to control have base points along the segments
`{x} × [0, f x]` (for varying `x` tending to `x₀`). -/
public theorem TendsJet.quot (hf : TendsJet (n + 1) l f x f₀ x₀)
    (hx : Tendsto x l (𝓝 x₀)) (hn : fderiv ℝ f₀ x₀ ≠ 0)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, TendsJet (n + 1) (l ×ˢ 𝓝[Icc (0 : ℝ) 1] t)
      (fun p => G p.1) (fun p => (x p.1, p.2 * f p.1 (x p.1))) G₀ (x₀, t * f₀ x₀))
    (he : ∀ᶠ i in l, ∀ᶠ y in 𝓝 (x i), g i y = G i (y, f i y) - G i (y, 0))
    (he₀ : ∀ᶠ y in 𝓝 x₀, g₀ y = G₀ (y, f₀ y) - G₀ (y, 0)) :
    TendsJet n l (fun i => quot (f i) (g i)) x (quot f₀ g₀) x₀ := by
  have h {t} (ht : t ∈ Icc (0 : ℝ) 1) : TendsJet n (l ×ˢ 𝓝[Icc (0 : ℝ) 1] t)
      (fun p => kernel (f p.1) (G p.1)) (fun p => (x p.1, p.2)) (kernel f₀ G₀) (x₀, t) := by
    have hp := TendsJet.id (n := n) (l := l ×ˢ 𝓝[Icc (0 : ℝ) 1] t) ((hx.comp tendsto_fst).prodMk_nhds
      (tendsto_snd.mono_right nhdsWithin_le_nhds))
    have ha := hp.fst.prodMk
      (hp.snd.mul (hp.fst.andThen ((hf.of_le (Nat.le_succ _)).reindex tendsto_fst)))
    exact (ha.andThen ((hG t ht).fderiv_right le_rfl)).clm_apply .fixed
  have h1 : 1 ≤ ((n + 1 : ℕ) : ℕ∞ω) := by simp
  refine (TendsJet.setIntegral (μ := volume) (f := fun i => kernel (f i) (G i))
    isCompact_Icc hx (fun _ ht => h ht)).congr ?_
    (eventually_integral (hf.cd.of_le h1) hn (fun t ht => (hG t ht).cd.of_le h1) he₀)
  have hc : ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (G i) (x i, t * f i (x i)) :=
    isCompact_Icc.eventually_forall_within fun t ht =>
      (hG t ht).eventually_cd.mono fun _ h => h.of_le h1
  filter_upwards [hf.eventually_cd, (hf.tendsto_fderiv (by simp)).eventually (compl_singleton_mem_nhds hn),
    hc, he] with i hf hn hc he
  exact eventually_integral (hf.of_le h1) hn hc he

omit [CompleteSpace F] in
private lemma tendsC_of_jet (h : TendsJet n (l ×ˢ 𝓝 x₀) (fun p => g p.1) Prod.snd g₀ x₀) :
    TendsCAt n l g g₀ x₀ :=
  ⟨h.cd, fun hk _ => h.eventually_cd.mono fun _ hi => hi.of_le hk,
    fun _ hk => h.iter _ (Nat.cast_le.mp hk)⟩

public theorem TendsCAt.quot_g (hf : TendsCAt ((n : ℕ∞ω) + 1) l f f₀ x₀)
    (hz : f₀ x₀ = 0) (hn : fderiv ℝ f₀ x₀ ≠ 0)
    (hG : TendsCAt ((n : ℕ∞ω) + 1) l G G₀ (x₀, 0))
    (he : ∀ᶠ p in l ×ˢ 𝓝 x₀, g p.1 p.2 = G p.1 (p.2, f p.1 p.2) - G p.1 (p.2, 0))
    (he₀ : ∀ᶠ y in 𝓝 x₀, g₀ y = G₀ (y, f₀ y) - G₀ (y, 0)) :
    TendsCAt n l (fun i => quot (f i) (g i)) (quot f₀ g₀) x₀ := by
  rw [← Nat.cast_succ] at hf hG
  apply tendsC_of_jet
  refine ((hf.reindex tendsto_fst).tendsJet tendsto_snd).quot (G := fun p => G p.1)
    tendsto_snd hn (fun t _ => ?_) he.eventually_snd he₀
  rw [show (0 : ℝ) = t * f₀ x₀ by simp [hz]] at hG
  exact (hG.reindex (tendsto_fst.comp tendsto_fst)).tendsJet ((tendsto_snd.comp tendsto_fst).prodMk_nhds
    ((tendsto_snd.mono_right nhdsWithin_le_nhds).mul (hf.tendsto.comp tendsto_fst)))

variable [CompleteSpace E]

/-- Vary the value of a converging defining function at a nondegenerate point. -/
public theorem TendsCAt.section_exists {k : ℕ∞ω} (hf : TendsCAt k l f f₀ x₀) (hk : 1 ≤ k)
    (hn : fderiv ℝ f₀ x₀ ≠ 0) :
    ∃ q q₀, TendsCAt k l q q₀ (x₀, f₀ x₀) ∧
      (∀ᶠ p in l ×ˢ 𝓝 x₀, q p.1 (p.2, f p.1 p.2) = p.2) ∧
      (∀ᶠ y in 𝓝 x₀, q₀ (y, f₀ y) = y) ∧
      (∀ᶠ p in l ×ˢ 𝓝 (x₀, f₀ x₀), f p.1 (q p.1 p.2) = p.2.2) ∧
      (∀ᶠ p in 𝓝 (x₀, f₀ x₀), f₀ (q₀ p) = p.2) := by
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ f₀ x₀ v = 1 := by
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ f₀ x₀ v ≠ 0 := by
      by_contra! h
      exact hn (ContinuousLinearMap.ext h)
    exact ⟨_ • v, by rw [map_smul]; exact inv_mul_cancel₀ hv⟩
  let a : (E × ℝ) × ℝ := ((x₀, f₀ x₀), 0)
  let H (p : (E × ℝ) × ℝ) := p.1.1 + p.2 • v
  let S (g : E → ℝ) p := g (H p) - p.1.2
  have hx : H a = x₀ := by simp [H, a]
  have hf' : TendsCAt k l f f₀ (H a) := hx.symm ▸ hf
  have hH : TendsCAt k l (fun _ => H) H a := tendsCAt_fst.fst.add (tendsCAt_snd.smul tendsCAt_fixed)
  have hs : TendsCAt k l (fun i => S (f i)) (S f₀) a :=
    (hH.andThen hf').sub tendsCAt_fst.snd
  have hi : (fderiv ℝ (fun t => S f₀ ((x₀, f₀ x₀), t)) 0).IsInvertible := by
    let L := (ContinuousLinearMap.id ℝ ℝ).smulRight v
    have d := (hf'.contDiffAt.of_le hk).differentiableAt_one.hasFDerivAt
    have h := (d.comp 0 (f := fun t => x₀ + L t)
      (L.hasFDerivAt.const_add x₀)).sub_const (f₀ x₀)
    change HasFDerivAt (fun t => S f₀ ((x₀, f₀ x₀), t)) _ _ at h
    rw [h.fderiv]
    refine ⟨.refl ℝ ℝ, ContinuousLinearMap.ext fun t => ?_⟩
    change t = fderiv ℝ f₀ (H a) (t • v)
    rw [hx, map_smul, hv, smul_eq_mul, mul_one]
  obtain ⟨g, g₀, hg, -, he, he₀, hu, hu₀⟩ := hs.exists_implicit hk
    (show S f₀ a = 0 by simp [S, a, H]) hi
  refine ⟨_, _, tendsCAt_fst.add (hg.smul (tendsCAt_fixed (c := v))), ?_, ?_,
    he.mono fun _ h => sub_eq_zero.mp h, he₀.mono fun _ h => sub_eq_zero.mp h⟩
  · filter_upwards [(tendsto_fst.prodMk
      ((tendsto_snd.prodMk_nhds hf.tendsto).prodMk_nhds tendsto_const_nhds)).eventually hu] with p hp
    have : g p.1 (p.2, f p.1 p.2) = 0 := (hp (by simp [S, H])).symm
    rw [this, zero_smul, add_zero]
  · filter_upwards [((tendsto_id.prodMk_nhds hf.contDiffAt.continuousAt).prodMk_nhds
      tendsto_const_nhds).eventually hu₀] with y hy
    have : g₀ (y, f₀ y) = 0 := (hy (by simp [S, H])).symm
    rw [this, zero_smul, add_zero]

/-- Stability of smooth division. Both denominator and numerator may vary. The
limit denominator is nonvanishing or nondegenerate at the point, and zeros of
the denominator (both varying and limiting) are zeros of the numerator locally. -/
public theorem TendsCAt.quot {n : ℕ∞ω} (hf : TendsCAt (n + 1) l f f₀ x₀)
    (hg : TendsCAt (n + 1) l g g₀ x₀) (hfin : n ≤ ∞)
    (hn : f₀ x₀ = 0 → fderiv ℝ f₀ x₀ ≠ 0)
    (he : ∀ᶠ p in l ×ˢ 𝓝 x₀, f p.1 p.2 = 0 → g p.1 p.2 = 0)
    (he₀ : ∀ᶠ y in 𝓝 x₀, f₀ y = 0 → g₀ y = 0) :
    TendsCAt n l (fun i => quot (f i) (g i)) (quot f₀ g₀) x₀ := by
  by_cases hz : f₀ x₀ = 0
  · obtain ⟨q, q₀, hq, hd, hd₀, hb, hb₀⟩ := hf.section_exists le_add_self (hn hz)
    have hx := hd₀.self_of_nhds
    rw [hz] at hq hx hb hb₀
    have hG := hq.andThen (show TendsCAt (n + 1) l g g₀ (q₀ (x₀, 0)) by rwa [hx])
    refine TendsCAt.of_forall_nat hfin fun m hmn => ?_
    have hk : (m : ℕ∞ω) + 1 ≤ n + 1 := by gcongr
    refine (hf.of_le hk).quot_g hz (hn hz) (hG.of_le hk) ?_ ?_
    · have ht := hq.tendsto
      rw [hx] at ht
      have hz' := (tendsto_fst.prodMk ht).eventually he
      filter_upwards [hd, (tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds)).eventually
        (hz'.and hb)] with p hd h
      rw [hd, show g p.1 (q p.1 (p.2, 0)) = 0 from h.1 h.2, sub_zero]
    · have ht := hq.contDiffAt.continuousAt.tendsto
      rw [hx] at ht
      filter_upwards [hd₀, (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
        ((ht.eventually he₀).and hb₀)] with y hd h
      rw [hd, show g₀ (q₀ (y, 0)) = 0 from h.1 h.2, sub_zero]
  · refine (((hf.inv hz).smul hg).of_le le_self_add).congr ?_ ?_
    · exact (hf.tendsto.eventually (compl_singleton_mem_nhds hz)).mono fun _ h => (ite_eq_right h).symm
    · exact (hf.contDiffAt.continuousAt.eventually_ne hz).mono fun _ h => (ite_eq_right h).symm

end

/-! ## Quantitative stability -/

namespace Division

variable {f : E → ℝ} {g : E → F} {G : E × ℝ → F} {x : E}

private lemma jnorm_kernel {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ (n + 1 : ℕ) G (x, t * f x)) :
    jnorm n (fun y => kernel f G (y, t)) x ≤
      n.factorial * jnorm (n + 1) G (x, t * f x) * max 1 (jnorm n f x) ^ n := by
  have hd : ContDiffAt ℝ n (fderiv ℝ G) (x, t * f x) := hg.fderiv_right (by simp)
  let T := t • f
  have hT : ContDiffAt ℝ n T x := contDiffAt_const.smul hf
  have hk := contDiffAt_id.prodMk hT
  have hd' : ContDiffAt ℝ n (fderiv ℝ G) ((fun y => (y, T y)) x) := hd
  have hi := jnorm_clm_apply_const (hd'.comp x hk) ((0, 1) : E × ℝ)
  rw [Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one, one_mul] at hi
  refine hi.trans ((jnorm_comp' (x := x) hd' hk (le_max_left _ (jnorm n f x)) ?_).trans ?_)
  · intro i hlo hhi
    rw [iteratedFDeriv_prodMk contDiffAt_id hT (Nat.cast_le.mpr hhi),
      ContinuousMultilinearMap.opNorm_prod]
    refine (max_le_max ?_ ?_).trans (le_self_pow₀ (le_max_left ..) (Nat.ne_zero_of_lt hlo))
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hlo)
      rw [← norm_iteratedFDeriv_fderiv]
      refine (iteratedFDeriv_le_jnorm le_rfl).trans ?_
      rw [show fderiv ℝ (id : E → E) = fun _ => ContinuousLinearMap.id ℝ E from funext (fun _ => fderiv_id),
        jnorm_const]
      exact ContinuousLinearMap.norm_id_le
    · refine (iteratedFDeriv_le_jnorm hhi).trans ?_
      rw [show T = t • f from rfl, jnorm_const_smul _ hf, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (jnorm_nonneg ..) ht.2
  · gcongr
    exact jnorm_fderiv_le

variable [CompleteSpace F] {A : ℝ}

/-- Quantitative division from a difference representation `G` of the numerator. -/
public theorem jnorm_quot (hf : ContDiffAt ℝ (n + 1 : ℕ) f x)
    (hn : fderiv ℝ f x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, g y = G (y, f y) - G (y, 0))
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (n + 1 : ℕ) G (x, t * f x))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, jnorm (n + 1) G (x, t * f x) ≤ A) :
    ContDiffAt ℝ n (quot f g) x ∧
    jnorm n (quot f g) x ≤ n.factorial * A * max 1 (jnorm n f x) ^ n := by
  have h1 : 1 ≤ ((n + 1 : ℕ) : ℕ∞ω) := by simp
  have eq := eventually_integral (hf.of_le h1) hn (fun t ht => (hc t ht).of_le h1) he
  have hf' : ContDiffAt ℝ n f x := hf.of_le (by simp)
  have hk (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ n (kernel f G) (x, t) := by
    exact (((hc t ht).fderiv_right (by simp)).comp (x, t)
      (contDiffAt_fst.prodMk (contDiffAt_snd.mul (hf'.comp (x, t) contDiffAt_fst)))).clm_apply
        contDiffAt_const
  refine ⟨(contDiffAt_setIntegral_compact isCompact_Icc hk (by simp)).congr_of_eventuallyEq eq.symm, ?_⟩
  rw [← jnorm_congr eq]
  refine jnorm_le_iff.mpr fun j hj => ?_
  rw [iteratedFDeriv_setIntegral_compact isCompact_Icc
    (fun t ht => (hk t ht).of_le (Nat.cast_le.mpr hj))]
  refine le_trans (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    (C := n.factorial * A * max 1 (jnorm n f x) ^ n) (fun t ht => ?_)) (by simp)
  refine (iteratedFDeriv_le_jnorm hj).trans ((jnorm_kernel ht hf' (hc t ht)).trans ?_)
  gcongr
  exact hb t ht

/-- Quantitative division via a section parameterized by the value of `f`.
Only two section identities are needed, at the endpoints `(y, f y)` and
`(y, 0)` parametrized by `y` near `x`; along with vanishing of `g`
over zero near the latter endpoint. Control `g` just along the curve
determined by this section. -/
public theorem jnorm_quot_of_section (hf : ContDiffAt ℝ (n + 1 : ℕ) f x)
    (hn : fderiv ℝ f x ≠ 0)
    {q : E × ℝ → E} (hs : ∀ᶠ y in 𝓝 x, q (y, f y) = y)
    (hz : ∀ᶠ y in 𝓝 x, f (q (y, 0)) = 0)
    (he : ∀ᶠ y in 𝓝 (q (x, 0)), f y = 0 → g y = 0)
    {B : ℝ} (hq : ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ (n + 1 : ℕ) q (x, t * f x) ∧ jnorm (n + 1) q (x, t * f x) ≤ B)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ (n + 1 : ℕ) g (q (x, t * f x)) ∧ jnorm (n + 1) g (q (x, t * f x)) ≤ A) :
    ContDiffAt ℝ n (quot f g) x ∧
    jnorm n (quot f g) x ≤
      n.factorial * ((n + 1).factorial * A * max 1 B ^ (n + 1)) * max 1 (jnorm n f x) ^ n := by
  refine jnorm_quot (G := g ∘ q) hf hn ?_ (fun t ht => (hg t ht).1.comp _ (hq t ht).1) ?_
  · have hc := (hq 0 (left_mem_Icc.mpr zero_le_one)).1.continuousAt
    rw [zero_mul] at hc
    filter_upwards [hs, hz,
      (hc.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually he] with y hs hz he
    change g y = g (q (y, f y)) - g (q (y, 0))
    rw [hs, show g (q (y, 0)) = 0 from he hz, sub_zero]
  · intro t ht
    have hA := (jnorm_nonneg ..).trans (hg t ht).2
    refine (jnorm_comp (hg t ht).1 (hq t ht).1).trans ?_
    gcongr
    · exact (hg t ht).2
    · exact (hq t ht).2

/-- Vanishing up to order `n + 1` at just one point implies vanishing there
up to order `n` after division. -/
public theorem jnorm_quot_zero [CompleteSpace E] (hf : ContDiffAt ℝ (n + 1 : ℕ) f x)
    (hg : ContDiffAt ℝ (n + 1 : ℕ) g x)
    (hn : f x = 0 → fderiv ℝ f x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0)
    (h : jnorm (n + 1) g x = 0) :
    jnorm n (quot f g) x = 0 := by
  refine le_antisymm ?_ (jnorm_nonneg ..)
  by_cases hz : f x = 0
  · obtain ⟨q, hc, hs, hz'⟩ := section_exists (by simp) hf (hn hz)
    have hx := hs.self_of_nhds
    rw [hz] at hc hx hz'
    have hb := jnorm_quot_of_section (A := 0) (B := jnorm (n + 1) q (x, 0))
      hf (hn hz) hs ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hz')
      (by rwa [hx]) (by intro t _; rw [hz, mul_zero]; exact ⟨hc, le_rfl⟩)
      (by intro t _; rw [hz, mul_zero, hx]; exact ⟨hg, h.le⟩)
    simpa using hb.2
  · have he' : quot f g =ᶠ[𝓝 x] f⁻¹ • g :=
      (hf.continuousAt.eventually_ne hz).mono fun _ h => ite_eq_right h
    rw [jnorm_congr he']
    refine (jnorm_mono (Nat.le_succ n)).trans ?_
    simpa [h] using jnorm_smul (hf.inv hz) hg

end Division

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
