module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaPDOAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroParaUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOXHat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOMoll
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Comparison with quantization

* Averaged high-pass symbol (exact left), including uniform overshoot bound.
* `pmul_sub_qt` via estimates of matrix entries. We interpolate entry bounds
  to keep all-shift control while upgrading order.
* Weyl band variant: estimates via finite Fourier synthesis and the bilinear
  criterion.
* Provider `makeParaPDOAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

noncomputable section

section
open scoped Extensions.Matrix Ultra.Grow

open Set Ultra Filter Topology
open scoped Matrix.Norms.Elementwise ComplexConjugate ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {n : ℕ} {b : Budget}

/-! ## Averaged smoothers -/

namespace Stencil

def leaf (p : Patch n) (k : ℕ) (z : PS n) : ℂ :=
  (p.χ z.1 : ℂ) * p.μ k z.2

lemma high_eq (st : Stencil n) (k len : ℕ) :
    st.highSymbol k len = (fun _ => 1) -
      (len : ℂ)⁻¹ • (∑ j ∈ Finset.range len, ∑ i, leaf (st.patch i) (k+j)) := by
  ext1
  simp [highSymbol, leaf, Finset.sum_apply]

lemma qt_leaf (p : Patch n) (k : ℕ) :
    qtC 0 (leaf p k) = p.weight ∘ₗ p.low k := by
  rw [qtC_eq, Patch.weight, mulOp_eq, convOp_eq, Patch.low, scalarK_comp_diagOp]
  refine congrArg _ (funext fun i => funext fun j => ?_)
  have : (fun x => leaf p k (x, freq j)) = p.μ k (freq j) • fun x => (p.χ x : ℂ) :=
    funext fun _ => mul_comm ..
  rw [qtCenter_zero, this, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem highSymbol_exact' {n : ℕ} (st : Stencil n) (k len : ℕ) :
    qtC 0 (st.highSymbol k len) = LinearMap.id - st.sAvgSmooth k len := by
  rw [high_eq, map_sub, qtC_freq _ (fun _ => 1)]
  simp only [map_smul, map_sum, qt_leaf, sAvgSmooth, ssmooth, glue_eq]
  congr 1
  ext u i
  simp [diagOp_apply]

theorem highSymbol_exact_mat' {n : ℕ} (st : Stencil n) (k len : ℕ)
    {I : Type} [Fintype I] [DecidableEq I] :
    qt 0 (fun z => st.highSymbol k len z • (1 : Matrix I I ℂ)) =
      LinearMap.id - st.avgSmooth k len := by
  rw [avgSmooth, ← componentOp_id, ← map_sub, ← highSymbol_exact']
  refine entry_ext fun j i => ?_
  rw [entry_qt, entry_componentOp, ← map_smul]
  congr 1
  ext1
  simp [Matrix.one_apply, unit_apply]

lemma μ_symb (p : Patch n) (k : Hy ℕ) : Symb b 1 0 0 (fun z : PS n => p.μ k z.2) := by
  refine ⟨fun _ => .of_forall (fun _ _ _ => rfl), fun z _ j _ => ?_⟩
  choose C hc h using p.μ_jet
  simp only [symZoom, zoom, Real.rpow_zero, Real.rpow_one]
  refine .of_bound (.const (∑ i ∈ Finset.range (j+1), C i)) (.of_forall ?_)
  intro
  let L : PS n →L[ℝ] V n := brk z.2 • .snd ℝ _ _
  have hg : ContDiff ℝ j (fun y => p.μ k (z.2 + y)) :=
    (contDiff_infty.mp (p.μ_smooth k) j).comp (contDiff_const.add contDiff_id)
  refine ⟨(hg.comp L.contDiff).contDiffAt, jnorm_le_iff.mpr fun i hi => ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => (hc i).le)
    (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi)))
  change ‖iteratedFDeriv ℝ i ((fun y => p.μ k (z.2 + y)) ∘ L) 0‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hg _ (by exact_mod_cast hi), map_zero,
    iteratedFDeriv_comp_add_left, add_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hl : ‖L‖ ≤ brk z.2 := by
    refine L.opNorm_le_bound (brk_nonneg _) fun x => ?_
    change ‖brk z.2 • x.2‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (brk_nonneg _)]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (brk_nonneg _)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hl i)
    (norm_nonneg _)).trans ((le_div_iff₀ (pow_pos (brk_pos _) _)).mp (h ..))

lemma leaf_symb (p : Patch n) (k : Hy ℕ) : Symb b 1 0 0 (leaf p k) :=
  (((symb_position_fixed p.per p.smooth).map Complex.ofRealCLM).mul
    (μ_symb p k)).cong_order (zero_add _)

theorem highSymbol_symb' {n : ℕ} (st : Stencil n) (k : Hy ℕ) (len : ℕ) (b : Budget) :
    Symb b 1 0 0 (st.highSymbol k len) := by
  simp only [high_eq]
  exact (SymOn.const _).sub ((SymOn.sum fun _ _ => SymOn.sum fun _ _ => leaf_symb ..).const_smul _)

open Micro.Dyadic Ultra.Dyadic

lemma overshoot (p : Patch n) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ξ, ‖1 - p.μ k ξ‖ ≤ 1 + C * envelope k ξ := by
  have : ∃ C : ℝ, 0 < C ∧ ∀ k ξ, min ‖1 - p.μ k ξ‖ ‖p.μ k ξ‖ ≤ C * envelope k ξ := by
    refine unif₂ (fun _ _ => (envelope_pos ..).le) (fun k ξ => ?_)
    have hn : Ev (0 ≤ min ‖1 - p.μ k ξ‖ ‖p.μ k ξ‖) :=
      .of_forall (le_min (norm_nonneg _) (norm_nonneg _))
    rcases bound_total (brk ξ) (dyad k) with h|h
    · refine (Bound.of_le hn (.of_forall (min_le_left ..))).trans ?_
      ugrow [bp ξ, dp k, envelope_small h, p.sub_μ_lt k ξ zero_le_one]
    · refine (Bound.of_le hn (.of_forall (min_le_right ..))).trans ?_
      ugrow [bp ξ, dp k, envelope_big h, p.μ_lt k ξ (neg_nonpos.mpr zero_le_one)]
  obtain ⟨C,hC,h⟩ := this
  refine ⟨C,hC,fun k ξ => ?_⟩
  rcases min_le_iff.mp (h k ξ) with h|h
  · exact h.trans (le_add_of_nonneg_left zero_le_one)
  · exact (norm_sub_le ..).trans (add_le_add norm_one.le h)

theorem highSymbol_len' {n : ℕ} (st : Stencil n) {M : ℝ} (hM : 1 < M) :
    ∀ᶠ len in Filter.atTop, ∀ k z, ‖st.highSymbol k len z‖ ≤ M := by
  choose C hc h using fun i => overshoot (st.patch i)
  let A := ∑ i, C i
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => (hc _).le
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (A/(M-1)))]
    with len hl hM' k z
  have hlr : 0 < (len : ℝ) := by exact_mod_cast hl
  let w (l) := ∑ i, ((st.patch i).χ z.1 : ℂ) * (1 - (st.patch i).μ l z.2)
  have hw (l) : ‖w l‖ ≤ 1 + A * envelope l z.2 := calc
    _ ≤ ∑ i, (st.patch i).χ z.1 * (1 + A * envelope l z.2) := by
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((st.patch i).nonneg _)]
      refine mul_le_mul_of_nonneg_left ((h i l z.2).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right ?_ (envelope_pos ..).le))) ((st.patch i).nonneg _)
      exact Finset.single_le_sum (fun i _ => (hc i).le) (Finset.mem_univ i)
    _ = _ := by rw [← Finset.sum_mul, st.total, one_mul]
  rw [← mul_le_mul_iff_right₀ hlr]
  have he : (len : ℂ) * st.highSymbol k len z = ∑ j ∈ Finset.range len, w (k+j) := by
    simp [highSymbol, w, mul_sub, ← mul_assoc, mul_inv_cancel₀ (show (len : ℂ) ≠ 0 by
      exact_mod_cast hl.ne'), Finset.sum_sub_distrib, ← Complex.ofReal_sum, st.total]
  rw [← Complex.norm_natCast, ← norm_mul, he, Complex.norm_natCast]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun _ _ => hw _).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_one, ← Finset.mul_sum]
  have he := envelope_sum ((Finset.range len).image (k + ·)) z.2
  rw [Finset.sum_image (add_right_injective k).injOn] at he
  apply le_trans (add_le_add le_rfl (mul_le_of_le_one_right hA he))
  linarith only [(div_le_iff₀ (sub_pos.mpr hM)).mp hM']

end Stencil

/-! ## Comparison of the paraproduct with a symbol -/

namespace Compare

open Micro.Dyadic Ultra.Dyadic Bilinear

variable {m p q s : ℝ}

/-- Upgrade entry decay keeping all shifts (arbitrarily small order loss). -/
lemma iter {x : Hy ℝ} (ξ η : Hy (V n))
    (h : ∀ s : ℝ, brk ξ ^ s * x ≲[b] brk η ^ (s + m))
    (hp : x ≲[b] brk η ^ p) (hq : p < q) :
    brk ξ ^ s * x ≲[b] brk η ^ (s + q) := by
  have hi (k : ℕ) (s : ℝ) : brk ξ ^ s * x ≲[b] brk η ^ (s+p+(m-p)/dyad k) := by
    induction k generalizing s with
    | zero =>
      simpa only [dyad_zero, div_one, show s+p+(m-p) = s+m by abel] using h s
    | succ k ih =>
      simp only [dyad_succ, ← div_div]
      ugrow [ih (2*s), hp, bp ξ, bp η]
  obtain ⟨k,hk⟩ := ((tendsto_const_nhds (x := m-p)).div_atTop tendsto_dyad).eventually
    (ge_mem_nhds (sub_pos.mpr hq)) |>.exists
  change (m-p)/dyad k ≤ q-p at hk
  exact (hi k s).trans (brk_pow_mono η (by linarith))

lemma diff_split (i j : Hy (Λ n)) :
    brk (freq (i-j)) ≲ brk (freq i) ∨ brk (freq (i-j)) ≲ brk (freq j) := by
  simp only [freq_add, freq_neg, sub_eq_add_neg]
  rcases bound_total (brk (freq i)) (brk (-freq j)) with h|h
  · right; simpa only [brk_neg] using sum_right h
  · exact .inl (sum_left h)

variable {I J : Type} [Fintype I] [Fintype J]

/-- Entry control to order `p` at high input frequencies suffices to
upgrade operator order to `p + n + 1`. -/
lemma boost {T : Hy (FOp n I J)} (h : OrdOp b m T)
    (hp : ∀ (k : Hy (Λ n × J)) (l : Hy (Λ n × I)), 1 ≺[b] brk (freq l.1) →
      ‖mat T k l‖ ≲[b] brk (freq l.1) ^ p) :
    OrdOp b (p+n+1) T := by
  refine .of_test h.byRows fun s => .of_schur
    (oSchur_sob_shift (show -((n:ℝ)+0.5) < -n by linarith)) fun k l => ?_
  have h₀ (t : ℝ) : brk (freq k.1) ^ t * ‖mat T k l‖ ≲[b] brk (freq l.1) ^ (t+m) := by
    simpa only [one_mul] using! (h.bd t).mat_le k l
  have h₁ : ‖mat T k l‖ ≲[b] brk (freq l.1) ^ p := by
    by_cases hi : 1 ≺[b] brk (freq l.1)
    · exact hp k l hi
    · have hlo : brk (freq l.1) ≲[b] 1 := by ugrow [hi]
      simpa only [Real.rpow_zero, one_mul] using
        (h₀ 0).trans ((brk_pow_low hlo _).1.trans (brk_pow_low hlo p).2)
  have h₂ (t : ℝ) := iter (s := t) _ _ h₀ h₁ (show p < p+0.5 by linarith)
  change brk (freq k.1)^s * ‖mat T k l‖ / brk (freq l.1)^(s+(p+n+1)) ≲[b]
    brk (freq (k.1-l.1)) ^ (-((n:ℝ)+0.5))
  have hi := bp (freq k.1)
  have hj := bp (freq l.1)
  have hl := bp (freq (k.1-l.1))
  have hD : 0 ≤ (n:ℝ)+0.5 := by positivity
  rcases diff_split k.1 l.1 with h|h
  · ugrow [hi,hj,hl, powle hl hi h hD, h₂ (s+n+0.5)]
  · ugrow [hi,hj,hl, powle hl hj h hD, h₂ s]

lemma center_split (t : ℝ) (ξ η : Hy (V n)) :
    brk (η + t • ξ) ≐ brk η ∨ brk η ≲ brk ξ := by
  rcases Bilinear.split (t • ξ) η with h|h
  · exact .inl ((SameOrder.of_ev_eq (.of_forall (congrArg brk (add_comm ..)))).trans h)
  refine .inr (h.2.trans (Bound.of_at (max 1 |t|) (.of_forall ?_)))
  intro
  rw [abs_of_pos (brk_pos _), abs_of_pos (brk_pos _)]
  exact brk_smul_le (le_max_left ..) (le_max_right ..) _

lemma triangle_z {E : Type} [NormedAddCommGroup E] {x y z : Hy E} {r : Hy ℝ}
    (h : ‖y - x‖ ≲[b] r) (g : ‖z - y‖ ≲[b] r) : ‖x - z‖ ≲[b] r := by
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)) (g.add h)
  intro
  rw [norm_sub_rev x]
  exact norm_sub_le_norm_sub_add_norm_sub ..

variable {ρ δ : ℝ} {a : Hy (MSym n I J)}

/-- Rapid decay where the shift dominates the input frequency. -/
lemma far (ha : Symb b ρ δ 0 a) (good : QTGood ρ δ)
    {k l : Hy (Λ n)} (hk : brk (freq l) ≲ brk (freq (k-l))) (t : ℝ)
    {B : ℝ} (hB : 0 ≤ B) :
    ‖qtKernel t a k l‖ ≲[b] brk (freq l) ^ (-B) := by
  have hd : 0 < 1-δ := sub_pos.mpr (good.lt.trans_le good.le)
  let D := B/(1-δ)
  have hD : 0 ≤ D := div_nonneg hB hd.le
  have h := ha.qtKernel_decay good t k l 0 hD
  have he : δ * D = D-B := by linarith only [show D*(1-δ) = B from div_mul_cancel₀ _ hd.ne']
  simp only [Real.rpow_zero, mul_one, zero_add, add_zero, he] at h
  ugrow [bp (freq l), bp (freq (k-l)), powle (bp _) (bp _) hk hD, h]

lemma kernel_close (ha : Symb b ρ δ 0 a) (good : QTGood ρ δ)
    {B : ℝ} (hB : 0 ≤ B)
    {f : Hy (V n → Matrix J I ℂ)} (hf : Ev (Continuous f ∧ TPer f))
    (close : HighBd b (-B) (fun z => a z - f z.1))
    (t : ℝ) (k l : Hy (Λ n)) (hi : 1 ≺[b] brk (freq l)) :
    ‖qtKernel t a k l - manalyze f (k-l)‖ ≲[b] brk (freq l) ^ (-B) := by
  have near (s : ℝ) (hs : brk (qtCenter s k l) ≐ brk (freq l)) :
      ‖qtKernel s a k l - manalyze f (k-l)‖ ≲[b] brk (freq l) ^ (-B) := by
    let ξ : Hy (V n) := qtCenter s k l
    let g : Hy (V n → Matrix J I ℂ) := (fun x => a (x,ξ)) - f
    have h : Ev (∃ x, ∀ i, ‖manalyze g i‖ ≤ ‖g x‖) := by
      filter_upwards [ha.continuous, ha.per, hf] with _ ha hp hf
      exact norm_manalyze_le_some ((hp ξ).sub hf.2)
        ((ha.comp (continuous_id.prodMk continuous_const)).sub hf.1)
    obtain ⟨x,hx⟩ := ev_exists.mp h
    have hξ : 1 ≺[b] brk ξ := by unfold ξ; ugrow [hs,hi]
    refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
      ((close (x,ξ) hξ).trans (b.of_bound (poweq (bp _) (bp _) hs _).1))
    filter_upwards [hx] with _ hx
    simpa only [g, map_sub, Pi.sub_apply] using! hx (k-l)
  rcases center_split t (freq (k-l)) (freq l) with h|h
  · exact near t h
  have key := near 0 (by simp only [qtCenter_zero]; exact .rfl)
  have d := (far ha good h 0 hB).add (far ha good h t hB)
  refine triangle_z
    (Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le ..))) d)
    (Budget.Bound.trans (.of_ev_eq (.of_forall (norm_sub_rev ..))) key)

variable [QTAPI] [ParaAPI]

theorem pmul_sub_qt' {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {ρ δ m B r : ℝ} {c : Hy (ParaCfg n)}
    {f : Hy (V n → Matrix J I ℂ)} {a : Hy (MSym n I J)}
    (gst : ∃ st : Stencil n, Ev (c.stencil = st))
    (gscale : c.scale ≲[b] 1) (hf : f ≲g[b, torGauge (sob r)] 1)
    (ha : Symb b ρ δ 0 a) (good : QTGood ρ δ)
    (close : HighBd b (-B) (fun z => a z - f z.1))
    (hB : 0 ≤ B) (hr : 2 * B + 2 * n + 10 ≤ r)
    (hm : (n:ℝ) + 1 - B ≤ m)
    (t : ℝ) :
    OrdOp b m (c.pmul f - qt t a) := by
  have gain : ParaGain n r (-B) 0 0 :=
    ⟨by linarith, le_rfl, zero_le_one, le_rfl, by linarith, by linarith⟩
  have hc : ParaCfg.SmallCfg b c := ⟨gst,gscale⟩
  have hp : OrdOp b 0 (c.pmul f) :=
    .of_bd (fun s => by simpa only [add_zero] using hf.pmul gain.reg hc s)
  refine (boost (p := -B) (hp.sub (ha.qt_order good t)) ?_).mono_order (by linarith only [hm])
  intro k l hi
  simp only [mat_sub]
  refine triangle_z (y := mat (vmulOp f) k l) ?_ ?_
  · simpa only [mat_sub, vsob_zero, Wt.one_apply, one_mul] using!
      (hf.small_sub_pmul gain hc).mat_le k l
  · obtain ⟨C,hf,-⟩ := hf
    refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_))
      (kernel_close ha good hB (hf.mono fun h => ⟨TorBall.continuous h,TorBall.per h⟩)
        close t k.1 l.1 hi)
    intro
    rw [show k = (k.1, k.2) from rfl, show l = (l.1, l.2) from rfl,
      mat_qt, mat_vmulOp, qtKernel_apply, ← Matrix.sub_apply]
    exact Matrix.norm_entry_le_entrywise_sup_norm _

end Compare

/-! ## Weyl band paraproduct

We work with a regularized symbol for a Fourier array. Its left
or Weyl quantization is exactly a bilinear multiplier. Symbol
estimates follow by summing the locally finite representation
in rescaled jets; we then interpolate to estimate the rough
pointwise error and its first jet.
-/

namespace BandProof

open Real (smoothTransition)
open Micro.Dyadic Ultra.Dyadic

variable (δ : ℝ)

def cut (ξ η : V n) := smoothTransition (2 - brk ξ / brk η ^ δ)

lemma cut_zero {ξ η : V n} (h : 2 * brk η ^ δ ≤ brk ξ) : cut δ ξ η = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀
    (Real.rpow_pos_of_pos (brk_pos _) _)).mpr h))

lemma cut_one {ξ η : V n} (h : brk ξ ≤ brk η ^ δ) : cut δ ξ η = 1 :=
  smoothTransition.one_of_one_le (by
    have := (div_le_one (Real.rpow_pos_of_pos (brk_pos _) _)).mpr h
    linarith)

lemma cut_err (ξ η : V n) : ‖1 - (cut δ ξ η : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  unfold cut
  exact abs_le.mpr ⟨by linarith [smoothTransition.le_one (2 - brk ξ / brk η ^ δ)],
    sub_le_self _ (smoothTransition.nonneg _)⟩

def project (η : V n) : Op (Λ n) (Λ n) :=
  diagOp (fun k => cut δ (freq k) η)

def band (a : Arr (Λ n)) (z : PS n) :=
  synth (project δ z.2 a) z.1

lemma band_eq (f : V n → ℂ) : bandSymbol δ f = band δ (analyze f) := by
  rw [bandSymbol]; rfl

theorem bandSymbol_star' {n : ℕ} (δ : ℝ) (f : V n → ℂ) :
    bandSymbol δ (star f) = star (bandSymbol δ f) := by
  have h (η : V n) (a : Arr (Λ n)) :
      project δ η (flipConj a) = flipConj (project δ η a) := by
    ext1
    simp [project, flipConj_apply, diagOp_apply, cut, brk_neg]
  funext z
  rw [Pi.star_apply, band_eq, band_eq, ← flipConj_analyze, band, h, synth_flipConj]
  rfl

def region (η : V n) : Finset (Λ n) :=
  (freqBall n (3 * brk η ^ δ)).filter fun k => brk (freq k) ≤ 3 * brk η ^ δ

lemma mem_region {η : V n} {k : Λ n} :
    k ∈ region δ η ↔ brk (freq k) ≤ 3 * brk η ^ δ := by
  rw [region, Finset.mem_filter, mem_freqBall]
  exact and_iff_right_of_imp ((norm_le_brk _).trans ·)

lemma off {η η₀ : V n} (h : 2 * brk η ^ δ ≤ 3 * brk η₀ ^ δ)
    (a : Arr (Λ n)) (k) (hk : k ∉ region δ η₀) :
    project δ η a k = 0 := by
  rw [mem_region, not_le] at hk
  simp [project, diagOp_apply, cut_zero δ (h.trans hk.le)]

lemma sum_project (η : V n) (a : Arr (Λ n)) : Summable (project δ η a) :=
  (hasSum_sum_of_ne_finset_zero
    (off δ (mul_le_mul_of_nonneg_right (by norm_num)
      (Real.rpow_nonneg (brk_nonneg _) _)) a)).summable

def mode (k : Λ n) (z : PS n) := cut δ (freq k) z.2 • osc k z.1

lemma smooth_radius : ContDiff ℝ ∞ (fun ξ : V n => brk ξ ^ δ) :=
  contDiff_brk.rpow_const_of_ne fun _ => (brk_pos _).ne'

lemma smooth_mode (k : Λ n) : ContDiff ℝ ∞ (mode δ k) :=
  (smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.div ((smooth_radius δ).comp contDiff_snd)
      (fun _ => (Real.rpow_pos_of_pos (brk_pos _) _).ne')))).smul
    ((contDiff_osc k).comp contDiff_fst)

lemma local_sum (z : PS n) (a : Arr (Λ n)) :
    band δ a =ᶠ[𝓝 z] fun y => ∑ k ∈ region δ z.2, a k • mode δ k y := by
  have hc := (((smooth_radius δ).continuous.comp continuous_snd).const_mul 2).tendsto z
  have hz : 2 * brk z.2 ^ δ < 3 * brk z.2 ^ δ :=
    mul_lt_mul_of_pos_right (by norm_num) (Real.rpow_pos_of_pos (brk_pos _) _)
  filter_upwards [hc.eventually (ge_mem_nhds hz)] with y hy
  rw [band, synth_sum _ (off δ hy a)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mode, Complex.real_smul, project, diagOp_apply, smul_eq_mul]
  ring

lemma band_smooth (a : Arr (Λ n)) : ContDiff ℝ ∞ (band δ a) :=
  contDiff_iff_contDiffAt.mpr fun z => ContDiffAt.congr_of_eventuallyEq
    (ContDiffAt.sum fun k _ => ((smooth_mode δ k).const_smul _).contDiffAt) (local_sum δ z a)

lemma px_band (i : Fin n) (a : Arr (Λ n)) :
    px i (band δ a) = band δ (diffOp i a) := by
  funext ⟨x,ξ⟩
  have he : px i (band δ a) (x,ξ) = pd i (fun y => band δ a (y,ξ)) x := by
    have h := (((band_smooth δ a).differentiable (by simp) (x,ξ)).hasFDerivAt.comp (f := fun y => (y,ξ)) x
      (hasFDerivAt_prodMk_left x ξ)).fderiv
    exact DFunLike.congr_fun h.symm _
  have hd (j : Fin n) : diffOp j (project δ ξ a) = project δ ξ (diffOp j a) := by
    ext1; simp only [diffOp_apply, project, diagOp_apply]; ring
  rw [he]
  change pd i (synth (project δ ξ a)) x = _
  rw [pd_synth (sum_project δ ξ a) (fun j => by rw [hd]; exact sum_project ..), hd]
  rfl

lemma post {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Hy (PS n → F)} {g : F → G}
    (hf : AllJetAt Budget.base 1 f 0) (hg : ContDiff ℝ ∞ g) :
    AllJetAt Budget.base 1 (fun y => g (f y)) 0 := by
  obtain ⟨C,_,h⟩ := Budget.bound_base.mp hf.val
  refine hf.comp_left (.of_compact (isCompact_closedBall 0 C) (fun _ _ => hg.contDiffAt)
    (h.mono fun hv => ?_))
  simpa using hv

lemma jet_mode (z : Hy (PS n)) (k : Hy (Λ n))
    (h : brk (freq k) ≲ brk z.2 ^ δ) :
    AllJetAt Budget.base 1 (fun y => mode δ k (symZoom 1 δ z y)) 0 := by
  have cutoff : AllJetAt Budget.base 1
      (fun y => cut δ (freq k) (symZoom 1 δ z y).2) 0 := by
    have hbr := ((SymOn.brk_power le_rfl (-δ) (δ := δ) (b := Budget.base)).allJet z)
    have hc : ‖brk (freq k)‖ ≲[Budget.base] brk z.2 ^ δ :=
      Budget.base.of_bound (by simpa [abs_of_pos (brk_pos _)] using h)
    have p := ((AllJetAt.const hc).mul hbr).mono (B := 1) (by ugrow [bp z.2])
    simp only [cut, div_eq_mul_inv, ← Real.rpow_neg (brk_nonneg _)]
    exact post ((AllJetAt.const (.const _)).sub p) smoothTransition.contDiff

  let η : Hy (V n) := brk z.2 ^ (-δ) • freq k
  have hη : ‖η‖ ≲[Budget.base] 1 := by
    have hn : ‖freq k‖ ≲ brk z.2 ^ δ :=
      (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_brk _))).trans h
    simp only [η, norm_smul, Real.norm_eq_abs]
    ugrow [bp z.2, hn]
  have phase : AllJetAt Budget.base 1 (fun y : PS n => cis (η ⬝ᵥ y.1)) 0 := by
    refine post (f := fun y => (η, y.1)) (g := fun z : PS n => cis (z.1 ⬝ᵥ z.2))
      ((AllJetAt.const hη).prodMk (AllJetAt.id (.const _)).fst) (contDiff_cis.comp ?_)
    exact ContDiff.sum fun i _ =>
      ((contDiff_apply ℝ ℝ i).comp contDiff_fst).mul ((contDiff_apply ℝ ℝ i).comp contDiff_snd)
  have hc : ‖osc k z.1‖ ≲[Budget.base] 1 := by simp only [norm_osc]; exact .rfl
  simpa only [mode, osc, symZoom, zoom, dotProduct_add, dotProduct_smul, cis_add, η,
    smul_dotProduct, mul_one] using cutoff.smul ((AllJetAt.const hc).mul phase)

lemma jmode (n j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : PS n) (k : Λ n) (_ : k ∈ region δ z.2) (w : ℂ),
      jnorm j (fun y => w • mode δ k (symZoom 1 δ z y)) 0 ≤ C * ‖w‖ := by
  let X := {x : PS n × Λ n // x.2 ∈ region δ x.1.2}
  have : ∃ C : ℝ, 0 < C ∧ ∀ (x : X) (w : ℂ),
      jnorm j (fun y => w • mode δ x.val.2 (symZoom 1 δ x.val.1 y)) 0 ≤ C * ‖w‖ := by
    refine unif₂ (fun _ _ => norm_nonneg _) fun x w => ?_
    have hx : brk (freq x.val.2) ≲ brk x.val.1.2 ^ δ := by
      refine .of_at 3 (.of_forall ?_)
      intro
      rw [abs_of_pos (brk_pos _), abs_of_pos (Real.rpow_pos_of_pos (brk_pos _) _)]
      exact (mem_region δ).mp x.property
    have hw : ‖w‖ ≲[Budget.base] ‖w‖ := .rfl
    simpa only [mul_one, smul_eq_mul] using Budget.bound_base.mp
      ((((AllJetAt.const hw).mul (jet_mode δ _ _ hx)) j).bound)
  obtain ⟨C,hC,h⟩ := this
  exact ⟨C,hC,fun z k hk => h ⟨(z,k),hk⟩⟩

variable {r : ℝ}

lemma symb {a : Hy (Arr (Λ n))} (hr : (n : ℝ) / 2 < r) (ha : OBall b (sob r) a 1) :
    Symb b 1 δ 0 (band δ a) := by
  refine ⟨fun _ => .of_forall (fun ξ => tper_synth (project δ ξ a)), fun z _ j _ => ?_⟩
  obtain ⟨A,ha,hA⟩ := ha
  obtain ⟨C,hC,h⟩ := jmode δ n j
  have hb : C * (embedC n r * A) ≲[b] brk z.2 ^ (0:ℝ) := by
    simpa using (Budget.Bound.const C).mul ((Budget.Bound.const (embedC n r)).mul hA)
  refine .of_bound hb (ha.mono fun ha => ?_)
  refine ⟨((contDiff_infty.mp (band_smooth δ a) j).comp symZoom_cd).contDiffAt, ?_⟩
  have hz : Tendsto (symZoom 1 δ z) (𝓝 0) (𝓝 z) := by
    simpa only [symZoom_zero] using (symZoom_cd (ρ := 1) (δ := δ) (z := z)
      (k := 0)).continuous.tendsto 0
  have he := (local_sum δ z a).comp_tendsto hz
  simp only [Function.comp_def] at he
  rw [jnorm_congr he]
  refine (jnorm_fun_sum (fun k _ => (((contDiff_infty.mp (smooth_mode δ k) j).comp
    symZoom_cd).const_smul _).contDiffAt)).trans ?_
  refine (Finset.sum_le_sum (fun k hk => h z k hk _)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (((ha.fits.summable (ball_one_sob hr).fits).norm.sum_le_tsum _
    (fun _ _ => norm_nonneg _)).trans (ha.l1 (ball_one_sob hr))) hC.le

lemma cut_power {p : ℝ} (hp : 0 ≤ p) (ξ η : V n) :
    ‖1 - (cut δ ξ η : ℂ)‖ ≤ brk η ^ (-(δ*p)) * brk ξ ^ p := by
  rcases le_total (brk ξ) (brk η ^ δ) with h|h
  · rw [cut_one δ h, Complex.ofReal_one, sub_self, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg (brk_nonneg _) _) (Real.rpow_nonneg (brk_nonneg _) _)
  refine (cut_err ..).trans ?_
  rw [Real.rpow_neg (brk_nonneg _), le_inv_mul_iff₀ (Real.rpow_pos_of_pos (brk_pos _) _),
    mul_one, Real.rpow_mul (brk_nonneg _)]
  exact Real.rpow_le_rpow (Real.rpow_nonneg (brk_nonneg _) _) h hp

lemma project_error {p : ℝ} (hp : 0 ≤ p) (η : V n) (r : ℝ) :
    Bd (sob r) (sob (r-p)) (LinearMap.id - project δ η) (brk η ^ (-(δ*p))) := by
  rw [show LinearMap.id - project δ η =
      diagOp (fun k => (1 - (cut δ (freq k) η : ℂ))) by
    ext; simp [project, diagOp_apply, sub_mul]]
  refine bd_diagOp (Real.rpow_nonneg (brk_nonneg _) _) (fun k => ?_)
  refine (mul_le_mul_of_nonneg_left (cut_power δ hp _ _) ((sob _).pos _).le).trans ?_
  rw [sob_apply, mul_left_comm, ← Real.rpow_add (brk_pos _), sub_add_cancel, sob_apply]

lemma high_error {f : Hy (V n → ℂ)} (hf : f ≲g[b, torGauge (sob r)] 1)
    {p : ℝ} (hp : 0 ≤ p) (hr : (n:ℝ)/2 < r-p) :
    HighBd b (-(δ*p)) (fun z => band δ (analyze f) z - f z.1) := by
  obtain ⟨A,hf,hA⟩ := hf
  intro z _
  have h : embedC n (r-p) * (brk z.2 ^ (-(δ*p)) * (2*A)) ≲[b] brk z.2 ^ (-(δ*p)) := by
    ugrow [bp z.2,hA]
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (hf.mono fun hf => ?_)) h
  change TorBall (sob r) f A at hf
  have hi := ((project_error δ hp z.2 r).ap hf.analyze_ball).synth_le (ball_one_sob hr) z.1
  have hs := synth_analyze hf.per hf.continuous
    (hf.analyze_ball.fits.summable (ball_one_sob (by linarith)).fits)
  rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, hs, Pi.sub_apply, norm_sub_rev] at hi
  exact hi

theorem bandSymbol_symb' {n : ℕ} {b : Budget} {δ r : ℝ}
    (hδ : 0.8 ≤ δ) (hδ' : δ < 1) (hr : (n:ℝ) + 8 ≤ r)
    {f : Hy (V n → ℂ)} (hf : f ≲g[b, torGauge (sob r)] 1) :
    Symb b 1 δ 0 (bandSymbol δ f) ∧
    (∀ i, Symb b 1 δ 0 (px i (bandSymbol δ f))) ∧
    RawSym b 1 0 (-1) 1 (fun z => bandSymbol δ f z - f z.1) := by
  simp only [band_eq, px_band]
  have ha : OBall b (sob r) (analyze f) 1 := by
    obtain ⟨A,hf,hA⟩ := hf
    exact ⟨_, hf.mono fun h => TorBall.analyze_ball h, by ugrow [hA]⟩
  have hb := symb δ (by linarith only [hr]) ha
  refine ⟨hb,fun i => symb δ (show (n:ℝ)/2 < r-1 by linarith only [hr]) (.diffOp ?_ i), ?_⟩
  · simpa only [← sob_add, sub_add_cancel] using ha
  have he : RawSym b 1 δ 0 2 (fun z => band δ (analyze f) z - f z.1) := by
    obtain ⟨A,hf,hA⟩ := hf
    refine (hb.raw _).sub (.position (by linarith only [hδ]) (fun _ => hf.mono fun h => TorBall.per h)
      (fun x j hj => ?_))
    have hj' : (j:ℝ) ≤ 2 := by exact_mod_cast (show j ≤ 2 by exact_mod_cast hj)
    have hjr : j + (n:ℝ)/2 < r := by linarith only [hr,hj']
    have hx : jetEmbedC n j r * A ≲[b] 1 := by ugrow [hA]
    exact .of_bound hx (hf.mono fun h =>
      ⟨(TorBall.contDiff h hjr).contDiffAt, TorBall.jnorm_le h hjr x⟩)
  have hv := high_error δ hf (show 0 ≤ 5 by norm_num) (by linarith only [hr])
  have h₂ := he.high.high_half_gain (g := 4) le_rfl (hv.mono_order (by linarith only [hδ]))
  exact (he.of_le (by norm_num)).change_high (SymOn.high_trade (k := 1) (ε := -1)
    h₂ le_rfl (hv.mono_order (by linarith only [hδ])) (by norm_num) (by linarith only [hδ']) (by norm_num))

open ParaCfg Bilinear

def mult (t : ℝ) (ξ η : V n) : ℂ :=
  cut δ ξ (η + t • ξ)

lemma qt_band (t : ℝ) (a : Arr (Λ n)) :
    qtC t (band δ a) = bilOp (mult δ t) a := by
  rw [qtC_eq, bilOp_eq]
  refine congrArg _ (funext fun i => funext fun j => ?_)
  change analyze (synth (project δ (qtCenter t i j) a)) (i-j) = _
  rw [analyze_synth (sum_project ..), project, diagOp_apply, qtCenter, mult]
  exact mul_comm ..

lemma mult_lim (t : ℝ) (ξ η : Hy (V n)) :
    ‖1 - mult δ t ξ η‖ ≲ 1 :=
  .of_le (.of_forall (norm_nonneg _)) (.of_forall (cut_err ..))

lemma mult_decay (hδ : δ ≤ 1) (t : ℝ) (ξ η : Hy (V n)) {q : ℝ} (hq : 0 ≤ q) :
    ‖1 - mult δ t ξ η‖ ≲ brk ξ ^ q * brk η ^ (-(δ*q)) := by
  rcases Compare.center_split t ξ η with h|h
  · refine Bound.trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (cut_power δ hq _ _))) ?_
    ugrow [bp ξ,bp η,bp (η + t • ξ), poweq (bp _) (bp _) h (-(δ*q))]
  · have hi := powinc (bp η) (bone η) (mul_le_of_le_one_left hq hδ)
    ugrow [bp ξ,bp η,mult_lim δ t ξ η,hi,powle (bp _) (bp _) h hq]

lemma good {p : ℝ} (hδ : 0.8 ≤ δ) (hδ' : δ < 1)
    (hr : (n:ℝ) + 8 ≤ r) (hp : 0 ≤ p) (t : ℝ) :
    Good (r+p) (r-2) (r+δ*p)
      (fun _ : Unit => 1 - mult (n := n) δ t) (fun _ => 1) := by
  have hd := mul_nonneg (show 0 ≤ δ by linarith only [hδ]) hp
  have hp' := mul_le_of_le_one_left hp hδ'.le
  refine good_gain (w := 0) (fun _ => zero_le_one) (fun _ ξ η => ?_) (fun _ ξ η => ?_)
    (by linarith only [hr,hd]) (by linarith only [hp']) (by linarith only [hr,hp'])
  · simp only [one_mul]
    exact (mult_decay δ hδ'.le t ξ η (show 0 ≤ 3+p by positivity)).trans
      ((powinc (bp ξ) (bone ξ) (by linarith only [hr])).mul
        (powinc (bp η) (bone η) (by linarith only [hδ])))
  · simpa using mult_lim δ t ξ η

theorem bandSymbol_error' {n : ℕ} {δ r p : ℝ}
    (hδ : 0.8 ≤ δ) (hδ' : δ < 1) (hr : (n:ℝ) + 8 ≤ r) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : V n → ℂ} {A},
      TorBall (sob (r+p)) f A →
      Bd (sob (r-2)) (sob (r+δ*p))
        (mulOp f - weylC (bandSymbol δ f)) (C*A) := by
  obtain ⟨C,hC,h⟩ := (good δ hδ hδ' hr hp (1/2)).bd
  refine ⟨C * 2, by positivity, ?_⟩
  intro f A hf
  rw [mulOp_eq, band_eq, weylC, qt_band, ← bilOp_one, ← bilOp_sub, mul_assoc]
  simpa only [mul_one] using h () hf.analyze_ball

end BandProof

public theorem makeParaPDOAPI [QTAPI] [ParaAPI] : ParaPDOAPI where
  highSymbol_exact := Stencil.highSymbol_exact'
  highSymbol_exact_mat := Stencil.highSymbol_exact_mat'
  highSymbol_symb := Stencil.highSymbol_symb'
  highSymbol_len := Stencil.highSymbol_len'
  pmul_sub_qt := Compare.pmul_sub_qt'
  bandSymbol_star := BandProof.bandSymbol_star'
  bandSymbol_symb := BandProof.bandSymbol_symb'
  bandSymbol_error := BandProof.bandSymbol_error'

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Micro.makeParaPDOAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
