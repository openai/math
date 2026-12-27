module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Muntz.Transform
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Tail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Continuous
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Riemann
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Formula
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.Primorial


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Double.CoverM

namespace Muntz

open Filter Set MeasureTheory P1 P2 Common
open scoped Topology ComplexConjugate Matrix.Norms.Frobenius

open DirichletCharacter

variable (M : ℕ) [NeZero M] {z : ℂ} {R : ℝ} {f : ℝ → ℝ}

private lemma weight_sum (hz : 1 < (1/2-z).re) :
    HasSum (fun n : ℕ => weight M n * Complex.exp (z * (Real.log n : ℝ)))
      (LFunctionTrivChar M (1/2-z)) := by
  rw [LFunctionTrivChar, LFunction_eq_LSeries _ hz]
  apply (Summable.hasSum (LSeriesSummable_of_one_lt_re 1 hz)).congr_fun
  intro n
  rw [LSeries.term_def, weight]
  by_cases hn : n = 0
  · simp [hn]
  rw [_root_.ite_eq_right hn]
  by_cases he : n.Coprime M
  · rw [_root_.ite_eq_left ⟨hn, he⟩, MulChar.one_apply ((ZMod.isUnit_iff_coprime ..).mpr he),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hn), one_div, ← Complex.exp_neg,
      Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_log (Nat.cast_nonneg _), ← Complex.exp_add]
    push_cast
    ring_nf
  · rw [_root_.ite_eq_right (by simp [he]),
      MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime ..).mp he)]
    simp

private lemma formula_left (hf : Supp R f) (hz : 1 < (1/2-z).re)
    (hi : LaplaceAt (fun t => f t) z) :
    laplace (fun t => Z M f t) z = LFunctionTrivChar M (1/2-z) * laplace (fun t => f t) z := by
  let c (n : ℕ) := weight M n * Complex.exp (z * (Real.log n : ℝ))
  let g (x : ℝ) := Complex.exp (z * x) * f x
  have hc : HasSum c _ := weight_sum M hz
  have hg : Integrable g := hi.integrable
  have he (t : ℝ) : Complex.exp (z * t) * Z M f t = ∑' n : ℕ, c n * g (t - Real.log n) := by
    refine Eq.symm (HasSum.tsum_eq ?_)
    apply ((Complex.hasSum_ofReal.mpr (hasSum_Z M hf t)).mul_left _).congr_fun
    intro n
    dsimp only [c, g]
    rw [mul_assoc, ← mul_assoc (Complex.exp _), ← Complex.exp_add]
    push_cast
    ring_nf
  simp_rw [laplace, he]
  have hj (n : ℕ) : Integrable (fun t => c n * g (t - Real.log n)) :=
    (hg.comp_sub_right _).const_mul _
  refine (hasSum_integral_of_summable_integral_norm hj ?_).unique ?_
  · simp_rw [norm_mul, integral_const_mul, integral_sub_right_eq_self (fun t => ‖g t‖)]
    exact hc.summable.norm.mul_right _
  · simp_rw [integral_const_mul, integral_sub_right_eq_self]
    exact hc.mul_right _

private lemma formula (hf : Supp R f)
    (hf' : ∀ w : ℂ, |w.re| < 1 → LaplaceAt (fun t => f t) w)
    (hg' : ∀ w : ℂ, |w.re| < 1 → LaplaceAt (fun t => Z M f t) w)
    (hz : |z.re| < 1) (hne : 1/2-z ≠ 1) :
    laplace (fun t => Z M f t) z = LFunctionTrivChar M (1/2-z) * laplace (fun t => f t) z := by
  let s (w : ℂ) := 1/2-w
  have hs : ∀ w, AnalyticAt ℂ s w := fun _ => analyticAt_const.sub analyticAt_id
  let U := Complex.re ⁻¹' Ioo (-1) 1
  have hU : IsPreconnected U :=
    ((convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have ho : IsOpen U := isOpen_Ioo.preimage Complex.continuous_re
  have hl : AnalyticOnNhd ℂ (fun w => (s w - 1) * laplace (fun t => Z M f t) w) U :=
    fun w hw => ((hs w).sub analyticAt_const).mul (hg' _ (abs_lt.mpr hw)).analyticAt
  have hr : AnalyticOnNhd ℂ (fun w => LFunctionTrivChar₁ M (s w) * laplace (fun t => f t) w) U :=
    fun w hw => ((differentiable_LFunctionTrivChar₁ M).analyticAt _ |>.comp (hs w)).mul
      (hf' _ (abs_lt.mpr hw)).analyticAt
  have hz0 : (-3/4 : ℂ) ∈ U := by norm_num [U]
  have he := hl.eqOn_of_preconnected_of_eventuallyEq hr hU hz0 ?_
  · have he' := he (show z ∈ U from abs_lt.mp hz)
    dsimp only [LFunctionTrivChar₁, s] at he'
    rw [Function.update_of_ne hne, mul_assoc] at he'
    exact mul_left_cancel₀ (sub_ne_zero.mpr hne) he'
  · filter_upwards [ho.mem_nhds hz0,
      (Complex.continuous_re.continuousAt.comp (hs _).continuousAt).eventually
        (lt_mem_nhds (a := (1 : ℝ)) (by norm_num [s]))] with w hw hw'
    have hr' : 1 < (1/2-w).re := hw'
    have he : 1/2-w ≠ 1 := by intro h; rw [h] at hr'; simp at hr'
    dsimp only [LFunctionTrivChar₁, s]
    rw [Function.update_of_ne he, formula_left M hf hr' (hf' _ (abs_lt.mpr hw)), mul_assoc]

-- Adapted from P2.Zeta.
private lemma trivial_char (r : Irr Gal(ℚ/ℚ)) : r = 1 := by
  by_contra h
  have := Irr.orthogonality r 1
  rw [Fintype.sum_subsingleton _ 1] at this
  simp [h, r.d_pos.ne'] at this

private lemma Lzero (r : Irr Gal(ℚ/ℚ)) (y : ℝ) (hy : mult r y ≠ 0) :
    LFunctionTrivChar M (P1.center y) = 0 := by
  rw [trivial_char r] at hy
  -- cf. P1.Riemann.sum
  have ht : ¬∃ n : ℕ, P1.center y = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have := congrArg Complex.re hn
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : P1.center y ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hz : riemannZeta (P1.center y) = 0 := by
    apply (analyticOn_riemannZeta _ h1).analyticOrderAt_ne_zero.mp
    rw [riemann_order ht h1]
    simpa
  rw [LFunctionTrivChar_eq_mul_riemannZeta h1, hz, mul_zero]

private lemma energy_null {p : Seam} (hp : NoColor p)
    (h : ∀ (r : Irr Gal(ℚ/ℚ)) (y : ℝ), mult r y ≠ 0 →
      laplace (fun t => p.signal 1 t) (P1.center y - 1/2) = 0) :
    p ∈ nulls Seam := by
  let j : ℚ →ₐ[ℚ] Qbar := IsAlgClosed.lift
  have hm : p.Modulates j (fun _ => p.signal 1) :=
    fun z => congrFun (hp z.g 1) z.t
  rw [Seam.mem_nulls, ← p.bv.energy_eq_zero, hm.energy, spectralEnergy]
  have ht (r : Irr Gal(ℚ/ℚ)) (y : ℝ) :
      (mult r y : ℝ) * ‖P1.fourier r (fun _ => p.signal 1) (P1.center y)‖ ^ 2 = 0 := by
    by_cases hy : mult r y = 0
    · simp [hy]
    · have hz : P1.fourier r (fun _ => p.signal 1) (P1.center y) = 0 := by
        simpa only [P1.fourier, P1.fourierC, h r y hy] using! map_zero r.fourier
      simp [hz]
  simp [ht]

/-- Z has zero packet by the continued Müntz formula. -/
lemma Z_null {p q : Seam} (hq : NoColor q) (hp : Supp R (p.signal 1))
    (hp' : HasDecay 1 p.signal) (hq' : HasDecay 1 q.signal)
    (he : q.signal 1 = Z M (p.signal 1)) : q ∈ nulls Seam := by
  apply energy_null hq
  intro r y hy
  let z := P1.center y - 1/2
  have hz : |(conj z).re| < 1 := by simp [z]
  have hzw : 1/2 - conj z = P1.center y := by
    apply Complex.ext <;> simp [z]
  have hz1 : 1/2 - conj z ≠ 1 := by
    rw [hzw]
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hl : laplace (fun t => q.signal 1 t) (conj z) = 0 := by
    rw [he, formula M hp (fun w hw => hp'.ofReal.laplaceAt hw _) _ hz hz1,
      hzw, Lzero M r y hy, zero_mul]
    rw [← he]
    exact fun w hw => hq'.ofReal.laplaceAt hw _
  have hc := laplace_conj (fun t => q.signal 1 t) z
  rw [hl, map_zero] at hc
  simpa only [Complex.conj_ofReal] using hc

end Muntz
end BSD.P4.Double.CoverM

/-!
# Moving a compact BV seam rightwards via Z; allowance
-/

namespace BSD.P4.Double.CoverM

namespace Muntz

open Real Set P1 P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

variable {I : Type} {u : I → ℝ} {p q : I → Seam} {η : ℝ}

private lemma signal_iff (p q : Seam) (z : TimeAxis) :
    p z = q z ↔ p.signal z.g z.t = q.signal z.g z.t :=
  (mul_right_inj' (exp_ne_zero _)).symm

private lemma cut_Z (hp : CompactBV p) {R : ℝ} (hs : ∀ i g, Supp R ((p i).signal g))
    (M : ℕ) (he : ∀ i, (q i).signal = fun g => Z M ((p i).signal g)) (T : ℝ) :
    CompactBV (fun i => (q i).cut T) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp (T+1+R))
  let r i := ∑ n ∈ Finset.range N, weight M n • (p i).U ⟨log n, 1⟩
  have hr : CompactBV r := CompactBV.sum fun _ _ => (hp.U _).const_smul _
  suffices (fun i => (q i).cut T) = fun i => (r i).cut T by rw [this]; exact hr.cut T
  funext i
  ext z
  by_cases ht : z.t ≤ T+1
  · have hb : q i z = r i z := by
      simp only [signal_iff, he, Z_eq_sum M (hs i z.g) ((exp_le_exp.mpr (add_le_add_left ht R)).trans_lt hN)]
      simp [r, Profile.signal_U]
    simp [hb]
  · have hz (s : Seam) : s.cut T z = 0 := not_ne_iff.mp fun h =>
      ht (le_of_abs_le (Seam.cut_support h).le)
    rw [hz, hz]

lemma transform (hp : CompactBV p) (hc : Controlled u p) {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ i g, Supp R ((p i).signal g)) (hm : ∀ i, (p i).mu = 0) (M : ℕ) [NeZero M] :
    ∃ q : I → Seam, SoftTail u q ∧ (∀ i, (q i).signal = fun g => Z M ((p i).signal g)) ∧
      ∀ i, q i ∈ nulls Seam := by
  have hz (i : I) (g : GQ) : ZeroMoment ((p i).signal g) := by
    unfold ZeroMoment
    simp only [Profile.signal, Profile.bal, ← mul_assoc, ← exp_add, neg_div, neg_add_cancel,
      exp_zero, one_mul, ← mu_eq_slice (hp.nocolor i), hm]
  have hd := (hp.rate hc).decay
  have hp' (i : I) : HasDecay 1 (p i).signal := hd.decay i
  have hb (i : I) := Z_decay M hR (hp' i) (hs i) (hz i)
  let f i g := Z M ((p i).signal g)
  have hf i g h : f i g = f i h := by unfold f; rw [hp.nocolor i g h]
  obtain ⟨F⟩ : Nonempty Level := inferInstance
  let q i := Seam.ofSignal (f i) ⟨F, fun _ _ _ => hf i _ _⟩ ⟨_, by norm_num, (hb i).1⟩
  have he (i : I) : (q i).signal = f i := Seam.signal_ofSignal ..
  have hd' (i : I) : HasDecay (3/2) (q i).signal := by rw [he]; exact (hb i).1
  have hq (i : I) : NoColor (q i) := by rw [NoColor, he]; exact hf i
  refine ⟨q, ⟨hq, ?_, ⟨hd', fun k => ?_⟩, cut_Z hp hs M he⟩, he, fun i =>
    Z_null M (hq i) (hs i _) (hp' i) ((hd' i).mono (by norm_num)) (congrFun (he i) _)⟩
  · obtain ⟨C, hC⟩ := hp.variation
    refine ⟨M * exp (1/2 * (2*R)) * (2 * exp (1/2 * (R+1)) * C), fun i z => ?_⟩
    change _ * |(q i).signal z.g z.t| ≤ _
    rw [he]
    exact Z_half M hR (hs i _) (((hp' i).smooth _).differentiable (by simp)) (hz i _) (hC i _) _
  · refine Seam.expLin_norm_of_le ((ExpLin.const u (ZCost M R)).mul (hd.norm (k+2))) (fun i => ?_)
    change decayNorm _ _ (q i).signal ≤ _
    rw [he]
    exact (hb i).2 _

private lemma Z_cancel {f : ℝ → ℝ} {R : ℝ} (hf : Supp R f)
    {t : ℝ} {N : ℕ} (hN : exp (t+R) ≤ N) :
    Z (primorial N) f t = f t := by
  rw [Z, tsum_eq_single 1]
  · simp [weight]
  intro n hn
  by_contra h
  obtain ⟨⟨hn0, he⟩, -, hn'⟩ := term_range _ hf h
  have hp := Nat.minFac_prime hn
  have hd := hp.dvd_primorial_iff.mpr
    ((Nat.minFac_le (Nat.pos_of_ne_zero hn0)).trans (show n ≤ N by exact_mod_cast hn'.trans hN))
  exact hp.ne_one ((he.of_dvd_left (Nat.minFac_dvd n)).eq_one_of_dvd hd)

lemma can_right_zero (hp : CompactBV p) (hc : Controlled u p) (hm : ∀ i, (p i).mu = 0)
    (hη : 0 < η) {B : ℝ} (hB : 0 ≤ B) : Can u p η (Ici B) := by
  obtain ⟨R', hR'⟩ := hp.support
  let R := |R'|
  have hs (i : I) (g : GQ) : Supp R ((p i).signal g) := fun t ht =>
    (hR' i ⟨t, g⟩ (right_ne_zero_of_mul ht)).trans (le_abs_self _)
  obtain ⟨N, hN⟩ := exists_nat_gt (exp (B+1+R))
  have : NeZero (primorial N) := ⟨(primorial_pos N).ne'⟩
  obtain ⟨q, hq, he, hn⟩ := transform hp hc (abs_nonneg _) hs hm (primorial N)
  refine (((SoftTail.of_compact hp hc).sub hq).can hη hB ?_).packet ?_
  · intro i z hz
    by_contra! ht
    have heq : q i z = p i z := by
      rw [signal_iff, he]
      exact Z_cancel (hs i _) ((exp_le_exp.mpr (add_le_add_left ht.le R)).trans hN.le)
    exact hz (by simp [heq])
  · intro i
    simpa using (nulls Seam).neg_mem (hn i)

lemma can_right (hp : CompactBV p) (hc : Controlled u p)
    (hη : 0 < η) (B : ℝ) : Can u p η (Ioi B) := by
  let T := |B| + 1
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hB : B < T := by dsimp [T]; linarith [le_abs_self B]
  obtain ⟨C, hC⟩ := hp.bound 1
  have hμ (i : I) := (p i).abs_mu_le.trans ((hC i).mu_abs_le (by norm_num))
  let q i := (p i).mu • Seam.bump 0 1
  have hq : CompactBV q := (CompactBV.const (.bump _ _) (Seam.bump_compact ..)).smul hμ
  have hq' : SingleRate (0 : I → ℝ) q := hq.rate ((Controlled.const _ _).seam_smul
    ((ExpLin.const _ _).of_le' hμ))
  apply Can.subset (S := Ici T) _ (fun _ h => hB.trans_le h)
  refine Can.glue ?_ (can_right_uniform u hq' (half_pos hη) T)
  refine can_right_zero (hp.sub hq) (hc.sub hq'.of_uniform.controlled) (fun i => ?_) (half_pos hη) hT
  simp [q, Seam.bump_mu _ zero_lt_one]

private lemma two_sets (hp : CompactBV p) (hc : Controlled u p) (hη : 0 < η) :
    ∃ S : Bool → Set ℝ, Disjoint (S false) (S true) ∧
      (∀ b, Can u p η (S b)) ∧ ∀ b, Can u (fun i => -p i) η (S b) := by
  obtain ⟨T, hT⟩ := can_left hp hc hη
  obtain ⟨T', hT'⟩ := can_left hp.neg hc.neg hη
  refine ⟨fun b => if b then Ioi (max T T') else Iic (max T T'), ?_, ?_, ?_⟩
  · exact disjoint_left.mpr (fun x (hl : x ≤ max T T') hr => not_lt.mpr hl hr)
  · rintro (_|_)
    · exact hT.subset (Iic_subset_Iic.mpr (le_max_left ..))
    · exact can_right hp hc hη _
  · rintro (_|_)
    · exact hT'.subset (Iic_subset_Iic.mpr (le_max_right ..))
    · exact can_right hp.neg hc.neg hη _

variable {p : Ctrl u Seam}

theorem right_impl (hp : CompactBV p) (hη : 0 < η) (B : ℝ) :
    ∃ q : Ctrl u Seam, (∀ i, 0 ≤ q i ∧ NoColor (q i) ∧ q i - p i ∈ nulls Seam ∧
      (∀ z, q i z ≠ 0 → B < z.t) ∧ (q i).mu ≤ η) ∧ Lin u (fun i => (q i).nu) := by
  obtain ⟨q, hq, hn, h⟩ := can_right hp p.controlled hη B
  refine ⟨⟨q, hq.controlled⟩, fun i => ?_, hn⟩
  obtain ⟨a, b, c, d⟩ := h i
  exact ⟨a, hq.nocolor i, b, d, c⟩

theorem switch_impl (hp : CompactBV p) (hη : 0 < η) :
    ∃ t : SwitchPair (Ctrl u Seam), t.Fits p ∧
      (∀ b, SingleRate u (t.plus b) ∧ SingleRate u (t.minus b)) ∧
      (∀ i, mass t.total i ≤ η) ∧ Lin u (mass (P2.rev t.total) : Ctrl u ℝ) := by
  obtain ⟨S, hS, hp, hn⟩ := two_sets hp p.controlled (half_pos (half_pos hη))
  choose r hr lr br using hp
  choose s hs ls bs using hn
  let t : SwitchPair (Ctrl u Seam) :=
    ⟨fun b => ⟨r b, (hr b).controlled⟩, fun b => ⟨s b, (hs b).controlled⟩⟩
  have hmem (b : Bool) (i : I) (z : TimeAxis) (hz : (r b i + s b i) z ≠ 0) : z.t ∈ S b := by
    by_cases h : r b i z = 0
    · exact (bs b i).2.2.2 _ (by simpa [h] using hz)
    · exact (br b i).2.2.2 _ h
  refine ⟨t, ⟨fun b i => (br b i).1, fun b i => (bs b i).1, fun b i => (br b i).2.1,
    fun b i => ?_, fun i z => ?_⟩, fun b => ⟨hr b, hs b⟩, fun i => ?_, ?_⟩
  · change s b i + p i ∈ _
    simpa using (bs b i).2.1
  · exact or_iff_not_imp_left.mpr fun hl =>
      not_ne_iff.mp (fun hr => disjoint_left.mp hS (hmem false i z hl) (hmem true i z hr))
  · change ((r false i + s false i) + (r true i + s true i)).mu ≤ η
    have h b := add_le_add (br b i).2.2.1 (bs b i).2.2.1
    simpa using add_le_add (h false) (h true)
  · change Lin u (fun i => mass (rev ((r false i + s false i) + (r true i + s true i))))
    simp_rw [Seam.mass_rev]
    simpa using ((lr false).add (ls false)).add ((lr true).add (ls true))

end Muntz
end BSD.P4.Double.CoverM

end OAI.NumberTheory.BirchSwinnertonDyer
