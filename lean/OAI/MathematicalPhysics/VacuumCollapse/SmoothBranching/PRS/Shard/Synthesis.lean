module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.Caps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.Decay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Synthesis and estimates near the axis

## Fourier synthesis

We extract the pushed densities for the optical tester analysis.

The label image is in a small part of a unit cell, as is the support of
the prescribed singular part of the density (a compactly cut off transverse
log times a compact axial coefficient, in the contact case).

* The residual tester spectra synthesize by summable envelopes on the
  dual lattice; we give quantitative regularity of such series in terms
  of the envelope. The Fourier difference estimates we have for contact
  imply such envelopes for **weighted** residual densities.
* Expand compactly cut off tests themselves to see that we have recovered
  the pairing against all tests, not just exponentials. For this one
  exchanges a normally convergent series of pullbacks with the tester,
  using the crude, finite-order bound.
* Return to the ultrapower, with a limited-cost regime and an internal
  all-orders regime. In the plain case the pushed density is regular
  (`plain_density`); in the contact case, `Mark.synthesis`, we prepare to
  differentiate off the axis.

## Differentiating near the axis

In the contact case we subtracted the singular term, and have the
localized Fourier series for the residual. For a transverse coordinate
`p`, multiplication by the `j`-th power of `exp(2πi p)-1` (a spatial
weight of order `j`) makes this series `C^j`, by the spectral difference
bounds. Moreover all these weighted functions have limited jets,
changing infinitesimally when we move by an infinitesimal amount to the
axis. We explain the bookkeeping that then bounds the derivatives of
the series itself: at a point off the axis with `p` a dominant coordinate,
the weight of order `j` times any derivative of positive order ≤ `j` is
limited, and infinitesimal at infinitesimal distance. In particular
there is no loss of a small power or log.

`Mark.density` completes the Fourier result including contact estimates,
for data satisfying the finite reserve and optical cap hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped Extensions.Matrix

open Set Filter WJ Ultra Metric MeasureTheory
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed FastComplex

sb_fix_matrix

section
open SmoothBranching.Extensions

open Micro (freq Λ)

/-! ## Normally converging differentiated series -/

section

variable {α E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {U : Set E} {u : α → ℝ} {f : α → E → F}

structure Normal (k : ℕ) (U : Set E) (u : α → ℝ) (f : α → E → F) : Prop where
  sum : Summable u
  cd : ∀ i, ∀ x ∈ U, ContDiffAt ℝ k (f i) x
  bound : ∀ i, ∀ x ∈ U, jnorm k (f i) x ≤ u i

namespace Normal

lemma norm_le (h : Normal k U u f) (i) (x) (hx : x ∈ U) : ‖f i x‖ ≤ u i :=
  (norm_le_jnorm ..).trans (h.bound i x hx)

lemma subseries (h : Normal k U u f) (s : α → Prop) :
    Normal k U (fun i : Subtype s => u i) (fun i => f i) where
  sum := h.sum.subtype _
  cd i := h.cd i
  bound i := h.bound i

lemma lower (h : Normal (k+1) U u f) :
    Normal k U u (fun i => fderiv ℝ (f i)) where
  sum := h.sum
  cd i x hx := (h.cd i x hx).fderiv_right (by simp)
  bound i x hx := jnorm_fderiv_le.trans (h.bound i x hx)

variable [CompleteSpace F] {x : E}

lemma summable (h : Normal k U u f) (hx : x ∈ U) : Summable (fun i => f i x) :=
  h.sum.of_norm_bounded fun i => h.norm_le i x hx

omit [CompleteSpace F] in
lemma tsum_le (h : Normal k U u f) (hx : x ∈ U) :
    ‖∑' i, f i x‖ ≤ ∑' i, u i :=
  tsum_of_norm_bounded h.sum.hasSum fun i => h.norm_le i x hx

lemma deriv (h : Normal (k+1) U u f) (ho : IsOpen U) (hx : x ∈ U) :
    HasFDerivAt (fun x => ∑' i, f i x) (∑' i, fderiv ℝ (f i) x) x := by
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp ho x hx
  exact hasFDerivAt_tsum_of_isPreconnected h.sum isOpen_ball
    (convex_ball ..).isPreconnected
    (fun i y hy => ((h.cd i y (hs hy)).differentiableAt (by simp)).hasFDerivAt)
    (fun i y hy => h.lower.norm_le i y (hs hy))
    (mem_ball_self hr) (h.summable hx) (mem_ball_self hr)

lemma smooth (h : Normal k U u f) (ho : IsOpen U) :
    ContDiffOn ℝ k (fun x => ∑' i, f i x) U := by
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_tsum
      (fun i x hx => (h.cd i x hx).continuousAt.continuousWithinAt) h.sum h.norm_le
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
    exact ⟨fun x hx => (h.deriv ho hx).differentiableAt.differentiableWithinAt, by simp,
      (ih h.lower).congr fun x hx => (h.deriv ho hx).fderiv⟩

lemma jet (h : Normal k U u f) (ho : IsOpen U) (hx : x ∈ U) :
    jnorm k (fun x => ∑' i, f i x) x ≤ ∑' i, u i := by
  induction k generalizing F with
  | zero => rw [jnorm_zero]; exact h.tsum_le hx
  | succ k ih =>
    have e := (ho.eventually_mem hx).mono fun _ hy => (h.deriv ho hy).fderiv
    rw [jnorm_succ', jnorm_congr e]
    exact max_le (h.tsum_le hx) (ih h.lower)

end Normal
end

variable {Θ I : Type} [Fintype I]

/-! ## Pairing a series with a weak solution -/

variable {n k d : ℕ} {C : ℝ}

section

variable {α : Type} {K : Set (V 4)} {w : Functional I} {f : α → Field I}
  {u : α → ℝ}

lemma Crude.exchange (h : Crude d C K w)
    (hn : Normal d univ u f) (hf : ∀ i, Test K (f i))
    {g} (hg : Test K g) (e : ∀ x, HasSum (fun i => f i x) (g x)) :
    HasSum (fun i => w (f i)) (w g) := by
  change Tendsto (fun s : Finset α => ∑ i ∈ s, w (f i)) atTop (𝓝 (w g))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun s => (∑' i : {x // x ∉ s}, u i) * C)
    (fun _ => norm_nonneg _) (fun s => ?_) ?_
  · obtain ⟨t, eq⟩ := h.linear.sum hf s
    rw [norm_sub_rev, ← eq, ← h.linear.sub hg t]
    refine h.scale (hg.sub t) (fun x => ?_)
    have tail : g - ∑ i ∈ s, f i = fun y => ∑' i : {x // x ∉ s}, f i y := by
      funext y
      rw [Pi.sub_apply, Finset.sum_apply, ← (e y).tsum_eq,
        ← (e y).summable.sum_add_tsum_subtype_compl s, add_sub_cancel_left]
    rw [tail]
    exact (hn.subseries _).jet isOpen_univ (mem_univ _)
  · simpa only [zero_mul] using (tendsto_tsum_compl_atTop_zero u).mul_const C

end

/-! ## Summable envelopes -/

lemma summable_bracket (hk : n < k) :
    Summable (fun p : Λ n => (bracket (freq p) ^ k)⁻¹) := by
  refine Summable.of_nonneg_of_le (fun p => inv_nonneg.mpr (pow_nonneg (bracket_pos _).le _))
    (fun p => ?_)
    ((Micro.summable_sob (n := n) (s := -(k : ℝ))
      (neg_lt_neg (by exact_mod_cast hk))).mul_left ((1 + n : ℝ)^k))
  let q := freq p
  have h : Micro.brk q ≤ (1 + n) * bracket q := by
    apply (Micro.brk_le _).trans
    rw [Fintype.card_fin, bracket]
    nlinarith [norm_nonneg q]
  change (bracket q ^ k)⁻¹ ≤ (1 + n : ℝ)^k * Micro.brk q ^ (-(k : ℝ))
  have hp := bracket_pos q
  have hq := Micro.brk_pos q
  rw [Real.rpow_neg hq.le, Real.rpow_natCast]
  field_simp
  simpa only [mul_pow, mul_comm] using pow_le_pow_left₀ hq.le h k

lemma summable_tariff : Summable (fun p : Λ 3 => tariff 0 (freq p)) := by
  let e (p : Λ 3) : Λ 2 × Λ 1 := (fun i => p i.succ, fun _ => p 0)
  have he : Function.Injective e := by
    intro p q h
    funext i
    exact Fin.cases (congrFun (congrArg Prod.snd h) 0)
      (fun j => congrFun (congrArg Prod.fst h) j) i
  have pos (n k : ℕ) : 0 ≤ fun p : Λ n => (bracket (freq p) ^ k)⁻¹ :=
    fun _ => inv_nonneg.mpr (pow_nonneg (bracket_pos _).le _)
  apply Summable.of_nonneg_of_le (fun p => (tariff_pos ..).le) _ <|
    ((summable_bracket (by decide : 2 < 3)).mul_of_nonneg
      (summable_bracket (by decide : 1 < 2)) (pos _ _) (pos _ _)).comp_injective he
  intro p
  have w : bracket (freq (e p).2) ≤ bracket (freq p 0) :=
    add_le_add le_rfl ((pi_norm_le_iff_of_nonneg (abs_nonneg (freq p 0))).mpr fun _ => le_rfl)
  have g : bracket (freq (e p).1) ≤ bracket (freq p) :=
    add_le_add le_rfl (norm_sp_le (freq p))
  exact mul_le_mul
    (inv_anti₀ (pow_pos (bracket_pos _) _) (pow_le_pow_left₀ (bracket_pos _).le g 3))
    (inv_anti₀ (pow_pos (bracket_pos _) _) (pow_le_pow_left₀ (bracket_pos _).le w 2))
    (inv_nonneg.mpr (pow_nonneg (bracket_pos _).le _))
    (pos _ _ _)

lemma osc_bound (k) (p : Λ n) (y) :
    jnorm k (Micro.osc p) y ≤ max 1 (n : ℝ) ^ k * bracket (freq p) ^ k := by
  conv_rhs => lhs; arg 1; arg 2; rw [← Fintype.card_fin n]
  apply jnorm_le_of_pds (Micro.contDiff_osc p).contDiffAt
  intro l hl
  rw [Micro.pds_osc, norm_mul, Micro.norm_osc, mul_one]
  exact (Micro.norm_diffWord ..).trans
    ((pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (bracket_one _) hl))

section

/-- Reconstruct the periodic series from spectral data sampled on the lattice.
The input convention is **plus** sign for computing the data; thus
reconstruction uses minus. -/
def series (f : V n → Θ → ℂ) (z : Θ × V n) : ℂ :=
  ∑' p : Λ n, f (freq p) z.1 * Micro.osc (-p) z.2

variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- A summable spectral envelope after paying for `k` derivatives. -/
structure Envelope (k : ℕ) (B : Set Θ) (u : Λ n → ℝ) (f : V n → Θ → ℂ) : Prop where
  sum : Summable u
  rate : ∀ p, ∀ θ ∈ B, RateAt k (u p / bracket (freq p) ^ k) (f (freq p)) θ

variable {B : Set Θ}

lemma Rapid.envelope {f : V n → Θ → ℂ} (h : Rapid k B C f) (hn : n < 8) :
    Envelope k B (fun p => C * (bracket (freq p) ^ 8)⁻¹) f where
  sum := (summable_bracket hn).mul_left C
  rate p θ ht := by
    simpa only [power, Nat.add_comm k 8, pow_add, mul_inv, div_eq_mul_inv, mul_assoc]
      using h (freq p) θ ht

lemma DiffRate.envelope {f : V 3 → Θ → ℂ} {l : ℕ} {v : V 3}
    (h : DiffRate k B l v C f) (hl : l ≤ k) :
    Envelope l B (fun p => C * tariff 0 (freq p)) (diff v f l) where
  sum := summable_tariff.mul_left C
  rate p θ ht := by
    have g := h (freq p) θ ht
    refine ⟨g.cd.of_le (by exact_mod_cast hl), (jnorm_mono hl).trans (g.bound.trans ?_)⟩
    exact le_of_eq (by
      simp only [tariff, Nat.zero_add, pow_add, mul_inv, div_eq_mul_inv]
      ring)

namespace Envelope

variable {u : Λ n → ℝ} {f : V n → Θ → ℂ} {θ : Θ}

lemma coefficients (h : Envelope k B u f) (ht : θ ∈ B) :
    Summable (fun p => f (freq p) θ) := by
  refine h.sum.of_norm_bounded fun p => ?_
  have g := (norm_le_jnorm ..).trans (h.rate p θ ht).bound
  exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (bracket_one _))).trans
    ((le_div_iff₀ (pow_pos (bracket_pos _) _)).mp g)

lemma pull_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E} (L : E →L[ℝ] F) (h : ∀ y, ‖L y‖ ≤ ‖y‖)
    {g : F → ℂ} (hg : ContDiffAt ℝ k g (L x)) :
    jnorm k (fun y => g (L y)) x ≤ jnorm k g (L x) := by
  have b := jnorm_comp_clm L hg
  rwa [max_eq_left (L.opNorm_le_bound zero_le_one (by simpa)), one_pow, one_mul] at b

def major (k : ℕ) (u : Λ n → ℝ) (p : Λ n) :=
  (2 ^ k * max 1 (n : ℝ) ^ k) * u p

lemma normal (h : Envelope k B u f) :
    Normal k (B ×ˢ univ) (major k u)
      (fun p z => f (freq p) z.1 * Micro.osc (-p) z.2) := by
  refine ⟨h.sum.mul_left _, fun p z hz => ?_, fun p z hz => ?_⟩
  · exact ((h.rate p z.1 hz.1).cd.fun_comp z contDiffAt_fst).mul
      ((Micro.contDiff_osc _).contDiffAt.fun_comp z contDiffAt_snd)
  have g := h.rate p z.1 hz.1
  have e : ContDiffAt ℝ k (Micro.osc (-p)) z.2 := (Micro.contDiff_osc _).contDiffAt
  have b := (pull_le (x := z) (.snd ..) (fun y => le_max_right ..) e).trans
    (osc_bound _ _ _)
  rw [Micro.freq_neg, bracket, norm_neg] at b
  have a := (pull_le (x := z) (.fst ..) (fun y => le_max_left ..) g.cd).trans g.bound
  refine (jnorm_mul (g.cd.fun_comp z contDiffAt_fst) (e.fun_comp z contDiffAt_snd)).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left a (by positivity)) b (jnorm_nonneg ..)
      (mul_nonneg (by positivity) ((jnorm_nonneg ..).trans a))).trans ?_)
  have hp := bracket_pos (freq p)
  exact le_of_eq (by unfold major; rw [← bracket]; field_simp)

lemma smooth (h : Envelope k B u f) (ho : IsOpen B) :
    ContDiffOn ℝ k (series f) (B ×ˢ univ) :=
  h.normal.smooth (ho.prod isOpen_univ)

lemma jet (h : Envelope k B u f) (ho : IsOpen B)
    {z : Θ × V n} (hz : z.1 ∈ B) :
    jnorm k (series f) z ≤ ∑' p, major k u p :=
  h.normal.jet (ho.prod isOpen_univ) ⟨hz, trivial⟩

def modTerm (k : ℕ) (u : Λ n → ℝ) (y : V n) (p : Λ n) : ℝ :=
  2 ^ k * |major k u p| * ‖Micro.osc (-p) y - 1‖

def modulus (k : ℕ) (u : Λ n → ℝ) (y : V n) : ℝ :=
  ∑' p, modTerm k u y p

lemma modTerm_bound {k} (u : Λ n → ℝ) (y : V n) (p : Λ n) :
    ‖modTerm k u y p‖ ≤ 2 ^ k * |major k u p| * 2 := by
  rw [modTerm, Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans _) (by positivity)
  rw [Micro.norm_osc, norm_one, one_add_one_eq_two]

lemma modTerm_envelope {k} (h : Summable u) :
    Summable (fun p => 2 ^ k * |major k u p| * 2) :=
  (((show Summable (major k u) from h.mul_left _).abs).mul_left _).mul_right _

lemma modulus_small (k) (h : Summable u) :
    Tendsto (modulus k u) (𝓝 0) (𝓝 0) := by
  have c : Continuous (modulus k u) :=
    continuous_tsum (fun p => continuous_const.mul
      (((Micro.continuous_osc _).sub continuous_const).norm)) (modTerm_envelope h)
      (fun p y => modTerm_bound u y p)
  simpa [modulus, modTerm] using c.tendsto 0

lemma translate (h : Envelope k B u f) (ho : IsOpen B) (y : V n)
    {z : Θ × V n} (hz : z.1 ∈ B) :
    jnorm k (fun q => series f (q.1, q.2 + y) - series f q) z ≤ modulus k u y := by
  let F (p : Λ n) (q : Θ × V n) := f (freq p) q.1 * Micro.osc (-p) q.2
  let G (p : Λ n) (q : Θ × V n) := F p q * (Micro.osc (-p) y - 1)
  have g : Normal k (B ×ˢ univ) (modTerm k u y) G := by
    refine ⟨(modTerm_envelope h.sum).of_norm_bounded (modTerm_bound u y),
      fun p q hq => (h.normal.cd p q hq).mul contDiffAt_const, fun p q hq => ?_⟩
    refine (jnorm_mul (h.normal.cd p q hq)
      (contDiffAt_const (c := Micro.osc (-p) y - 1))).trans ?_
    rw [jnorm_const, modTerm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((h.normal.bound p q hq).trans (le_abs_self _)) (by positivity)) (norm_nonneg _)
  have e : (fun q => series f (q.1, q.2 + y) - series f q) =ᶠ[𝓝 z] fun q => ∑' p, G p q := by
    filter_upwards [continuous_fst.continuousAt (ho.mem_nhds hz)] with q hq
    rw [series, series, ← (h.normal.summable (x := (q.1, q.2 + y)) ⟨hq, trivial⟩).tsum_sub
      (h.normal.summable (x := q) ⟨hq, trivial⟩)]
    refine tsum_congr fun p => ?_
    simp only [G, F, Micro.osc_at_add]
    ring
  rw [jnorm_congr e]
  exact g.jet (ho.prod isOpen_univ) ⟨hz, trivial⟩

end Envelope
end

lemma series_summable {f : V n → Θ → ℂ} {θ}
    (h : Summable (fun p => f (freq p) θ)) (y) :
    Summable (fun p => f (freq p) θ * Micro.osc (-p) y) :=
  .of_norm (by simpa using h.norm)

lemma series_diff {f : V n → Θ → ℂ} (a : Λ n) (l : ℕ) (z : Θ × V n)
    (h : Summable (fun p => f (freq p) z.1)) :
    series (diff (freq a) f l) z = (Micro.osc a z.2 - 1) ^ l * series f z := by
  let F m p := diff (freq a) f m (freq p) z.1 * Micro.osc (-p) z.2
  let A m := (Micro.osc a z.2 - 1) ^ m * series f z
  suffices HasSum (F l) (A l) from this.tsum_eq
  induction l with
  | zero =>
    simpa only [F, A, pow_zero, one_mul, diff, series] using (series_summable h z.2).hasSum
  | succ l ih =>
    have eq : F (l+1) = (fun p => F l (p+a) * Micro.osc a z.2 - F l p) := by
      funext p
      have e : Micro.osc (-(p+a)) z.2 * Micro.osc a z.2 = Micro.osc (-p) z.2 := by
        rw [← Micro.osc_add, show -(p+a) + a = -p by abel]
      simp only [F, Micro.freq_add, diff, Pi.sub_apply]
      rw [sub_mul, mul_assoc _ _ (Micro.osc a z.2), e]
    rw [eq, show A (l+1) = A l * Micro.osc a z.2 - A l by
      unfold A; rw [pow_succ]; ring]
    have g := (Equiv.addRight a).hasSum_iff.mpr ih
    exact (g.mul_right (Micro.osc a z.2)).sub ih

/-! ## Fast expansion of a smooth compact test -/

lemma analyze_bound {g : V n → ℂ} (hp : Micro.TPer g) (hg : ContDiff ℝ ∞ g) (m : ℕ) :
    ∃ C : ℝ, ∀ p, bracket (freq p) ^ m * ‖Micro.analyze g p‖ ≤ C := by
  induction m generalizing g with
  | zero =>
    refine ⟨∫ y, ‖g y‖ ∂Micro.tvol, fun p => ?_⟩
    rw [pow_zero, one_mul]
    exact Micro.norm_analyze_le (Micro.integrable_tvol hg.continuous) p
  | succ m ih =>
    obtain ⟨C, h⟩ := ih hp hg
    choose D hd using fun i => ih (hp.pd i) (hg.pd i (by simp))
    obtain ⟨M, hm⟩ := Finite.exists_le D
    refine ⟨C + |M|, fun p => ?_⟩
    let X := bracket (freq p) ^ m * ‖Micro.analyze g p‖
    have pos : 0 ≤ X := mul_nonneg (pow_nonneg (bracket_pos _).le _) (norm_nonneg _)
    have b : ‖X • freq p‖ ≤ |M| := by
      refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
      have d := hd i p
      rw [Micro.analyze_pd hp (hg.of_le (by simp)) i, Micro.diffOp_apply] at d
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        mul_comm ‖freq p i‖, ← mul_assoc] at d
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg pos]
      exact d.trans ((hm i).trans (le_abs_self _))
    rw [norm_smul, Real.norm_of_nonneg pos, mul_comm] at b
    rw [pow_succ', mul_assoc]
    change (1 + ‖freq p‖) * X ≤ _
    rw [add_mul, one_mul]
    exact add_le_add (h p) b

section

variable {φ : V n → ℂ}

lemma fast (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (m : ℕ) :
    Summable (fun p => bracket (freq p) ^ m * ‖Micro.ft φ (freq p)‖) := by
  obtain ⟨C, h⟩ := analyze_bound (Micro.tper_periodSum φ)
    (Micro.contDiff_periodSum hs hc) (m+(n+1))
  refine Summable.of_nonneg_of_le (fun p =>
    mul_nonneg (pow_nonneg (bracket_pos _).le _) (norm_nonneg _)) (fun p => ?_)
    ((summable_bracket n.lt_succ_self).mul_left C)
  have g := h p
  rw [Micro.analyze_periodSum (hc.continuous.integrable_of_hasCompactSupport hs),
    pow_add, mul_right_comm] at g
  rwa [← div_eq_mul_inv, le_div_iff₀ (pow_pos (bracket_pos _) _)]

lemma ft_summable (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    Summable (fun p => Micro.ft φ (freq p)) :=
  .of_norm (by simpa using fast hc hs 0)

lemma ball_series (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    {a : V n} (hb : Function.support φ ⊆ closedBall a (1/2)) {y} (hy : y ∈ ball a (1/2)) :
    HasSum (fun p => Micro.osc p y * Micro.ft φ (freq p)) (φ y) := by
  have h := Micro.hasSum_synth (ft_summable hc hs) y
  rwa [Micro.synth_ft_period hs hc.continuous (ft_summable hc hs),
    Micro.periodSum_eqOn_ball hb hy] at h

/-! ## Integrated series -/

lemma oscs_pair (r : Λ n → Λ n) {c : Λ n → ℂ} (hc : Summable c)
    {g : V n → ℂ} (hg : Integrable g)
    {v : V n → ℂ}
    (hv : ∀ y, g y ≠ 0 → HasSum (fun p => Micro.osc (r p) y * c p) (v y)) :
    HasSum (fun p => (∫ y, Micro.osc (r p) y * g y) * c p)
      (∫ y, v y * g y) := by
  let F p y := Micro.osc (r p) y * g y * c p
  have i p : Integrable (F p) :=
    (Micro.integrable_osc_mul hg _).mul_const _
  have s : Summable (fun p => ∫ y, ‖F p y‖) := by
    simp only [F, norm_mul, Micro.norm_osc, one_mul, integral_mul_const]
    exact hc.norm.mul_left _
  have h := hasSum_integral_of_summable_integral_norm i s
  have e y : (∑' p, F p y) = v y * g y := by
    by_cases z : g y = 0
    · simp [F, z]
    rw [← (hv y z).tsum_eq, ← tsum_mul_right]
    exact tsum_congr fun _ => mul_right_comm ..
  simp_rw [e] at h
  simpa only [F, integral_mul_const] using h

/-! ## Series after pullback to test space -/

section

variable {L : V 4 → V n} {χ : Field I} {U K : Set (V 4)} {a : V n}

def paste (L : V 4 → V n) (χ : Field I) (φ : V n → ℂ) (x : V 4) : I → ℂ :=
  φ (L x) • χ x

lemma paste_test (hl : ∀ x ∈ U, ContDiffAt ℝ ∞ L x) (ht : Test U χ)
    (hc : ContDiff ℝ ∞ φ) : Test U (paste L χ φ) :=
  ht.smul_func fun x hx => hc.contDiffAt.fun_comp x (hl x hx)

/-- Uniform `C^d` cost of pulling back a scalar test on label space
and multiplying by `χ`. -/
lemma paste_cost (hu : IsCompact U)
    (hl : ∀ x ∈ U, ContDiffAt ℝ ∞ L x) (ht : Test U χ) (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ φ : V n → ℂ, ContDiff ℝ ∞ φ →
      ∀ x, jnorm d (paste L χ φ) x ≤ B * jnorm d φ (L x) := by
  let M : ℂ →L[ℝ] (I → ℂ) →L[ℝ] (I → ℂ) := .lsmul ℝ ℂ
  let b x := ‖M‖ * (2 ^ d * (d.factorial * max 1 (jnorm d L x) ^ d) * jnorm d χ x)
  have cd x hx := (hl x hx).of_le (finite_le d)
  have c : ContinuousOn b U := by
    intro x hx
    have h := (cd x hx).continuousAt_jnorm
    have g := (ht.cd.of_le (finite_le d)).continuous_jnorm
    apply ContinuousAt.continuousWithinAt
    unfold b; fun_prop
  obtain ⟨B, hb⟩ := hu.exists_bound_of_continuousOn c
  refine ⟨|B|, abs_nonneg _, fun φ hc x => ?_⟩
  by_cases hx : x ∈ U
  · have le : b x ≤ |B| := (le_abs_self _).trans ((hb x hx).trans (le_abs_self _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right le (jnorm_nonneg ..))
    have g := (hc.of_le (finite_le d)).contDiffAt (x := L x)
    refine (jnorm_bilinear M (g.comp x (cd x hx))
      (ht.cd.of_le (finite_le d)).contDiffAt).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (jnorm_comp g (cd x hx)) (by positivity))
      (jnorm_nonneg ..)) (norm_nonneg _)).trans ?_
    exact le_of_eq (by unfold b; ring)
  · rw [jnorm_congr ((paste_test hl ht hc).vanishes hx), jnorm_zero_fun]
    exact mul_nonneg (abs_nonneg _) (jnorm_nonneg ..)

lemma reading_series {w : Functional I} (hw : Crude d C K w)
    (hu : IsCompact U) (huk : U ⊆ K)
    (hl : ∀ x ∈ U, ContDiffAt ℝ ∞ L x) (ht : Test U χ)
    (hm : MapsTo L U (ball a (1/2)))
    (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hb : Function.support φ ⊆ closedBall a (1/2)) :
    HasSum (fun p => w (paste L χ (Micro.osc p)) * Micro.ft φ (freq p))
      (w (paste L χ φ)) := by
  let v p := Micro.osc p * (fun _ => Micro.ft φ (freq p))
  have dv p : ContDiff ℝ ∞ (v p) := (Micro.contDiff_osc _).mul contDiff_const
  obtain ⟨B, bp, b⟩ := paste_cost hu hl ht d
  let u p := B * (2^d * (max 1 (n : ℝ) ^ d * bracket (freq p) ^ d)
    * ‖Micro.ft φ (freq p)‖)
  have f p := (paste_test hl ht (dv p)).mono huk
  have hn : Normal d univ u (fun p => paste L χ (v p)) := by
    refine ⟨?_, fun p _ _ => ((f p).cd.of_le (finite_le d)).contDiffAt, fun p x _ => ?_⟩
    · simp only [u, mul_assoc]
      exact (((fast hc hs d).mul_left _).mul_left _).mul_left _
    · refine (b (v p) (dv p) x).trans (mul_le_mul_of_nonneg_left
        ((jnorm_mul (Micro.contDiff_osc p).contDiffAt
          (contDiffAt_const (c := Micro.ft φ (freq p)))).trans ?_) bp)
      rw [jnorm_const]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (osc_bound d p _) (by positivity)) (norm_nonneg _)
  have e x : HasSum (fun p => paste L χ (v p) x) (paste L χ φ x) := by
    by_cases hx : x ∈ U
    · exact (ball_series hc hs hb (hm hx)).smul_const _
    · simp [paste, ht.off hx]
  have sum := hw.exchange hn f ((paste_test hl ht hc).mono huk) e
  have q p : w (paste L χ (Micro.osc p)) * Micro.ft φ (freq p) =
      w (paste L χ (v p)) := by
    rw [mul_comm, ← smul_eq_mul,
      ← hw.linear.smul ((paste_test hl ht (Micro.contDiff_osc p)).mono huk)]
    refine congrArg w (funext fun x => ?_)
    rw [Pi.smul_apply, paste, paste, smul_smul, mul_comm]
    rfl
  simp_rw [q]
  exact sum

end

/-! ## Reconstructing pushed densities -/

def cell (a : V n) : ContDiffBump a := ⟨1/4, 1/3, by norm_num, by norm_num⟩

/-- Localize the reconstructed series well inside a unit cell. -/
def localSum (a : V n) (f : V n → Θ → ℂ) (z : Θ × V n) : ℂ :=
  cell a z.2 • series f z

/-- Split the Fourier data into a given model function in the cell, and
a residual spectrum (which should be summable on the lattice). -/
structure Split (a : V n) (f : V n → ℂ) (model : V n → ℂ) (res : V n → ℂ) : Prop where
  integrable : Integrable model
  localize : Function.support model ⊆ closedBall a (1/4)
  eqn : ∀ q, f q = (∫ y, cis 1 (q ⬝ᵥ y) * model y) + res q

variable {a : V n} {θ : Θ} {f : V n → Θ → ℂ} {M r : V n → ℂ}

lemma localSum_integrable (h : Continuous (sectionAt θ (series f))) (a : V n) :
    Integrable (sectionAt θ (localSum a f)) :=
  ((cell a).continuous.smul h).integrable_of_hasCompactSupport
    ((cell a).hasCompactSupport.smul_right (f' := sectionAt θ (series f)))

lemma cis_eq (p : Λ n) (y : V n) : cis 1 (freq p ⬝ᵥ y) = Micro.osc p y := by
  simp [cis, osc, Micro.osc, Micro.cis]

lemma ft_eq (p : Λ n) (φ : V n → ℂ) :
    Micro.ft φ (freq p) = ∫ y, Micro.osc (-p) y * φ y := by
  simp [Micro.ft, Micro.osc]

lemma int_test {g : V n → ℂ} (hg : Integrable g) (ht : Test univ φ) :
    Integrable (fun y => g y * φ y) := by
  obtain ⟨C, h⟩ := ht.cd.continuous.bounded_above_of_compact_support ht.compact
  exact hg.mul_bdd ht.cd.continuous.aestronglyMeasurable (.of_forall h)

lemma inside_cell : closedBall a (1/4) ⊆ ball a (1/2) :=
  closedBall_subset_ball (by norm_num)

lemma split_pair (hn : Split a r M (fun q => f q θ))
    (hs : Summable (fun p => f (freq p) θ)) (hi : Integrable (sectionAt θ (localSum a f)))
    (ht : Test univ φ)
    (ψ : V n → ℂ) (hp : Test (closedBall a (1/2)) ψ)
    (cut : ∀ y, ψ y = cell a y • φ y) :
    HasSum (fun p => r (freq p) * Micro.ft ψ (freq p))
      (∫ y, (M y + localSum a f (θ, y)) * φ y) := by
  have model :
      HasSum (fun p => (∫ y, Micro.osc p y * M y) * Micro.ft ψ (freq p))
        (∫ y, φ y * M y) := by
    refine oscs_pair id (ft_summable hp.cd hp.compact) hn.integrable (fun y hy => ?_)
    have g := ball_series hp.cd hp.compact ((subset_tsupport ψ).trans hp.supp)
      (inside_cell (hn.localize hy))
    rwa [cut, (cell a).one_of_mem_closedBall (hn.localize hy), one_smul] at g
  have res :
      HasSum (fun p => Micro.ft ψ (freq p) * f (freq p) θ)
        (∫ y, series f (θ, y) * ψ y) := by
    simp_rw [ft_eq]
    refine oscs_pair _ hs (hp.cd.continuous.integrable_of_hasCompactSupport hp.compact)
      (fun y _ => ?_)
    simpa only [mul_comm, series] using (series_summable hs y).hasSum
  simp_rw [hn.eqn, cis_eq, add_mul]
  rw [integral_add (int_test hn.integrable ht) (int_test hi ht)]
  have e y : series f (θ, y) * ψ y = localSum a f (θ, y) * φ y := by
    rw [cut, localSum, mul_smul_comm, smul_mul_assoc]
  simp_rw [e] at res
  simp_rw [show ∀ y, φ y * M y = M y * φ y from fun _ => mul_comm _ _] at model
  simp_rw [show ∀ p, Micro.ft ψ (freq p) * f (freq p) θ = _ from fun _ => mul_comm _ _] at res
  exact model.add res

omit [Fintype I] in
lemma tone_lattice (s : Data Θ I n) (p : Λ n) (θ) :
    s.tone (freq p) θ =
      s.w θ (paste (sectionAt θ s.label) (sectionAt θ s.χ) (Micro.osc p)) := by
  refine congrArg (s.w θ) (funext fun x => ?_)
  simp only [sectionAt, paste, twist, Optics.phase, cis_eq]

variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  {s : Data Θ I n} {fr : Frame Θ} {m : ℕ} {u : Λ n → ℝ}

/-- We split off an integrable model from the pushed tester, given
a split on the spectral side. Then the remaining spectrum,
synthesized periodically and cut off, gives exactly the residual density. -/
theorem reconstruct (ready : s.Ready fr k d C)
    (fit : FitsCell fr a s.label)
    {model : Θ × V n → ℂ}
    (hn : ∀ θ ∈ fr.B, Split a (fun q => s.tone q θ) (sectionAt θ model) (fun q => f q θ))
    (hs : Envelope m fr.B u f) :
    s.Carries fr.B (model + localSum a f) := by
  intro θ hθ
  have cont : Continuous (sectionAt θ (series f)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (((hs.smooth fr.open_B).continuousOn.continuousAt
        ((fr.open_B.prod isOpen_univ).mem_nhds (show (θ, y) ∈ _ from ⟨hθ, trivial⟩))).comp
          (continuousAt_const.prodMk continuousAt_id))
  have i := localSum_integrable cont a
  have note := hn θ hθ
  refine ⟨note.integrable.add i, fun φ ht => ?_⟩
  let ψ y := cell a y • φ y
  have hp : Test (closedBall a (1/2)) ψ :=
    ⟨(cell a).contDiff.smul ht.cd,
      (cell a).hasCompactSupport.smul_right (f' := φ), by
        refine (tsupport_smul_subset_left (cell a) φ).trans ?_
        rw [ContDiffBump.tsupport_eq]
        exact closedBall_subset_closedBall (by norm_num [cell])⟩
  have map := fit θ hθ
  have h := fr.BP (subset_closure hθ)
  have ha := fr.PA h
  have hw := ready.estimate.crude fr.work ha (ready.linear θ ha)
  have test : Test fr.U (sectionAt θ s.χ) :=
    test_of_compact fr.launch (fun x hx =>
      cd_section (ready.cutoff.cd (θ, x) ⟨h, hx⟩))
      ((subset_tsupport _).trans (ready.supp θ h))
  have read := reading_series hw fr.launch fr.UK
    (L := sectionAt θ s.label)
    (fun x hx => cd_section (ready.label.cd (θ, x) ⟨h, hx⟩)) test
    (map.mono_right inside_cell) hp.cd hp.compact ((subset_tsupport ψ).trans hp.supp)
  have pair := split_pair note (hs.coefficients hθ) i ht ψ hp (fun _ => rfl)
  simp_rw [tone_lattice] at pair
  refine Eq.trans (congrArg (s.w θ) (funext fun x => ?_)) (read.unique pair)
  change φ (sectionAt θ s.label x) • sectionAt θ s.χ x =
    (cell a (sectionAt θ s.label x) • φ (sectionAt θ s.label x)) • sectionAt θ s.χ x
  by_cases hx : x ∈ fr.U
  · rw [(cell a).one_of_mem_closedBall (map hx), one_smul]
  · rw [test.off hx, smul_zero, smul_zero]

/-! ## Returning to the limited-jet scale -/

lemma tame_localSum {f : Hy (V n → Θ → ℂ)} {B : Set Θ}
    (lo : Ev (Envelope k B u f))
    (hi : Ev (∀ l, ∃ v, Envelope l B v f)) (ho : IsOpen B)
    (a : V n) : Tame k (B ×ˢ univ) (localSum a f) := by
  have reg : Ev (ContDiffOn ℝ ∞ (series f) (B ×ˢ univ)) := by
    filter_upwards [hi] with _ h
    exact contDiffOn_infty.mpr fun l =>
      let ⟨_, hl⟩ := h l
      hl.smooth ho
  refine tame_iff.mpr fun z hz => ?_
  have fee : Fee k (series f) z :=
    ⟨(reg.and hz).mono fun ⟨g, h⟩ => g.contDiffAt ((ho.prod isOpen_univ).mem_nhds h),
     .trans (.of_le (.of_forall (jnorm_nonneg ..))
       ((lo.and hz).mono fun ⟨g, h⟩ => g.jet ho h.1)) (.const _)⟩
  exact (Fee.of_compactSupport (cell a).hasCompactSupport
    (cell a).contDiff z.2).right.smul fee

/-- No contact: controlled smooth pushforward, given adequate reserves. -/
public theorem plain_density [FiniteDimensional ℝ Θ] {s : Hy (Data Θ I n)}
    (hn : n < 8)
    (res : Reserve k d (s.Plain fr))
    (fit : Ev (FitsCell fr a s.label)) :
    ∃ F : Hy (Θ × V n → ℂ),
      Tame k (fr.B ×ˢ univ) F ∧ Ev (s.Carries fr.B F) := by
  obtain ⟨C, G, pos, low⟩ := res.low
  obtain ⟨L, -, est⟩ := plain_estimate (I := I) (n := n) fr k d C G pos
  have sc : Ev (Envelope k fr.B (fun p => L * (bracket (freq p) ^ 8)⁻¹) s.tone) :=
    low.mono fun h => (est s h).envelope hn
  refine ⟨localSum a s.tone, tame_localSum sc ?_ fr.open_B a, ?_⟩
  · filter_upwards [res.all] with _ high
    intro l
    obtain ⟨e, C, G, pos, h⟩ := high l
    obtain ⟨L, -, est⟩ := plain_estimate (I := I) (n := n) fr l e C G pos
    exact ⟨_, (est s h).envelope hn⟩
  · filter_upwards [low, fit, sc] with _ low fit sc
    rw [← zero_add (localSum a s.tone)]
    refine reconstruct low.toReady fit (fun θ _ => ?_) sc
    change Split a _ (fun _ => 0) _
    exact ⟨integrable_zero .., fun _ h => (h rfl).elim, by simp⟩

end

/-! ## Model for the contact case -/

section

/-- Plane log times axial coefficient. -/
def model (c : Θ × ℝ → ℂ) (z : Θ × V 3) :=
  Plane.kernel (sp z.2) • c (z.1, z.2 0)

variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Two levels of regularity of the residual spectrum with spatial differences. -/
structure DiffControl (k : ℕ) (B : Set Θ) (f : Hy (V 3 → Θ → ℂ)) : Prop where
  low : ∀ v : V 3, v 0 = 0 → ∀ l ≤ k,
    ∃ u : Λ 3 → ℝ, Ev (Envelope l B u (diff v f l))
  high : Ev (∀ v : V 3, v 0 = 0 → ∀ l,
    ∃ u, Envelope l B u (diff v f l))

lemma DiffControl.basic {B : Set Θ} {f : Hy (V 3 → Θ → ℂ)} (h : DiffControl k B f) :
    ∃ u : Λ 3 → ℝ, Ev (Envelope 0 B u f) := by
  simpa only [diff] using h.low 0 rfl 0 (Nat.zero_le _)

end

variable {w : Window} {a : V 3} {θ : Θ}

lemma model_hat (c : Θ × ℝ → ℂ) (q : V 3) (θ : Θ) :
    (∫ y, cis 1 (q ⬝ᵥ y) * model c (θ, y)) = modelTone c q θ := by
  rw [integral_tx, modelTone, mul_comm, axial, Plane.hat, ← integral_prod_mul]
  refine integral_congr_ae ?_
  filter_upwards with z
  have e : q ⬝ᵥ tx z.1 z.2 = q 0 * z.1 + sp q ⬝ᵥ z.2 := by
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [tx_succ, tx_zero]
    rfl
  have add x y : cis 1 (x+y) = cis 1 x * cis 1 y := by
    simp [cis, mul_add, Complex.exp_add]
  simp only [model, sp_tx, tx_zero, e, add, cis_scale, Complex.real_smul]
  ring

lemma model_integrable {c : Θ × ℝ → ℂ} (h : Integrable (sectionAt θ c)) :
    Integrable (sectionAt θ (model c)) :=
  ((tx_volume_symm 2).integrable_comp_of_integrable (h.mul_prod Plane.kernel_int.ofReal)).congr
    (.of_forall fun _ => by
      simp only [sectionAt, Function.comp_apply, txCLE_symm_apply, model, Complex.real_smul]
      exact mul_comm _ _)

lemma model_support {c : Θ × ℝ → ℂ} (h : ∀ r ∉ w.j, c (θ, r) = 0)
    (small : w.Small a) :
    Function.support (sectionAt θ (model c)) ⊆ closedBall a (1/4) := by
  intro y hy
  change Plane.kernel (sp y) • c (θ, y 0) ≠ 0 at hy
  have hj : y 0 ∈ w.j := by_contra fun n => hy (by rw [h _ n, smul_zero])
  have near : ‖sp y‖ < 1/10 :=
    not_le.mp fun g => hy (by rw [Plane.kernel_off g, zero_smul])
  rw [mem_closedBall, ← tx_sp a, ← tx_sp y, dist_tx, small.center, dist_zero_right]
  exact max_le (small.small hj) (near.le.trans (by norm_num))

lemma Mark.split (s : Mark Θ I) (small : w.Small a)
    (h : Test w.j (sectionAt θ (s.axis w))) :
    Split a (fun q => s.tone q θ) (sectionAt θ (model (s.axis w)))
      (fun q => s.remainder w q θ) where
  integrable := model_integrable
    (h.cd.continuous.integrable_of_hasCompactSupport h.compact)
  localize := model_support (fun _ => h.off) small
  eqn q := by
    simp only [sectionAt, model_hat, Mark.remainder, Pi.sub_apply]
    rw [add_sub_cancel]

variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  {s : Hy (Mark Θ I)} {fr : Frame Θ}

lemma Mark.diffControl (res : Reserve k d (s.Touch fr w)) :
    DiffControl k fr.B (s.remainder w) := by
  obtain ⟨C, G, pos, low⟩ := res.low
  constructor
  · intro v hv l hl
    obtain ⟨L, -, est⟩ := contact_estimate (I := I) fr w k d C G pos l hl v hv
    exact ⟨fun p => L * tariff 0 (freq p), low.mono fun h => (est s h).envelope hl⟩
  · filter_upwards [res.all] with _ high
    intro v hv l
    obtain ⟨e, C, G, pos, h⟩ := high l
    obtain ⟨L, -, est⟩ := contact_estimate (I := I) fr w l e C G pos l le_rfl v hv
    exact ⟨_, (est s h).envelope le_rfl⟩

theorem Mark.synthesis (small : w.Small a)
    (res : Reserve k d (s.Touch fr w)) (fit : Ev (FitsCell fr a s.label)) :
    DiffControl k fr.B (s.remainder w) ∧ Tame k (fr.B ×ˢ univ) (s.axis w) ∧
    Ev (s.Carries fr.B (model (s.axis w) + localSum a (s.remainder w))) := by
  obtain ⟨_, _, _, low⟩ := res.low
  have g := Mark.diffControl res
  obtain ⟨t, axial⟩ := Mark.axis_data low
  refine ⟨g, t, ?_⟩
  obtain ⟨u, sc⟩ := g.basic
  filter_upwards [low, fit, sc, axial] with _ low fit sc ax
  exact reconstruct low.toReady fit (fun θ h => s.split small (ax θ h)) sc

end

open Micro (freq Λ)

/-! ## Paired jets -/

section

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Limited jets at two points; if the points are infinitely close,
so are the jets. -/
structure Pair (k : ℕ) (x v : Hy E) (f : Hy (E → F)) : Prop where
  left : JetAt .base k 1 f x
  right : JetAt .base k 1 f (v+x)
  close : ‖v‖ ≺ 1 → ∃ a : Hy ℝ, a ≺ 1 ∧ JetAt .base k a (fun y => f (v+y) - f y) x

variable {x v : Hy E} {k : ℕ}

namespace Pair

variable {f g : Hy (E → F)}

lemma mono (hf : Pair k x v f) {l} (h : l ≤ k) : Pair l x v f where
  left := hf.left.of_le (.of_forall h)
  right := hf.right.of_le (.of_forall h)
  close t :=
    let ⟨a, ha, b⟩ := hf.close t
    ⟨a, ha, b.of_le (.of_forall h)⟩

lemma val (hf : Pair k x v f) : ‖f x‖ ≲ 1 := Budget.bound_base.mp hf.left.val

lemma tiny (hf : Pair k x v f) (he : Ev (f (v+x) = 0)) (t : ‖v‖ ≺ 1) :
    ‖f x‖ ≺ 1 := by
  obtain ⟨_, ha, h⟩ := hf.close t
  refine Bound.trans_strict (.of_ev_eq ?_) ((Budget.bound_base.mp h.val).trans_strict ha)
  exact he.mono fun h => by rw [h, zero_sub, norm_neg]

lemma congr (hf : Pair k x v f) (hl : Ev (g =ᶠ[𝓝 x] f)) (hr : Ev (g =ᶠ[𝓝 (v+x)] f)) :
    Pair k x v g where
  left := hf.left.congr hl
  right := hf.right.congr hr
  close t := by
    obtain ⟨_, ha, h⟩ := hf.close t
    exact ⟨_, ha, h.congr ((hl.and hr).mono fun ⟨l, r⟩ =>
      (r.comp_tendsto (continuous_const.add continuous_id).continuousAt).sub l)⟩

lemma combine {a b : Hy ℝ} (ha : a ≺ 1) (hb : b ≺ 1) :
    ∃ c : Hy ℝ, c ≺ 1 ∧ a ≲ c ∧ b ≲ c :=
  (bound_total ..).elim (fun g => ⟨_, hb, g, .rfl⟩) fun g => ⟨_, ha, .rfl, g⟩

lemma sub (hf : Pair k x v f) (hg : Pair k x v g) :
    Pair k x v (fun y => f y - g y) where
  left := hf.left.sub hg.left
  right := hf.right.sub hg.right
  close t := by
    obtain ⟨_, ha, h⟩ := hf.close t
    obtain ⟨_, hb, i⟩ := hg.close t
    obtain ⟨_, hc, p, q⟩ := combine ha hb
    refine ⟨_, hc, ((h.mono (Budget.bound_base.mpr p)).sub (i.mono
      (Budget.bound_base.mpr q))).congr ?_⟩
    exact .of_forall (Eventually.of_forall fun _ => sub_sub_sub_comm ..)

lemma bilinear {g : Hy (E → G)} (L : F →L[ℝ] G →L[ℝ] H)
    (hf : Pair k x v f) (hg : Pair k x v g) :
    Pair k x v (fun y => L (f y) (g y)) where
  left := by simpa using hf.left.bilinear L hg.left (.const k)
  right := by simpa using hf.right.bilinear L hg.right (.const k)
  close t := by
    obtain ⟨_, ha, h⟩ := hf.close t
    obtain ⟨_, hb, i⟩ := hg.close t
    obtain ⟨_, hc, p, q⟩ := combine ha hb
    have l := (h.mono (Budget.bound_base.mpr p)).bilinear L hg.left (.const k)
    have r := (hf.right.comp_add_left v).bilinear L (i.mono (Budget.bound_base.mpr q)) (.const k)
    simp only [mul_one, one_mul] at l r
    refine ⟨_, hc, (r.add l).congr ?_⟩
    exact .of_forall (Eventually.of_forall fun _ => by
      simp only [map_sub, sub_apply, sub_add_sub_cancel])

lemma deriv (hf : Pair (k+1) x v f) : Pair k x v (fderiv ℝ f) where
  left := hf.left.fderiv
  right := hf.right.fderiv
  close t := by
    obtain ⟨_, ha, h⟩ := hf.close t
    refine ⟨_, ha, h.fderiv.congr ?_⟩
    filter_upwards [hf.left.cd, (hf.right.comp_add_left v).cd] with _ l r
    filter_upwards [l.eventually (by simp), r.eventually (by simp)] with y a b
    rw [fderiv_fun_sub (b.differentiableAt (by simp)) (a.differentiableAt (by simp)),
      fderiv_comp_add_left]

lemma std [FiniteDimensional ℝ E] {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hx : ‖x‖ ≲ 1) (hy : ‖v+x‖ ≲ 1) :
    Pair k x v f where
  left := (Fee.of_std hf hx).jet
  right := (Fee.of_std hf hy).jet
  close t := by
    obtain ⟨R, hR⟩ := bound_one_iff.mp (hx.add hy)
    simp only [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hR
    have := FiniteDimensional.proper_real E
    refine ⟨_, ?_, step_jet (.of_forall fun [_] => (convex_closedBall (0 : E) R)) ?_ ?_ (fun z hz =>
      (Fee.of_compact (isCompact_closedBall ..) (fun _ _ => hf.contDiffAt) hz).jet)⟩
    · simpa only [one_mul] using t
    · exact hR.mono fun h => mem_closedBall_zero_iff.mpr ((le_add_of_nonneg_right
        (norm_nonneg _)).trans h)
    · exact hR.mono fun h => mem_closedBall_zero_iff.mpr ((le_add_of_nonneg_left
        (norm_nonneg _)).trans h)

end Pair

/-! ## Peeling off weights -/

namespace Peel

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] {d : ℕ}

def weight (l : ℕ) (z : E → ℂ) (S : E → F) (x : E) := z x ^ l • S x

/-- Corresponds to `z^(d+1) DR` when `S = z^d R`. The definition works
also on the axis. -/
def nextJet (d : ℕ) (z : E → ℂ) (S : E → F) (x : E) : E →L[ℝ] F :=
  fderiv ℝ (weight 1 z S) x - (d+1 : ℂ) • (fderiv ℝ z x).smulRight (S x)

section

variable {z : E → ℂ} {R S : E → F} {p : E}

lemma next_left (hz : ContDiffAt ℝ 1 z p) (hr : ContDiffAt ℝ 1 R p)
    (e : S =ᶠ[𝓝 p] weight d z R) :
    nextJet d z S =ᶠ[𝓝 p] weight (d+1) z (fderiv ℝ R) := by
  have g : weight 1 z S =ᶠ[𝓝 p] weight (d+1) z R := e.mono fun x h => by
    rw [weight, h, weight, weight, pow_one, pow_succ', mul_smul]
  filter_upwards [e, g.fderiv (𝕜 := ℝ), hz.eventually (by simp), hr.eventually (by simp)]
    with x h eq a b
  rw [nextJet, h, eq]
  unfold weight
  rw [fderiv_fun_smul ((a.differentiableAt one_ne_zero).fun_pow _) (b.differentiableAt one_ne_zero),
    fderiv_fun_pow _ (a.differentiableAt one_ne_zero)]
  ext
  simp
  module

open Asymptotics in
lemma weight_axis (hz : DifferentiableAt ℝ z p) (h : z p = 0) (hs : ContinuousAt S p) :
    fderiv ℝ (weight 1 z S) p = (fderiv ℝ z p).smulRight (S p) := by
  have a : (fun x => S x - S p) =o[𝓝 p] (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (by simpa using hs.tendsto.sub_const (S p))
  have zero : HasFDerivAt (𝕜 := ℝ) (fun x => z x • (S x - S p)) 0 p := by
    rw [hasFDerivAt_iff_isLittleO, ← isLittleO_norm_right]
    simpa [h] using hz.hasFDerivAt.isBigO_sub.norm_right.smul_isLittleO a
  unfold weight
  simpa [smul_sub] using
    (zero.fun_add (hz.hasFDerivAt.smul_const (S p))).fderiv

lemma next_axis (hz : DifferentiableAt ℝ z p) (h : z p = 0) (hs : ContinuousAt S p)
    (hs' : 0 < d → S p = 0) : nextJet d z S p = 0 := by
  rw [nextJet, weight_axis hz h hs]
  cases d with
  | zero => simp
  | succ d =>
    rw [hs' d.succ_pos]
    ext; simp

lemma next_weight (d l : ℕ) (hz : DifferentiableAt ℝ z p)
    (hs : DifferentiableAt ℝ (weight 1 z S) p) :
    weight l z (nextJet d z S) p =
      fderiv ℝ (weight (l+1) z S) p -
        (l+d+1 : ℂ) • (fderiv ℝ z p).smulRight (weight l z S p) := by
  have e : weight (l+1) z S = fun y => z y ^ l • weight 1 z S y := by
    funext y; rw [weight, weight, pow_one, pow_succ, mul_smul]
  rw [e, fderiv_fun_smul (hz.fun_pow _) hs, fderiv_fun_pow _ hz]
  ext
  cases l with
  | zero => simp [nextJet, weight]
  | succ l =>
    simp [weight, nextJet, pow_succ]
    module

lemma next_weight_germ (d l : ℕ) (hz : ContDiffAt ℝ 1 z p)
    (hs : ContDiffAt ℝ 1 (weight 1 z S) p) :
    weight l z (nextJet d z S) =ᶠ[𝓝 p] fun y =>
      fderiv ℝ (weight (l+1) z S) y -
        (l+d+1 : ℂ) • (fderiv ℝ z y).smulRight (weight l z S y) := by
  filter_upwards [hz.eventually (by simp), hs.eventually (by simp)] with y a b
  exact next_weight d l (a.differentiableAt one_ne_zero) (b.differentiableAt one_ne_zero)

end

variable {z : Hy (E → ℂ)} {R S : Hy (E → F)}

/-- Invariant for peeling off derivatives of `R` and moving powers
from the weights to the offset `d`. The weighted extensions are
`z^l S` for all `l ≤ k`. -/
structure Step (k d : ℕ) (x v : Hy E) (z : Hy (E → ℂ)) (R S : Hy (E → F)) : Prop where
  regular : Pair k x v z
  axis : Ev (z (v+x) = 0)
  smooth : Ev (ContDiffAt ℝ ∞ R x)
  agrees : Ev (S =ᶠ[𝓝 x] weight d z R)
  trace : Ev (0 < d → S (v+x) = 0)
  pair : ∀ l ≤ k, Pair l x v (weight l z S)

namespace Step

omit [IsScalarTower ℝ ℂ F] in
lemma bare (h : Step k d x v z R S) : Pair 0 x v S := by
  have g := h.pair 0 (Nat.zero_le _)
  unfold weight at g
  simpa using g

open ContinuousLinearMap in
lemma pair_term {a : Hy (E → E →L[ℝ] ℂ)}
    (ha : Pair k x v a) (hs : Pair k x v S) (c : ℂ) :
    Pair k x v (fun y => c • (a y).smulRight (S y)) :=
  hs.bilinear (c • (compL ℝ E ℂ F).comp (lsmul ℝ ℂ).flip) ha

lemma lower (h : Step (k+1) d x v z R S) :
    Step k (d+1) x v z (fderiv ℝ R) (nextJet d z S) := by
  have le : (1 : ℕ∞ω) ≤ ((k+1 : ℕ) : ℕ∞ω) := by simp
  refine ⟨h.regular.mono k.le_succ, h.axis,
    h.smooth.mono (fun d => d.fderiv_right (by simp)), ?_, ?_, fun l hl => ?_⟩
  · filter_upwards [h.regular.left.cd, h.smooth, h.agrees] with _ a b e
    exact next_left (a.of_le le) (b.of_le (by simp)) e
  · filter_upwards [h.regular.right.cd, h.axis, h.bare.right.cd, h.trace] with _ a e b q
    exact fun _ => next_axis (a.differentiableAt (by simp)) e b.continuousAt q
  · have g := h.pair 1 (by simp)
    refine ((h.pair (l+1) (by omega)).deriv.sub
      (pair_term (h.regular.deriv.mono hl) (h.pair l (by omega)) (l+d+1))).congr ?_ ?_
    · exact (h.regular.left.cd.and g.left.cd).mono fun ⟨a, b⟩ =>
        next_weight_germ d l (a.of_le le) (by simpa using b)
    · exact (h.regular.right.cd.and g.right.cd).mono fun ⟨a, b⟩ =>
        next_weight_germ d l (a.of_le le) (by simpa using b)

end Step
end Peel

/-- An expression is limited; it is even infinitesimal if `p` holds. -/
def Fades (p : Prop) (a : Hy ℝ) : Prop := a ≲ 1 ∧ (p → a ≺ 1)

namespace Fades

variable {p q : Prop} {a b : Hy ℝ}

lemma mono (h : Fades p a) (e : q → p) : Fades q a := ⟨h.1, fun hp => h.2 (e hp)⟩

lemma dom (h : Fades p a) (e : b ≲ a) : Fades p b :=
  ⟨e.trans h.1, fun hp => e.trans_strict (h.2 hp)⟩

lemma add (h : Fades p a) (i : Fades p b) : Fades p (a+b) :=
  ⟨h.1.add i.1, fun hp => (h.2 hp).add (i.2 hp)⟩

lemma sup (h : Fades p a) (i : Fades p b) : Fades p (max a b) := by
  by_cases e : Ev (b ≤ a)
  · exact h.dom (.of_ev_eq (e.mono max_eq_left))
  · exact i.dom (.of_ev_eq ((ev_not.mpr e).mono fun g => max_eq_right (not_le.mp g).le))

lemma weighted (j : ℕ) (h : Fades p a) (i : b ≲ 1) :
    Fades (0 < j ∧ p) (a^j * b) := by
  have g (n : ℕ) : a^n * b ≲ 1 := by simpa using (h.1.pow n).mul i
  refine ⟨g j, ?_⟩
  rintro ⟨hj, hp⟩
  cases j with
  | zero => simp at hj
  | succ j =>
    simp only [pow_succ', mul_assoc]
    simpa only [one_mul] using (h.2 hp).mul_bound (g j) (.of_forall one_ne_zero)

end Fades

namespace Peel

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] {d : ℕ}
  {z : Hy (E → ℂ)} {R S : Hy (E → F)}

omit [IsScalarTower ℝ ℂ F] in
lemma Step.core (h : Step k d x v z R S) :
    Fades (0 < d ∧ ‖v‖ ≺ 1) (‖z x‖^d * ‖R x‖) := by
  have a : Fades (0 < d ∧ ‖v‖ ≺ 1) ‖S x‖ :=
    ⟨h.bare.val, fun ⟨hd, t⟩ => h.bare.tiny (h.trace.mono fun g => g hd) t⟩
  exact a.dom (.of_ev_eq (h.agrees.mono fun g => by
    rw [g.eq_of_nhds, weight, norm_smul, norm_pow]))

lemma Step.bound (h : Step k d x v z R S) :
    Fades (0 < k+d ∧ ‖v‖ ≺ 1) (‖z x‖^(k+d) * jnorm k R x) := by
  induction k generalizing d F with
  | zero => simpa only [Nat.zero_add, jnorm_zero] using h.core
  | succ k ih =>
    simp only [jnorm_succ', mul_max_of_nonneg _ _ (pow_nonneg (norm_nonneg _) _)]
    refine Fades.sup ?_ ?_
    · have g : Fades (‖v‖ ≺ 1) ‖z x‖ := ⟨h.regular.val, h.regular.tiny h.axis⟩
      simp only [pow_add _ (k+1) d, mul_assoc]
      exact (g.weighted (k+1) h.core.1).mono fun p => ⟨k.succ_pos, p.2⟩
    · rw [show k+1+d = k+(d+1) by omega]
      exact ih h.lower

/-- Peel the weights. Paired jets suffice for a no-loss estimate. -/
theorem bound (hz : Pair k x v z) (axis : Ev (z (v+x) = 0))
    (hr : Ev (ContDiffAt ℝ ∞ R x))
    (h : ∀ l ≤ k, Pair l x v (weight l z R)) :
    Fades (0 < k ∧ ‖v‖ ≺ 1) (‖z x‖^k * jnorm k R x) :=
  (Step.bound (d := 0)
    ⟨hz, axis, hr,
     .of_forall (Eventually.of_forall fun _ => by simp [weight]),
     .of_forall (by simp), h⟩)

end Peel

end

/-! ## Dominant transverse coordinate -/

namespace SpatialWeight

def e (i : Fin 2) : Λ 3 := Pi.single i.succ 1

def factor (i : Fin 2) (y : V 3) : ℂ := Micro.osc (e i) y - 1

lemma freq_e (i : Fin 2) : freq (e i) = Pi.single i.succ (2 * Real.pi) := by
  funext j
  by_cases h : j = i.succ <;> simp [freq, e, h]

lemma step (i : Fin 2) : freq (e i) 0 = 0 := by simp [freq_e]

lemma factor_eq (i : Fin 2) (y : V 3) :
    factor i y = Micro.cis (2 * Real.pi * sp y i) - 1 := by
  rw [factor, Micro.osc, freq_e, single_dotProduct]; rfl

lemma smooth (i : Fin 2) : ContDiff ℝ ∞ (factor i) :=
  (Micro.contDiff_osc _).sub contDiff_const

variable {a y : V 3}

lemma zero (i : Fin 2) (h : sp y = 0) : factor i y = 0 := by
  simp [factor_eq, h, Micro.cis]

open Real in
lemma lower {x : ℝ} (h : |x| ≤ 1/3) : |x| ≤ ‖Micro.cis (2 * π * x) - 1‖ := by
  rw [Micro.cis, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (show (0:ℝ) < 2 by norm_num), show 2 * π * x / 2 = π * x by ring]
  have e : |π * x| = π * |x| := by rw [abs_mul, abs_of_pos pi_pos]
  have g := Real.mul_abs_le_abs_sin (show |π * x| ≤ π/2 by rw [e]; nlinarith [pi_pos])
  rw [e, ← mul_assoc, div_mul_cancel₀ _ pi_pos.ne'] at g
  linarith [abs_nonneg x]

lemma dominates (ha : sp a = 0) (hy : y ∈ closedBall a (1/3)) :
    ∃ i, ‖sp y‖ ≤ ‖factor i y‖ := by
  obtain ⟨i, h⟩ := Finite.exists_max (fun i => ‖sp y i‖)
  refine ⟨i, ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr h).trans ?_⟩
  have b := norm_sp_le (y-a)
  rw [sp_sub, ha, sub_zero, ← dist_eq_norm] at b
  rw [factor_eq]
  exact lower ((norm_le_pi_norm _ i).trans (b.trans hy))

lemma dominates_ev {y : Hy (V 3)} (ha : sp a = 0) (hy : Ev (y ∈ closedBall a (1/3))) :
    ∃ i, Ev (‖sp y‖ ≤ ‖factor i y‖) := by
  by_contra n
  have h : Ev (∀ i, ¬ ‖sp y‖ ≤ ‖factor i y‖) :=
    eventually_all.mpr fun i => ev_not.mpr fun g => n ⟨i, g⟩
  obtain ⟨_, h, hy⟩ := (h.and hy).exists
  obtain ⟨i, g⟩ := dominates ha hy
  exact h i g

end SpatialWeight

variable {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  {a : V 3} {B : Set Θ} {k : ℕ}

/-! ## High regularity off axis -/

open SpatialWeight

omit [NormedSpace ℝ Θ] in
lemma localSum_off (f : V 3 → Θ → ℂ) {q : Θ × V 3} (h : q.2 ∉ closedBall a (1/3)) :
    localSum a f =ᶠ[𝓝 q] 0 := by
  filter_upwards [continuous_snd.continuousAt
    (isClosed_closedBall.isOpen_compl.mem_nhds h)] with x hx
  change ¬ dist x.2 a ≤ 1/3 at hx
  simp [localSum, (cell a).zero_of_le_dist (not_le.mp hx).le]

variable {u : Λ 3 → ℝ}

lemma Envelope.at_cd {f : V 3 → Θ → ℂ} (h : Envelope k B u f) (ho : IsOpen B)
    {q : Θ × V 3} (hq : q.1 ∈ B) :
    ContDiffAt ℝ k (series f) q :=
  (h.smooth ho).contDiffAt ((ho.prod isOpen_univ).mem_nhds ⟨hq, trivial⟩)

variable {f : Hy (V 3 → Θ → ℂ)}

lemma DiffControl.regular (h : DiffControl k B f) (ho : IsOpen B) (ha : sp a = 0) :
    Ev (∀ q : Θ × V 3, q.1 ∈ B → sp q.2 ≠ 0 → ContDiffAt ℝ ∞ (localSum a f) q) := by
  obtain ⟨_, h0⟩ := h.basic
  filter_upwards [h0, h.high] with _ g hi
  intro q hq n
  by_cases m : q.2 ∈ closedBall a (1/3)
  · obtain ⟨i, w⟩ := dominates ha m
    refine ((cell a).contDiff.contDiffAt.fun_comp q contDiffAt_snd).smul
      (contDiffAt_infty.mpr fun l => ?_)
    obtain ⟨_, hl⟩ := hi _ (step i) l
    have b : ContDiffAt ℝ l (fun p => factor i p.2 ^ l) q :=
      (((SpatialWeight.smooth i).of_le (finite_le l)).contDiffAt.fun_comp q contDiffAt_snd).pow l
    have nz : factor i q.2 ^ l ≠ 0 := pow_ne_zero _
      (norm_pos_iff.mp ((norm_pos_iff.mpr n).trans_le w))
    refine ((b.inv nz).mul (hl.at_cd ho hq)).congr_of_eventuallyEq ?_
    filter_upwards [b.continuousAt.eventually_ne nz,
      continuous_fst.continuousAt (ho.mem_nhds hq)] with p np hp
    simp only [Pi.inv_apply, series_diff _ l p (g.coefficients hp)]
    rw [← factor, inv_mul_cancel_left₀ np]
  · exact contDiffAt_const.congr_of_eventuallyEq (localSum_off f m)

/-! ## Limited regularity at the axis -/

variable {q : Hy (Θ × V 3)}

omit [NormedSpace ℝ Θ] in
lemma bump_point (hq : Ev (q.1 ∈ B)) (v : Hy (V 3)) :
    Ev (((0, v) + q).1 ∈ B) := by simpa

lemma series_pair (ho : IsOpen B) (h : Ev (Envelope k B u f)) (hq : Ev (q.1 ∈ B))
    (v : Hy (V 3)) :
    Pair k q (0, v) (series f) := by
  have b (z : Hy (Θ × V 3)) (hz : Ev (z.1 ∈ B)) : JetAt .base k 1 (series f) z :=
    .of_bound (.const _) ((h.and hz).mono fun ⟨g, hz⟩ => ⟨g.at_cd ho hz, g.jet ho hz⟩)
  have l := b q hq
  have r := b ((0, v) + q) (bump_point hq v)
  refine ⟨l, r, fun t => ⟨Envelope.modulus k u v, ?_, .of_bound .rfl ?_⟩⟩
  · have n : Near (𝓝 0) v := near_nhds_iff.mpr (by simpa [Prod.norm_mk] using t)
    exact near_zero_iff.mp (n.map (Envelope.modulus_small k (ev_const.mp (h.mono (·.sum)))))
  · filter_upwards [h, hq, l.cd, (r.comp_add_left (0, v)).cd] with _ g hq l r
    refine ⟨r.sub l, ?_⟩
    have e (z : Θ × V 3) : (0, v) + z = (z.1, z.2 + v) :=
      Prod.ext (zero_add _) (add_comm ..)
    simp_rw [e]
    exact g.translate ho v hq

variable [FiniteDimensional ℝ Θ]

lemma DiffControl.weight_pair (h : DiffControl k B f) (ho : IsOpen B) (hq : Ev (q.1 ∈ B))
    (v : Hy (V 3)) (hl : ‖q‖ ≲ 1) (hr : ‖(0, v) + q‖ ≲ 1)
    (a : V 3) (i : Fin 2) (l) (le : l ≤ k) :
    Pair l q (0, v) (Peel.weight l (fun z => factor i z.2) (localSum a f)) := by
  obtain ⟨_, g⟩ := h.basic
  obtain ⟨_, b⟩ := h.low _ (step i) l le
  have c := Pair.std (k := l) ((cell a).contDiff.fun_comp contDiff_snd) hl hr
  have germ (z : Hy (Θ × V 3)) (hz : Ev (z.1 ∈ B)) :
      Ev (Peel.weight l (fun z => factor i z.2) (localSum a f) =ᶠ[𝓝 z]
        localSum a (diff (freq (e i)) f l)) := by
    filter_upwards [hz, g] with _ hz g
    filter_upwards [continuous_fst.continuousAt (ho.mem_nhds hz)] with p hp
    rw [Peel.weight, localSum, localSum, series_diff _ _ _ (g.coefficients hp),
      ← factor, smul_eq_mul, mul_smul_comm]
  exact (c.bilinear (.lsmul ℝ ℝ) (series_pair ho b hq v)).congr
    (germ q hq) (germ _ (bump_point hq v))

omit [FiniteDimensional ℝ Θ] [NormedSpace ℝ Θ] in
lemma transverse_limited (hl : ‖q‖ ≲ 1) : ‖sp q.2‖ ≲ 1 :=
  Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall
    ((norm_sp_le _).trans (le_max_right ..)))) hl

lemma DiffControl.weight_bound (h : DiffControl k B f) (ho : IsOpen B)
    (ha : sp a = 0) (hq : Ev (q.1 ∈ B)) (hl : ‖q‖ ≲ 1) (n : Ev (sp q.2 ≠ 0))
    {j : ℕ} (hj : j ≤ k) :
    Fades (0 < j ∧ ‖sp q.2‖ ≺ 1) (‖sp q.2‖^j * jnorm j (localSum a f) q) := by
  by_cases m : Ev (q.2 ∈ closedBall a (1/3))
  · obtain ⟨i, g⟩ := dominates_ev ha m
    let v : Hy (V 3) := tx 0 (-sp q.2)
    have e : ‖((0 : Θ), v)‖ ≐ ‖sp q.2‖ := by simp [v, Prod.norm_mk, norm_tx, SameOrder.rfl]
    have hr : ‖(0, v) + q‖ ≲ 1 :=
      Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)))
        ((e.1.trans (transverse_limited hl)).add hl)
    have z := Pair.std (k := j) ((SpatialWeight.smooth i).fun_comp contDiff_snd) hl hr
    have ax : Ev (factor i ((0, v) + q).2 = 0) :=
      .of_forall (SpatialWeight.zero i (by simp [v, sp_add]))
    have b := Peel.bound z ax
      (((h.regular ho ha).and (hq.and n)).mono fun ⟨r, t, s⟩ => r q t s)
      (fun l le => h.weight_pair ho hq v hl hr a i l (le.trans hj))
    have w := Bound.of_le (.of_forall (norm_nonneg _)) g
    exact (b.dom ((w.pow j).mul .rfl)).mono fun ⟨p, t⟩ => ⟨p, e.1.trans_strict t⟩
  · have g : Fades (0 < j ∧ ‖sp q.2‖ ≺ 1) 0 :=
      ⟨.zero, fun _ => strict_zero_iff.mpr (.of_forall one_ne_zero)⟩
    refine g.dom (bound_zero_iff.mpr ?_)
    filter_upwards [ev_not.mpr m] with _ m
    rw [jnorm_congr (localSum_off f m), jnorm_zero_fun, mul_zero]

/-! ## Reassembling the contact result -/

/-- Model with the signed log term subtracted. -/
def soft (c : Θ × ℝ → ℂ) (z : Θ × V 3) :=
  (Plane.kernel (sp z.2) + Real.log (rad (sp z.2)) / (2 * Real.pi)) • c (z.1, z.2 0)

omit [FiniteDimensional ℝ Θ] in
lemma model_cd {c : Θ × ℝ → ℂ} {z : Θ × V 3}
    (h : ContDiffAt ℝ ∞ c (z.1, z.2 0)) (n : sp z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (model c) z :=
  ((Plane.kernel_cd n).fun_comp z (contDiff_sp.fun_comp contDiff_snd).contDiffAt).smul
    (h.fun_comp z
      (contDiffAt_fst.prodMk ((contDiff_apply ℝ ℝ 0).fun_comp contDiff_snd).contDiffAt))

omit [FiniteDimensional ℝ Θ] in
lemma soft_fee {c : Hy (Θ × ℝ → ℂ)} (h : Tame k (B ×ˢ univ) c)
    (hq : Ev (q.1 ∈ B)) (hl : ‖q‖ ≲ 1) :
    Fee k (soft c) q := by
  have f := Fee.id (m := k) hl
  refine ((f.snd.map (spCLM 2)).smooth _ Plane.regular).smul ?_
  exact (h.at_fee (hq.mono fun g => ⟨g, trivial⟩)).comp (f.fst.prod (f.snd.app 0))

variable {I : Type} [Fintype I] {w : Window} {s : Hy (Mark Θ I)} {fr : Frame Θ}

omit [FiniteDimensional ℝ Θ] [NormedSpace ℝ Θ] in
lemma Mark.rem_eq (s : Mark Θ I) (R : Θ × V 3 → ℂ)
    {z : Θ × V 3} (h : z.2 0 ∈ w.J) :
    Scene.rem s.edge s.b s.χ (model (s.axis w) + R) =ᶠ[𝓝 z]
      soft (s.axis w) + R := by
  have c : Continuous (fun p : Θ × V 3 => p.2 0) :=
    (continuous_apply _).comp continuous_snd
  filter_upwards [c.continuousAt (w.open_J.mem_nhds h)] with p hp
  change p.2 0 ∈ w.J at hp
  simp only [Scene.rem, Pi.add_apply, soft, model, Mark.axis, Window.reading,
    indicator_of_mem hp, add_smul]
  exact add_right_comm ..

/-- Contact: differentiated asymptotics for the pushed density. -/
public theorem Mark.density {d : ℕ} (small : w.Small a)
    (res : Reserve k d (s.Touch fr w)) (fit : Ev (FitsCell fr a s.label)) :
    ∃ F : Hy (Θ × V 3 → ℂ), Ev (s.Carries fr.B F) ∧
      Ev (ContDiffOn ℝ ∞ F (fr.B ×ˢ {y | sp y ≠ 0})) ∧
      ∀ (θ : Hy Θ), Ev (θ ∈ fr.B) → ∀ (y : Hy (V 3)),
        Ev (sp y ≠ 0 ∧ y 0 ∈ w.J) → ‖y‖ ≲ 1 →
        ∀ j ≤ k,
          ‖sp y‖ ^ j * jnorm j (Scene.rem s.edge s.b s.χ F) (θ, y) ≲ 1 ∧
          (0 < j → ‖sp y‖ ≺ 1 →
            ‖sp y‖ ^ j * jnorm j (Scene.rem s.edge s.b s.χ F) (θ, y) ≺ 1) := by
  obtain ⟨g, h, density⟩ := Mark.synthesis small res fit
  have reg := g.regular fr.open_B small.center
  refine ⟨_, density, ?_, fun θ ht y hy hl j hj => ?_⟩
  · filter_upwards [reg, h.cd] with _ r m
    intro q hq
    exact ((model_cd (m _ ⟨hq.1, trivial⟩) hq.2).add (r q hq.1 hq.2)).contDiffWithinAt
  · have b : ‖(θ, y)‖ ≲ 1 := by
      have l := norm_limited fr.compact (ht.mono fun h => subset_closure h)
      refine Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)) (l.add hl)
      intro
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have r := g.weight_bound fr.open_B small.center (q := (θ, y)) ht b hy.left hj
    have f := (soft_fee h (q := (θ, y)) ht b).mono hj
    have x : Fades (‖sp y‖ ≺ 1) ‖sp y‖ := ⟨transverse_limited (q := (θ, y)) b, id⟩
    rw [← and_imp]
    refine ((x.weighted j f.bound).add r).dom
      (.of_le (.of_forall (mul_nonneg (pow_nonneg (norm_nonneg _) j) (jnorm_nonneg ..))) ?_)
    filter_upwards [ht, hy, reg, f.jet.cd] with _ ht hy reg cd
    rw [jnorm_congr (s.rem_eq (z := (θ, y)) _ hy.2), ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (jnorm_add cd ((reg (θ, y) ht hy.1).of_le (finite_le j)))
      (pow_nonneg (norm_nonneg _) j)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard
