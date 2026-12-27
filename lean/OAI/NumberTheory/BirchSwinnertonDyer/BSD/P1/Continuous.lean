module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Laplace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.DecayExp
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1


open Filter Topology MeasureTheory

variable {J : Type*} {a : ℝ}

namespace HasDecay

variable {f g : J → ℝ → ℂ} {z : ℂ}
variable (hf : HasDecay a f)
include hf

lemma laplace_kernel_le {b : ℝ} (hz : |z.re| ≤ b) (j : J) (x : ℝ) :
    ‖Complex.exp (z*x) * f j x‖ ≤ decayNorm a 0 f * Real.exp (-(a-b) * |x|) := by
  rw [laplace_kernel_norm]
  refine (mul_le_mul_of_nonneg_left (hf.apply_le j x) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (decayNorm_nonneg ..)
  have := calc
    z.re * x ≤ |z.re| * |x| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ b * |x| := mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  linarith

lemma laplaceAt (hz : |z.re| < a) (j : J) : LaplaceAt (f j) z := by
  filter_upwards [Complex.continuous_re.abs.continuousAt.eventually (gt_mem_nhds hz)]
    with w hw
  exact ((integrable_exp_neg_abs (sub_pos.mpr hw)).const_mul _).mono'
    ((by fun_prop : Continuous _).mul (hf.smooth j).continuous).aestronglyMeasurable
    (.of_forall (hf.laplace_kernel_le le_rfl j))

lemma norm_laplace {b : ℝ} (hb : b < a) (hz : |z.re| ≤ b) (j : J) :
    ‖laplace (f j) z‖ ≤ (2 / (a-b)) * decayNorm a 0 f := by
  refine (norm_integral_le_of_norm_le
    ((integrable_exp_neg_abs (sub_pos.mpr hb)).const_mul _)
    (.of_forall (hf.laplace_kernel_le hz j))).trans_eq ?_
  rw [integral_const_mul, integral_exp_neg_abs (sub_pos.mpr hb), mul_comm]

lemma laplace_deriv (hz : |z.re| < a) (j : J) :
    laplace (_root_.deriv (f j)) z = -(z * laplace (f j) z) := by
  let u (x : ℝ) := Complex.exp (z*x)
  have hu (x : ℝ) : HasDerivAt u (z * u x) x := by
    simpa [u, mul_comm z (Complex.exp _)] using
      ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul z).cexp
  have hi := (hf.laplaceAt hz j).integrable
  unfold laplace
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable (u' := fun x => z * u x)
    (fun x _ => hu x) (fun x _ => ((hf.smooth j).differentiable
      (by simp) x).hasDerivAt)
    (hf.deriv.laplaceAt hz j).integrable _ hi]
  · simp [mul_assoc, integral_const_mul, u]
  · change Integrable (fun x => z * u x * f j x)
    simpa [mul_assoc] using hi.const_mul z

lemma laplace_rapid {b : ℝ} (hb : b < a) (hz : |z.re| ≤ b) (k : ℕ) (j : J) :
    (2 + ‖z‖)^k * ‖laplace (f j) z‖ ≤ (2/(a-b)) * 3^k * decayNorm a k f := by
  induction k generalizing f with
  | zero => simpa using hf.norm_laplace hb hz j
  | succ k ih =>
    have hd := ih hf.deriv
    rw [hf.laplace_deriv (hz.trans_lt hb), _root_.norm_neg, _root_.norm_mul] at hd
    have hpos : 0 ≤ 2/(a-b)*3^k := by have := sub_pos.mpr hb; positivity
    have h₁ := hd.trans (mul_le_mul_of_nonneg_left (hf.norm_deriv k) hpos)
    have h₂ := (ih hf).trans (mul_le_mul_of_nonneg_left
      (hf.monotone_norm (Nat.le_succ k)) hpos)
    rw [pow_succ, pow_succ]
    linarith

lemma norm_laplace_jet (ha : 0 < a) (hz : z.re = 0) (k : ℕ) (j : J) :
    ‖iteratedDeriv k (laplace (f j)) z‖ ≤
      decayNorm a 0 f * ∫ x : ℝ, |x| ^ k * Real.exp (-a * |x|) := by
  have hi : Integrable (fun x : ℝ => |x| ^ k * Real.exp (-a * |x|)) := by
    have hk := ((hasDecay_sech a).ofReal.laplaceAt (z := 0) (by simpa) ()).integrable_moment k
    refine hk.norm.mono' (by fun_prop) (.of_forall fun x => ?_)
    simpa [_root_.norm_mul, abs_of_pos (sech_pos a x), Real.exp_pos] using
      mul_le_mul_of_nonneg_left (exp_le_sech ha.le x) (pow_nonneg (abs_nonneg _) k)
  rw [(hf.laplaceAt (by simpa [hz]) j).iterated_eq, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall fun x => ?_)
  rw [mul_assoc, _root_.norm_mul, norm_pow, laplace_kernel_norm, hz, zero_mul,
    Real.exp_zero, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_left_comm (decayNorm ..)]
  exact mul_le_mul_of_nonneg_left (hf.apply_le j x) (by positivity)

lemma laplace_jet_add (hg : HasDecay a g) (hz : |z.re| < a) (k : ℕ) (j : J) :
    iteratedDeriv k (laplace ((f+g) j)) z =
      iteratedDeriv k (laplace (f j)) z + iteratedDeriv k (laplace (g j)) z :=
  (hf.laplaceAt hz j).iterated_add (hg.laplaceAt hz j) k

lemma laplace_jet_sub (hg : HasDecay a g) (hz : |z.re| < a) (k : ℕ) (j : J) :
    iteratedDeriv k (laplace ((f-g) j)) z =
      iteratedDeriv k (laplace (f j)) z - iteratedDeriv k (laplace (g j)) z := by
  rw [eq_sub_iff_add_eq, ← (hf.sub hg).laplace_jet_add hg hz, sub_add_cancel]

end HasDecay

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convergence in all decay norms. -/
structure DecayLimit (a : ℝ) (u : ι → J → ℝ → E) (l : Filter ι) (f : J → ℝ → E) :
    Prop where
  term (i : ι) : HasDecay a (u i)
  decay : HasDecay a f
  tends (k : ℕ) : Tendsto (fun i => decayNorm a k (f - u i)) l (𝓝 0)

namespace DecayLimit

variable {u v : ι → J → ℝ → E} {l : Filter ι} {f g : J → ℝ → E}

lemma comp {ι' : Type*} {l' : Filter ι'} {φ : ι' → ι}
    (h : DecayLimit a u l f) (hφ : Tendsto φ l' l) :
    DecayLimit a (fun i => u (φ i)) l' f :=
  ⟨fun _ => h.term _, h.decay, fun k => (h.tends k).comp hφ⟩

lemma const (h : HasDecay a f) : DecayLimit a (fun _ => f) l f :=
  ⟨fun _ => h,h,by simp; exact tendsto_const_nhds⟩

lemma mono (h : DecayLimit a u l f) {b : ℝ} (hb : b ≤ a) :
    DecayLimit b u l f :=
  ⟨fun i => (h.term i).mono hb, h.decay.mono hb, fun k =>
    squeeze_zero (fun _ => decayNorm_nonneg ..)
      (fun i => (h.decay.sub (h.term i)).norm_mono hb k) (h.tends k)⟩

lemma add (h : DecayLimit a u l f) (hv : DecayLimit a v l g) :
    DecayLimit a (fun i => u i + v i) l (f+g) := by
  refine ⟨fun i => (h.term i).add (hv.term i), h.decay.add hv.decay, fun k => ?_⟩
  have ht := (h.tends k).add (hv.tends k)
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => decayNorm_nonneg ..) (fun i => ?_) ht
  rw [add_sub_add_comm]
  exact (h.decay.sub (h.term i)).norm_add (hv.decay.sub (hv.term i)) k

lemma zero (h : ∀ i, HasDecay a (u i))
    (ht : ∀ k, Tendsto (fun i => decayNorm a k (u i)) l (𝓝 0)) :
    DecayLimit a u l 0 := by
  refine ⟨h,.zero,fun k => squeeze_zero (fun _ => decayNorm_nonneg ..) (fun i => ?_) (ht k)⟩
  rw [zero_sub]
  exact (h i).norm_neg k

lemma eval (h : DecayLimit a u l f) (j : J) (x : ℝ) :
    Tendsto (fun i => u i j x) l (𝓝 (f j x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (h.tends 0).mul_const (Real.exp (-a * |x|))
  rw [zero_mul] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  rw [dist_comm, dist_eq_norm]
  exact (h.decay.sub (h.term i)).apply_le j x

lemma norm (h : DecayLimit a u l f) (k : ℕ) :
    Tendsto (fun i => decayNorm a k (u i)) l (𝓝 (decayNorm a k f)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (h.tends k)
  have h₁ := (h.decay.sub (h.term i)).norm_add (h.term i) k
  have h₂ := h.decay.norm_sub (h.decay.sub (h.term i)) k
  rw [sub_add_cancel] at h₁
  rw [sub_sub_cancel] at h₂
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

lemma clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : DecayLimit a u l f) (T : E →L[ℝ] F) :
    DecayLimit a (fun i j x => T (u i j x)) l (fun j x => T (f j x)) := by
  refine ⟨fun i => (h.term i).clm T, h.decay.clm T, fun k => ?_⟩
  have ht := (h.tends k).const_mul ‖T‖
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => decayNorm_nonneg ..) (fun i => ?_) ht
  change decayNorm a k (fun j x => T (f j x) - T (u i j x)) ≤ _
  simpa using (h.decay.sub (h.term i)).norm_clm T k

lemma ofReal {u : ι → J → ℝ → ℝ} {f : J → ℝ → ℝ} (h : DecayLimit a u l f) :
    DecayLimit a (fun i j x => (u i j x : ℂ)) l (fun j x => (f j x : ℂ)) :=
  h.clm Complex.ofRealCLM

lemma laplace_jet {u : ι → J → ℝ → ℂ} {f : J → ℝ → ℂ} (h : DecayLimit a u l f)
    (ha : 0 < a) {z : ℂ} (hz : z.re = 0) (k : ℕ) (j : J) :
    Tendsto (fun i => iteratedDeriv k (laplace (u i j)) z) l
      (𝓝 (iteratedDeriv k (laplace (f j)) z)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (h.tends 0).mul_const (∫ x : ℝ, |x| ^ k * Real.exp (-a * |x|))
  rw [zero_mul] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  rw [dist_comm, dist_eq_norm, ← h.decay.laplace_jet_sub (h.term i) (by simpa [hz])]
  exact (h.decay.sub (h.term i)).norm_laplace_jet ha hz k j

end DecayLimit

/-- Absolute summability in decay norms, with nonnegative weight. -/
structure DecaySeries (a : ℝ) (u : ι → J → ℝ → E) : Prop where
  nonneg : 0 ≤ a
  term (i : ι) : HasDecay a (u i)
  summable_norm (k : ℕ) : Summable (fun i => decayNorm a k (u i))

namespace DecaySeries

variable {u : ι → J → ℝ → E} (h : DecaySeries a u)
include h

lemma subtype (p : ι → Prop) : DecaySeries a (fun i : Subtype p => u i) :=
  ⟨h.nonneg, fun i => h.term i, fun k => (h.summable_norm k).subtype p⟩

private lemma bound (j : J) (k : ℕ) (i : ι) (x : ℝ) :
    ‖iteratedFDeriv ℝ k (u i j) x‖ ≤ decayNorm a k (u i) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp
    (mul_nonneg h.nonneg (abs_nonneg x)))).trans ((h.term i).le_norm le_rfl j x)

variable [CompleteSpace E]

lemma summable : Summable u :=
  Pi.summable.mpr (fun j => Pi.summable.mpr
    (fun x => (h.summable_norm 0).of_norm_bounded (fun i => by
      simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_zero]
        using h.bound j 0 i x)))

lemma eval (j : J) (x : ℝ) : (∑' i, u i) j x = ∑' i, u i j x := by
  rw [Pi.tsum_apply h.summable, Pi.tsum_apply (Pi.summable.mp h.summable j)]

private lemma tsum_aux :
    HasDecay a (∑' i, u i) ∧
    ∀ k, decayNorm a k (∑' i, u i) ≤ ∑' i, decayNorm a k (u i) := by
  refine hasDecay_and_norm_le _
    (fun k => tsum_nonneg (fun i => decayNorm_nonneg ..)) ?_ ?_
  · intro j
    rw [funext (h.eval j)]
    exact contDiff_tsum (fun i => (h.term i).smooth j) (fun k _ => h.summable_norm k)
      (fun k i x _ => h.bound j k i x)
  · intro k l hl j x
    rw [funext (h.eval j), ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedFDeriv_tsum_apply (fun i => (h.term i).smooth j) (fun k _ => h.summable_norm k)
        (fun k i x _ => h.bound j k i x) le_top,
      ← le_div_iff₀' (Real.exp_pos _)]
    refine tsum_of_norm_bounded ((h.summable_norm k).hasSum.div_const _) (fun i => ?_)
    rw [le_div_iff₀' (Real.exp_pos _), norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (h.term i).le_norm hl j x

lemma decay : HasDecay a (∑' i, u i) := h.tsum_aux.1

lemma norm (k : ℕ) : decayNorm a k (∑' i, u i) ≤ ∑' i, decayNorm a k (u i) :=
  h.tsum_aux.2 k

lemma limit :
    DecayLimit a (fun s : Finset ι => ∑ i ∈ s, u i) atTop (∑' i, u i) where
  term s := HasDecay.sum (fun i _ => h.term i)
  decay := h.decay
  tends k := squeeze_zero (fun _ => decayNorm_nonneg ..)
    (fun s => by
      rw [← h.summable.sum_add_tsum_compl (s := s), add_sub_cancel_left]
      exact (h.subtype _).norm k)
    (tendsto_tsum_compl_atTop_zero (fun i => decayNorm a k (u i)))

end DecaySeries

lemma HasDecay.laplace_jet_sum {u : ι → J → ℝ → ℂ}
    (hu : ∀ i, HasDecay a (u i)) (s : Finset ι) {z : ℂ} (hz : |z.re| < a) (k : ℕ) (j : J) :
    iteratedDeriv k (laplace ((∑ i ∈ s, u i) j)) z =
      ∑ i ∈ s, iteratedDeriv k (laplace (u i j)) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      (hu i).laplace_jet_add (HasDecay.sum (fun i _ => hu i)) hz, ih]

lemma DecaySeries.laplace_jet {u : ι → J → ℝ → ℂ} (h : DecaySeries a u)
    (ha : 0 < a) {z : ℂ} (hz : z.re = 0) (k : ℕ) (j : J) :
    HasSum (fun i => iteratedDeriv k (laplace (u i j)) z)
      (iteratedDeriv k (laplace ((∑' i, u i) j)) z) :=
  (h.limit.laplace_jet ha hz k j).congr
    (fun s => HasDecay.laplace_jet_sum h.term s (by simpa [hz]) k j)

lemma DecaySeries.seq {u : ℕ → J → ℝ → E} [CompleteSpace E] (h : DecaySeries a u) :
    DecayLimit a (fun n => ∑ i ∈ Finset.range n, u i) atTop (∑' i, u i) :=
  h.limit.comp tendsto_finset_range

lemma DecaySeries.exists_limit {u : ℕ → J → ℝ → E} [CompleteSpace E]
    (h : DecaySeries a (fun n => u (n+1) - u n)) (hu : HasDecay a (u 0)) :
    ∃ f, DecayLimit a u atTop f := by
  refine ⟨(∑' n, (u (n+1) - u n)) + u 0, ?_⟩
  simpa only [Finset.sum_range_sub, sub_add_cancel] using h.seq.add (.const hu)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
