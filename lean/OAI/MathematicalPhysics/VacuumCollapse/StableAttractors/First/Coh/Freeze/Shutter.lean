module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Freeze.Read
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Lens
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPMask
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Norm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierEuclid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobFourierGauge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierParamFT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTransform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Frozen planes: plane lists and kernel estimate (D6)

At a single event, given approximation of the waves by planes on a
small window after unitary rotation, we calculate responses. Arrays
on one or two noise indices, with square-root sum of squares norm.
A `Read` (in Read.lean) encodes approximate equality after rotation. `Kernel.reading`
lets us push through a real even compact multiplier with small derivative
losses; it gives the principal-symbol law on plane lists. For the
mass computation there are two halves: angular smoothness and
quadrature estimates; and this plane calculus to bound actual cubic
responses. `Focused` (in Lens) is the interface.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Freeze

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance StableAttractors.Price

open Stat
attribute [local instance] Run.curr

@[expose] public section

variable [Run] {I : ℋ Type} [∀ [Cur], Fintype I] {a : ℝ}

/-! ## Utilities on plane lists -/

def move [Trial] (x t : X 4) : X 4 := x + (len x / freq) • t

def mode {I : Type} (k : I → X 4) (t : X 4) (p : I → ℂ) : I → ℂ :=
  fun i => Torus.wave (k i) t * p i

lemma Budget.mode {p : ℋ (I → ℂ)} (hp : Budget a p) (k : ℋ (I → X 4)) (t : ℋ (X 4)) :
    Budget a (mode k t p) := by
  simpa only [Budget, rss, Freeze.mode, norm_mul, Torus.norm_wave, one_mul] using hp

section
variable {s : ℋ Spectrum} {x : ℋ (X 4)} {f : ℋ (I × Bool → Met)}
   {U : ℋ (MatC (I × Bool))} {q : ℋ (PlaneList I)}

lemma test_hard (ht : PlaneList.Test N s x f U q) (hx : Ev (x ≠ 0))
    (hs : Spectrum.Regular N s) (j : ℋ (I × Bool)) : N.Mag 0 (wave s x q j) := by
  have hi := ht.hard j.1
  have hb := (hs.k_sym x hx _ hi).val
  have he : Ev (‖wave s x q j‖ = ‖s.k x (q.xi j.1)‖) := by
    evt []; unfold wave sign; split <;> simp
  have le : Ev (‖q.xi j.1‖ ≤ ‖s.k x (q.xi j.1)‖) := by
    evt [hx, hs.k_time, hi.lo.ne_zero] with hx h hi
    exact (congrArg norm (h _ hx _ hi)).ge.trans
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm _ i.succ)
  change N.g.Dom (s.k x (q.xi j.1)) 1 at hb
  dominance only [he, hb, hi, le]

end

omit [Run] in
lemma row_val {I : Type} (s : Spectrum) (x : X 4) (q : PlaneList I) (i l : Fin 4) (t : X 4) :
    q.row s x ⟨[], i, l⟩ t = mode (wave s x q) t (fun j => pol s x q j i l) := by
  funext j
  rcases j with ⟨j, _|_⟩ <;>
    simp [PlaneList.row, Spectrum.mode, JetProbe.plane, mode, wave, sign, pol, Torus.conj_wave,
      mul_left_comm]

section
variable {s : ℋ Spectrum} {x : ℋ (X 4)} {f : ℋ (I × Bool → Met)}
   {U : ℋ (MatC (I × Bool))} {q : ℋ (PlaneList I)}
   {r : ℝ} {t : ℋ (X 4)}

lemma test_value (ht : PlaneList.Test N s x f U q)
    (ha : ∀ y : ℋ (X 4), Budget 0 (fun j => f j y)) (i l : Fin 4)
    (hr : 0 ≤ r) (hr' : r ≤ 0.46) (hb : N.Bd r t) :
    Read U 0 (1 - 2*r) (fun j => f j (move x t) i l)
      (mode (wave s x q) t (fun j => pol s x q j i l)) := by
  refine .of_actual (by price) (ht.circular.mono fun h => h.fidelity)
    (((ha _).entry i).entry l) ?_
  simpa [row_val, JetProbe.read, pds, move, show 0-(1-2*r)=-1+2*r by ring]
    using test_error ht ⟨[], i, l⟩ hr hr' hb

lemma pol_budget (ht : PlaneList.Test N s x f U q)
    (ha : ∀ y : ℋ (X 4), Budget 0 (fun j => f j y)) :
    Budget 0 (pol s x q) := by
  refine .pi fun i => .pi fun l => ?_
  have h := test_value ht ha i l le_rfl (by price) (t := 0) .zero
  simpa only [Budget, rss, mode, Torus.wave_zero, one_mul, Complex.norm_real] using h.est

end
end

open Filter MeasureTheory Topology
open scoped ComplexConjugate
open Torus (ft br cvol)

/-- Convert back from wavelength to ordinary scaled frequencies. -/
@[expose] public def symbol [Trial] (a : PDO.Symb 4 ℝ) : PDO.Symb 4 :=
  fun z => a (z.1, freq⁻¹ • z.2)

namespace Kernel

/-! ## Ordinary kernel formulas

Rewrite the quantization as an actual integral against a kernel,
at fixed center x, in wavelength coordinates. The kernel applied
to pure planes gives the symbol (exactly). Since it is real we can
work over ℂ even though the quantization takes a real part.
-/

section
variable {x : X 4} {f : X 4 → ℝ}

variable [Trial]

def cut (x : X 4) (f : X 4 → ℝ) (z : X 4) : ℝ :=
  DSS.snippet x f (freq⁻¹ • z)

lemma cut_eq (z : X 4) :
    cut x f z = DSS.mask (freq⁻¹ • z) * f (move x z) := by
  simp only [cut, DSS.snippet, smul_smul, move, div_eq_mul_inv, smul_eq_mul]

lemma cut_compact : HasCompactSupport (cut x f) :=
  (DSS.snippet_compact x f).comp_homeomorph (.smulOfNeZero _ (inv_ne_zero freq_pos.ne'))

lemma cut_cont (hx : x ≠ 0) (hf : ∀ y, y ≠ 0 → CAt 0 f y) : Continuous (cut x f) :=
  (DSS.snippet_reg hx hf).continuous.comp (by fun_prop)

lemma rescale (F : X 4 → X 4 → ℝ) :
    (∫ k, ∫ z, F (freq • k) (freq⁻¹ • z)) = ∫ k, ∫ z, F k z := by
  simp_rw [Measure.integral_comp_inv_smul_of_nonneg _ (F _) freq_pos.le]
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg _
    (fun k => ∫ z, F k z) freq (hR := freq_pos.le)]
  exact smul_inv_smul₀ (pow_ne_zero _ freq_pos.ne') _

lemma op_real (hx : x ≠ 0) (a : PDO.Symb 4 ℝ) :
    DSS.op (symbol a) f x =
      cvol 4 • ∫ k, ∫ z, ((a (x, k) : ℂ) * (Torus.wave (-k) z * cut x f z)).re := by
  unfold DSS.op
  rw [ite_eq_right hx, ← rescale]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun k => integral_congr_ae (ae_of_all _ fun z => ?_))
  simp only [Torus.wave_smul, symbol, smul_neg, inv_smul_smul₀ freq_pos.ne',
    cut, DSS.snippet]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    smul_eq_mul, Complex.ofReal_mul, mul_zero, Complex.mul_im, add_zero, zero_add]
  ring

end

def symb (a : PDO.Symb 4 ℝ) (x : X 4) (k : X 4) : ℂ := a (x, k)

def K (a : PDO.Symb 4 ℝ) (x : X 4) := ft (symb a x)

structure OK (a : PDO.Symb 4 ℝ) (x : X 4) : Prop where
  smooth : ContDiff ℝ (5 : ℕ) (symb a x)
  compact : HasCompactSupport (symb a x)
  even : ∀ k, a (x, -k) = a (x, k)

section
variable {x : X 4} {a : PDO.Symb 4 ℝ}

lemma OK.int (h : OK a x) : Integrable (K a x) :=
  Torus.integrable_ft_compact h.smooth h.compact

lemma OK.real (h : OK a x) (z : X 4) : conj (K a x z) = K a x z := by
  have e₁ := Torus.ft_conj (symb a x)
  have e₂ := Torus.ft_reflect (symb a x)
  rw [show (fun k => conj (symb a x k)) = symb a x by funext; simp [symb]] at e₁
  rw [show (fun k => symb a x (-k)) = symb a x by funext; simp [symb, h.even]] at e₂
  have g := congrFun e₁ (-z)
  simpa [K] using (congrFun e₂ z).trans g |>.symm

lemma OK.cont (h : OK a x) : Continuous (K a x) :=
  Torus.continuous_ft (h.smooth.continuous.integrable_of_hasCompactSupport h.compact)

variable [Trial]

lemma OK.op (h : OK a x) (hx : x ≠ 0) {f : X 4 → ℝ} (hf : ∀ y, y ≠ 0 → CAt 0 f y) :
    Complex.ofReal (DSS.op (symbol a) f x) =
      cvol 4 • ∫ z, K a x z * cut x f z := by
  let g := fun z => (cut x f z : ℂ)
  have hc : Integrable g :=
    ((cut_cont hx hf).integrable_of_hasCompactSupport cut_compact).ofReal
  have re {q : X 4 → ℂ} (hq : Integrable q) :
      (∫ z, (q z).re) = (∫ z, q z).re := integral_re hq
  have hi (k : X 4) :
      (∫ z, ((a (x, k) : ℂ) * (Torus.wave (-k) z * cut x f z)).re) =
      (symb a x k * ft g k).re := by
    rw [re ((Torus.integrable_wave hc _).const_mul _), integral_const_mul]
    rfl
  have hi' : Integrable (fun k => symb a x k * ft g k) :=
    (h.smooth.continuous.mul (Torus.continuous_ft hc)).integrable_of_hasCompactSupport
      h.compact.mul_right
  rw [op_real hx]
  simp_rw [hi]
  rw [re hi', Torus.integral_mul_ft
     (h.smooth.continuous.integrable_of_hasCompactSupport h.compact) hc]
  have e : conj (∫ z, K a x z * g z) = ∫ z, K a x z * g z := by
    rw [← integral_conj]; simp [g, h.real]
  rw [smul_eq_mul, Complex.ofReal_mul]
  exact congrArg ((cvol 4 : ℂ) * ·) (Complex.conj_eq_iff_re.mp e)

variable {I : Type} [Fintype I] {f : I → X 4 → ℝ} {U : MatC I}

lemma OK.rot (h : OK a x) (hx : x ≠ 0) (hf : ∀ i y, y ≠ 0 → CAt 0 (f i) y)
    (i : I) :
    let g := fun z => K a x z * rotate U (fun j => cut x (f j) z) i
    Integrable g ∧
    rotate U (fun j => DSS.op (symbol a) (f j) x) i = cvol 4 • ∫ z, g z := by
  have hg (j : I) : Integrable (fun z => U j i * (K a x z * cut x (f j) z)) :=
    ((h.cont.mul (Complex.continuous_ofReal.comp
      (cut_cont hx (hf j)))).integrable_of_hasCompactSupport
        (cut_compact.comp_left Complex.ofReal_zero).mul_left).const_mul _
  have e (z) : K a x z * rotate U (fun j => cut x (f j) z) i =
      ∑ j, U j i * (K a x z * cut x (f j) z) := by
    unfold rotate; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  simp only [e]
  refine ⟨integrable_finsetSum _ fun j _ => hg j, ?_⟩
  rw [integral_finsetSum _ (fun j _ => hg j), Finset.smul_sum]
  unfold rotate
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.op hx (hf j), integral_const_mul, mul_smul_comm]

end

lemma OK.plane {a : PDO.Symb 4 ℝ} {x : X 4} (h : OK a x)
    (k : X 4) (p : ℂ) :
    let g := fun z => K a x z * (Torus.wave k z * p)
    Integrable g ∧
    (a (x, k) : ℂ) * p = cvol 4 • ∫ z, g z := by
  have e (z) : K a x z * (Torus.wave k z * p) =
      (Torus.wave k z * K a x z) * p := by ring
  simp only [e]
  constructor
  · exact (Torus.integrable_wave h.int _).mul_const _
  rw [integral_mul_const, ← smul_mul_assoc]
  have he : cvol 4 • (∫ z, Torus.wave k z * K a x z) = symb a x k := by
    simp_rw [Torus.wave_comm k]
    exact congrFun (Torus.ift_ft_compact h.smooth h.compact) k
  rw [he]; rfl

lemma rss_integral {I : Type} [Fintype I] {g : I → X 4 → ℂ} {w : X 4 → ℝ}
    (hi : ∀ i, Integrable (g i)) (hw : Integrable w)
    (h : ∀ z, rss (fun i => g i z) ≤ w z) :
    rss (fun i => ∫ z, g i z) ≤ ∫ z, w z := by
  refine rss_le_dual (integral_nonneg fun z => (rss_nonneg _).trans (h z)) fun p => ?_
  simp only [← integral_mul_const, ← integral_finsetSum _ (fun i _ => (hi i).mul_const (p i))]
  exact norm_integral_le_of_norm_le (hw.mul_const _) (ae_of_all _ fun z =>
    (norm_sum_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h z) (rss_nonneg _)))

variable [Run] {I : ℋ Type} [∀ [Cur], Fintype I]

lemma budget_integral {g : ℋ (I → X 4 → ℂ)} {w : ℋ (X 4 → ℝ)} {b c : ℝ}
    (hi : Ev (∀ i, Integrable (g i)))
    (hw : N.g.MassDom volume w (freq^b))
    (h : ∀ z : ℋ (X 4), N.g.Dom (rss (fun i => g i z)) (freq ^ c * w z)) :
    Budget (c+b) (fun i => ∫ z, g i z) := by
  have hdom : N.g.Dom (rss (fun i => ∫ z, g i z)) (freq ^ c * ∫ z, ‖w z‖) := by
    intro ε hε
    have he : Ev (∀ z, rss (fun i => g i z) ≤ freq ^ ε * |freq ^ c * w z|) :=
      Ev.forall_iff.mpr fun z => (h z ε hε).mono fun h =>
        (le_abs_self _).trans h
    evt [hi, hw.int, he] with hi hw he
    have hc : 0 < freq ^ c := Real.rpow_pos_of_pos freq_pos c
    rw [Real.norm_of_nonneg (rss_nonneg _), abs_of_nonneg (mul_nonneg hc.le
      (integral_nonneg fun _ => norm_nonneg _)), ← integral_const_mul, ← integral_const_mul]
    refine rss_integral hi ((hw.norm.const_mul _).const_mul _) ?_
    simpa [abs_mul, abs_of_pos hc] using! he
  have hm : N.Bd c (N.val ^ c) := by dominance
  exact Scale.Bd.of_dom (hdom.trans (hm.mul (Scale.Bd.of_dom hw.bound)).dom)

/-! ## Hyperreal kernel estimates -/

variable {x : ℋ (X 4)} {a : ℋ (PDO.Symb 4 ℝ)} {σ : ℝ}

lemma support (h : Tame σ a) {d : ℝ} (hd : σ < d) :
    Ev (∀ x, x ≠ 0 → ∀ k, a (x, k) ≠ 0 → ‖k‖ ≤ freq ^ d) :=
  Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx =>
    Ev.forall_iff.mpr fun k => Ev.imp_iff.mpr fun hn => h.upper (x, k) hx hn d hd

lemma ok (h : Tame σ a) (hx : Ev (x ≠ 0)) : Ev (OK a x) := by
  have hs : Ev (∀ k, CAt (5 : ℕ) a (x, k)) :=
    Ev.forall_iff.mpr fun k => (h.sym (x, k) hx).uc 5 le_top
  evt [hx, h.even, support h (lt_add_one _), hs] with hx he hc hs
  refine ⟨?_, ?_, he x hx⟩
  · refine contDiff_iff_contDiffAt.mpr fun k => ?_
    exact Complex.ofRealCLM.contDiff.comp_contDiffAt k
      ((hs k).comp k (contDiffAt_const.prodMk contDiffAt_id))
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 _) fun k hk => mem_closedBall_zero_iff.mpr (hc _ hx k ?_)
    simpa [symb] using hk

lemma decay (h : Tame σ a) (hx : Ev (x ≠ 0)) (hσ : 0 < σ)
    (z : ℋ (X 4)) (n : ℕ) :
    N.g.Dom (K a x z) (N.val ^ (9*σ) * (br (z / (fun _ => N.val ^ σ)) ^ n)⁻¹) := by
  have hw (b : ℝ) : Ev (∀ _ : Fin 4, 0 < N.val ^ b) :=
    .all fun _ => Real.rpow_pos_of_pos N.pos b
  have hs : Ev (∀ᶠ y in 𝓝 x, ∀ k, symb a y k ≠ 0 → ∀ i, |k i| ≤ N.val ^ (2*σ)) := by
    evt [hx, support h (show σ < 2*σ by price)] with hx ha
    filter_upwards [eventually_ne_nhds hx] with y hy k hk i
    exact (norm_le_pi_norm _ _).trans (ha _ hy k (by simpa [symb] using hk))
  refine (Torus.sym_param_ft (f := fun z => symb a z.1 z.2) (m := ⊤)
    (cap := fun _ => N.val ^ σ / len x) (a := N.val ^ σ)
    (fun _ => N.val ^ (2*σ)) (fun _ => N.val ^ σ)
    (hw _) (hw _) (fun _ => by dominance only [hσ]) hs
    (fun k => ((h.sym (x, k) hx).clm Complex.ofRealCLM).mask le_top) z n).val.trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have he : Ev (N.val ^ σ * (N.val ^ (2*σ)) ^ 4 = N.val ^ (9*σ)) := by
    evt []
    rw [← Real.rpow_mul_natCast N.pos.le, ← Real.rpow_add N.pos]; congr 1; ring
  exact .of_le (by evt [he]; rw [he]; simp)

lemma decay_far (h : Tame σ a) (hx : Ev (x ≠ 0)) (hσ : 0 < σ)
    {z : ℋ (X 4)} {r : ℝ} (hr : σ < r) (hz : ¬ N.Bd r z) (b : ℝ) :
    N.g.Dom (K a x z) (N.val ^ b * (br (z / (fun _ => N.val ^ σ)) ^ 5)⁻¹) := by
  let y : ℋ (X 4) := z / (fun _ => N.val ^ σ)
  have he : Ev (y = (N.val ^ σ)⁻¹ • z) := by evt []; funext; simp [y, div_eq_inv_mul]
  have hp : Ev (0 < br y) := Ev.all (Torus.br_pos _)
  have hy : N.Lo (r-σ) (br y) := by
    dominance only [hz, he, hp, Ev.all (Torus.norm_le_br y)]
  obtain ⟨n, hn⟩ := exists_nat_gt ((9*σ-b)/(r-σ))
  refine (decay h hx hσ z (5+n)).trans ?_
  simp only [pow_add]
  change N.g.Dom (_ * (br y ^ 5 * br y ^ n)⁻¹) (_ * (br y ^ 5)⁻¹)
  dominance only [hp, hy, (div_lt_iff₀ (sub_pos.mpr hr)).mp hn]

variable {r : ℝ} {t y : ℋ (X 4)}

public lemma move_sub (ht : N.Bd r t) :
    N.g.Dom (move x t - x) (len x * N.val ^ (r-1)) := by
  simp only [move, add_sub_cancel_left]
  change N.g.Dom ((len x / N.val) • t) _
  dominance only [ht]

public lemma segment_len (hx : Ev (x ≠ 0)) (ht : N.Bd r t) (hr : r < 1)
    (hy : Ev (y ∈ segment ℝ x (move x t))) :
    Ev (y ≠ 0) ∧ N.g.Dom (len x) (len y) ∧
      N.g.Dom (len y - len x) (len x * N.val ^ (r-1)) := by
  have h : Ev (‖y - x‖ ≤ ‖move x t - x‖) := by
    evt [hy]
    simpa only [← dist_eq_norm, Metric.mem_closedBall] using
      (convex_closedBall x (dist (move x t) x)).segment_subset
        (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.mpr le_rfl) hy
  have hp : Ev (0 < len x) := hx.mono (fun h => len_pos.mpr h)
  have hd : N.g.Dom (len y - len x) (len x * N.val ^ (r-1)) := by
    refine Gauge.Dom.trans ?_ (move_sub (x := x) ht).norm
    refine Gauge.Dom.of_const (C := Real.sqrt (Fintype.card (Fin 4))) ?_
    evt [h]
    rw [abs_norm]
    exact (abs_len_sub_len_le y x).trans ((len_le _).trans
      (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)))
  have hl : Ev (0 < len y) := by dominance only [hp, hd, hr, Ev.all (len_nonneg y)]
  exact ⟨hl.mono fun h => len_pos.mp h, by dominance only [hp, hd, hr], hd⟩

public lemma ratio (hx : Ev (x ≠ 0)) (ht : N.Bd r t) (hr : r < 1) :
    N.Bd (r-1) (len (move x t) / len x - 1) := by
  have he : Ev (len (move x t) / len x - 1 = (len (move x t) - len x) / len x) :=
    hx.mono fun h => by rw [sub_div, div_self (len_ne_zero.mpr h)]
  dominance only [he, hx.mono (fun h => len_pos.mpr h),
    (segment_len hx ht hr (.all (right_mem_segment ..))).2.2]

lemma symbol_shift (hx : Ev (x ≠ 0)) (ht : N.Bd r t) (hr : r < 1)
    (h : Tame σ a) {k : ℋ (X 4)} (hk : N.Bd 0 k) :
    N.Bd (σ + (σ+(r-1))) (a (move x t, (len (move x t) / len x) • k) - a (x, k)) := by
  apply Scale.Bd.of_dom
  have hp := hx.mono fun h => len_pos.mpr h
  refine (Gauge.drift_segment
    (c := Sum.elim (fun _ => N.val ^ σ / len x) (fun _ => N.val ^ σ))
    (s := N.val ^ σ) (r := N.val ^ (σ+(r-1))) ?_ ?_).trans
      (by dominance)
  · intro z hz
    have hm : Ev (z.1 ∈ segment ℝ x (move x t)) := by
      evt [hz]
      obtain ⟨a, b, h₁, h₂, h₃, he⟩ := hz
      exact ⟨a, b, h₁, h₂, h₃, congrArg Prod.fst he⟩
    obtain ⟨hn, hl, _⟩ := segment_len hx ht hr hm
    refine ((h.sym _ hn).drift.lower le_top).cost ?_
    rintro (i|i)
    · change N.g.Dom (N.val ^ σ / len z.1) (N.val ^ σ / len x)
      dominance only [hl, hp]
    · exact .refl
  · rintro (i|i)
    · change N.g.Dom (N.val ^ σ / len x * (move x t - x) i) _
      dominance only [move_sub (x := x) ht, hp,
        Ev.all (norm_le_pi_norm (move x t - x) i)]
    · change N.g.Dom (N.val ^ σ * ((len (move x t) / len x) • k - k) i) _
      have hed : Ev ( ((len (move x t) / len x) • k - k) i =
          (len (move x t)/len x - 1) * k i) := .all (by simp [sub_mul])
      dominance only [hed, hk, ratio hx ht hr, Ev.all (norm_le_pi_norm k i)]

lemma mask_one {z : ℋ (X 4)} (hz : N.Bd r z) (hr : r < 1) :
    Ev (DSS.mask (freq⁻¹ • z) = 1) := by
  have h : Ev (2000 * len z < N.val) := by dominance only [hr, hz, sizes z]
  evt [h]
  refine DSS.mask_inner ?_
  rw [len_smul, abs_of_pos (inv_pos.mpr freq_pos)]
  change _ < freq at h
  price only [h, freq_pos]

variable {d e v : ℝ} {k : ℋ (I → X 4)} {p : ℋ (I → ℂ)}
  {f : ℋ (I → X 4 → ℝ)} {U : ℋ (MatC I)}

lemma mul_tail {r : ℋ ℂ} {w : ℋ ℝ} {z : ℋ (I → ℂ)} {a b c : ℝ}
    (hr : N.g.Dom r (N.val ^ a * w)) (hz : Budget b z) (hab : a+b ≤ c) :
    N.g.Dom (rss fun i => r * z i) (N.val ^ c * w) := by
  simp only [rss_mul]
  dominance! only [hr, hz.bd, hab]

/-- Freeze at window center. Integrate the difference (actual minus plane)
against the kernel. On the window (`N.Bd r`) use input accuracy.
Outside the window costs nothing, since kernel negligible with tails. -/
lemma center_error
    (hσ : 0 < σ) (hr : σ < r) (hr' : r < 1)
    (h : Tame σ a) (hx : Ev (x ≠ 0))
    (hf : Ev (∀ i z, z ≠ 0 → CAt 0 (f i) z))
    (hv : ∀ y : ℋ (X 4), Budget v (rotate U (fun i => f i y)))
    (hp : Budget e p)
    (he : ∀ z : ℋ (X 4), N.Bd r z →
      Budget (e-d) (rotate U (fun i => f i (move x z)) - mode k z p)) :
    Budget (e + 13*σ - d)
      (rotate U (fun i => DSS.op (symbol a) (f i) x) -
        (fun i => a (x, k i) * p i)) := by
  let err : ℋ (X 4 → I → ℂ) := fun z =>
    rotate U (fun i => cut x (f i) z) - mode k z p
  let g : ℋ (I → X 4 → ℂ) := fun i z => K a x z * err z i
  have hi : Ev (∀ i, Integrable (g i) ∧
      (rotate U (fun i => DSS.op (symbol a) (f i) x)) i - a (x, k i) * p i =
        (cvol 4 : ℂ) * ∫ z, g i z) := by
    evt [ok h hx, hx, hf] with ho hx hf
    intro i
    obtain ⟨h₁, e₁⟩ := ho.rot (U := U) hx hf i
    obtain ⟨h₂, e₂⟩ := ho.plane (k i) (p i)
    simp only [g, err, mode, Pi.sub_apply, mul_sub, e₁, e₂, integral_sub h₁ h₂]
    exact ⟨h₁.sub h₂, rfl⟩
  -- Kernel majorant uses one integrable weight for near and far.
  let c : ℋ (X 4) := fun _ => N.val ^ σ
  have hm : N.g.MassDom volume (fun z => (br (z/c) ^ 5)⁻¹) (N.val ^ (σ*4)) := by
    have hh : (fun [Cur] => ∏ i, c i) = fun [Cur] => N.val ^ (σ*4) := by
      funext
      simp only [c, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Real.rpow_mul_natCast N.pos.le]; norm_num
    rw [← hh]
    exact N.g.massDom_tail c (.all fun _ => Real.rpow_pos_of_pos N.pos σ)
  refine (((budget_integral (g := g) (hi.mono fun h i => (h i).1) hm
     (c := 9*σ+(e-d)) ?_).mul (N.const_bd (cvol 4 : ℂ))).up (by price)).congr ?_
  · intro z
    unfold g
    by_cases hz : N.Bd r z
    · refine mul_tail (c := 9*σ+(e-d)) (decay h hx hσ z 5)
        ((he z hz).congr ?_) le_rfl
      evt [mask_one hz hr'] with hm
      simp [err, cut_eq, hm]
    · have hk := decay_far h hx hσ hr hz (9*σ+(e-d) - max v e)
      refine mul_tail (c := 9*σ+(e-d)) hk (b := max v e) ?_ (by price)
      unfold err
      refine Budget.sub ?_ ((hp.mode k z).up (le_max_right ..))
      simp only [cut_eq, rotate_mul]
      refine ((hv _).mul (b := 0) ?_).up (by price)
      apply Scale.Bd.of_le
      evt []
      rw [Real.rpow_zero, Complex.norm_real, Real.norm_of_nonneg (DSS.mask_nonneg _)]
      exact DSS.mask_le_one _
  · evt [hi]; funext i; exact (hi i).2.symm

variable [∀ [Cur], Nonempty I]

lemma budget_mul {F : ℋ (I → ℝ)} (hp : Budget e p)
    (hf : ∀ i : ℋ I, N.Bd d (F i)) :
    Budget (e+d) (fun i => F i * p i) := by
  refine hp.pointwise fun i => ?_
  change N.g.Dom (F i * p i) (N.val ^ d * ‖p i‖)
  dominance! only [hf i]

/-- Freeze the action of a compact symbol on rotated planes over a small window.
The output estimate works throughout the *same* window; costs `13*σ` in
the exponent (including on the error). -/
public lemma reading (hσ : 0 < σ) (hr : σ < r) (hd : 0 < d) (hd' : d ≤ 1-r)
    (h : Tame σ a) (hx : Ev (x ≠ 0))
    (hu : Ev (Orth U))
    (hf : Ev (∀ i z, z ≠ 0 → CAt 0 (f i) z))
    (hv : ∀ y : ℋ (X 4), Budget v (fun i => f i y))
    (hk : ∀ i : ℋ I, N.Bd 0 (k i))
    (he : ∀ z : ℋ (X 4), N.Bd r z →
      Read U e d (fun i => f i (move x z)) (mode k z p))
    (ht : N.Bd r t) :
    Read U (e + 13*σ) d (fun i => DSS.op (symbol a) (f i) (move x t))
      (mode k t (fun i => a (x, k i) * p i)) := by
  have hr' : r < 1 := by price
  -- Recenter on evaluation point. Same window by subpower conventions.
  let y : ℋ (X 4) := move x t
  let r' : ℋ ℝ := len y / len x
  let k' : ℋ (I → X 4) := fun i => r' • k i
  have hy := (segment_len hx ht hr' (y := y) (.all (right_mem_segment ..))).1
  have hb : N.Bd 0 r' := by
    have hb : N.Bd (r-1) (r'-1) := ratio hx ht hr'
    dominance only [hb, hr']
  have hp := (he _ ht).est
  have he' (z : ℋ (X 4)) (hz : N.Bd r z) :
      Budget (e-d)
        (rotate U (fun i => f i (move y z)) - mode k' z (mode k t p)) := by
    refine (he (t + r' • z) (ht.add ((hb.smul hz).mono (by price)))).error.congr ?_
    evt [hx]
    have em : move x (t + r' • z) = move y z := by
      rw [move, smul_add, smul_smul, ← add_assoc]
      change y + _ = y + _
      congr 2
      dsimp only [r']; field_simp [(len_pos.mpr hx).ne']
    rw [em]
    congr 1
    funext; simp only [mode, Torus.wave_add, Torus.wave_smul, k']; ring
  have hv' (z : ℋ (X 4)) : Budget v (rotate U (fun i => f i z)) :=
    .of_le (hv z).bd (hu.mono fun h => (h.rss_rotate _).le)
  have ce := center_error hσ hr hr' h hy hf hv' hp he'
  -- Can return to the original center for symbol evaluation.
  let b := σ+(σ+(r-1))
  have bs (i : ℋ I) : N.Bd b (a (y, k' i) - a (x, k i)) :=
    symbol_shift hx ht hr' h (hk i)
  have bs₀ (i : ℋ I) : N.Bd σ (a (x, k i)) := .of_dom (h.sym _ hx).val
  refine .of_error hd.le ?_ ?_
  · refine ((budget_mul (F := fun i => a (x, k i)) hp bs₀).up (by price)).congr ?_
    evt []; funext; simp only [mode]; ring
  · refine (ce.add ((budget_mul (F := fun i => a (y, k' i) - a (x, k i))
      hp bs).up (by price!))).congr ?_
    evt []; funext; simp only [mode, Pi.sub_apply, Complex.ofReal_sub]; ring

end Kernel

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Freeze
