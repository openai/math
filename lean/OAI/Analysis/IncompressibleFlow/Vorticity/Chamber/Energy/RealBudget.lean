module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Energy.RealEngine
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
public import OAI.Analysis.PotentialTheory.BiotSavart.Periodic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-! # Tools to estimate weighted derivative budgets

Mixed products here are the ones in `PairCost`: products of derivatives of
the velocity gradient and the PDE unknown costed in L² at a derivative rate
R. In both regimes considered here one can close a simultaneous `Budget`:

* When velocity has prescribed high derivative bounds, take R sufficiently
  high to recover the same low sup bounds for the gradient under differentiation
  (discounting by R). See `Scale`, `Peak`.
* For active equations with only low bounds, use Gagliardo–Nirenberg;
  see `chamber_pair`.

Also standard costs to go in and out of budgets and use them in estimates.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Filter Set _root_.MeasureTheory
open scoped Topology ContDiff NormEstimates.FastNormed FastVector

namespace Vorticity.Chamber.Energy

open scoped FastVorticity

section
variable {k j : ℕ} {B L R M N : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : R3 → E}

/-- As `Budget` but in sup norm. -/
def Peak (k : ℕ) (R : ℝ) (f : R3 → E) (M : ℝ) : Prop :=
  ∀ is : List (Fin 3), is.length ≤ k → ∀ x, ‖iteratedPartialDeriv is f x‖ ≤ R^is.length * M

lemma Budget.add (h : Budget k L R f M) (h' : Budget k L R g N)
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    Budget k L R (f+g) (M+N) := by
  intro is hi
  have h₀ := hf.of_le (show (is.length : ℕ∞ω) ≤ k from Nat.cast_le.mpr hi)
  have h₁ := hg.of_le (show (is.length : ℕ∞ω) ≤ k from Nat.cast_le.mpr hi)
  rw [show iteratedPartialDeriv is (f+g) = _ from funext fun x =>
    iteratedPartialDeriv_add_pi is h₀.contDiffAt h₁.contDiffAt, mul_add]
  exact (perL2_add_le _ (continuous_iteratedPartialDeriv_of_contDiff h₀)
    (continuous_iteratedPartialDeriv_of_contDiff h₁)).trans (add_le_add (h is hi) (h' is hi))

/-- Choose a steep derivative discount (typically at the threshold here). -/
structure Scale (k : ℕ) (B L R : ℝ) : Prop where
  two : 2 ≤ B
  pos : 0 < L
  le : L ≤ B
  inv : L⁻¹ ≤ B
  rate : ↑(k+1).factorial * B ≤ R

lemma Scale.one (s : Scale k B L R) : 1 ≤ R :=
  le_trans (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (k+1).factorial_pos)
    (one_le_two.trans s.two)) s.rate

lemma Scale.Rpos (s : Scale k B L R) : 0 < R := zero_lt_one.trans_le s.one

lemma Scale.peaks (s : Scale k B L R) {n : ℕ} (hf : SpatiallyPeriodic n L f) (hn : k < n)
    (h : bcNorm n f ≤ B*M) :
    ((∀ x, ‖f x‖ ≤ M) → Peak k R f M) ∧
    ((∀ x, ‖fderiv ℝ f x‖ ≤ M) → ∀ i, Peak k R (partialDeriv i f) M) := by
  suffices ∀ a : List (Fin 3), a.length ≤ 1 →
      (∀ x, ‖iteratedPartialDeriv a f x‖ ≤ M) → Peak k R (iteratedPartialDeriv a f) M from
    ⟨this [] (by decide), fun h i => this [i] le_rfl (fun x => (norm_partialDeriv_le i).trans (h x))⟩
  intro a ha hl b hb x
  rcases b.length.eq_zero_or_pos with hz | hz
  · simpa [List.length_eq_zero_iff.mp hz] using hl x
  have hm := (norm_nonneg _).trans (hl x)
  have hd : (b++a).length ≤ k+1 := by simpa using add_le_add hb ha
  have hi := hd.trans hn
  rw [← iteratedPartialDeriv_append]
  apply (norm_iteratedPartialDeriv_le _ (hf.smooth.of_le (Nat.cast_le.mpr hi)).contDiffAt).trans
  calc
    _ ≤ (B*M) * (b++a).length.factorial := by
      simpa using ((hf.jetOn s.pos x (mem_univ _)).weaken h).iter_le zero_lt_one hi
    _ ≤ (B*M) * (k+1).factorial :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.factorial_le hd))
        (mul_nonneg (zero_le_two.trans s.two) hm)
    _ ≤ _ := by
      rw [mul_comm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (s.rate.trans (le_self_pow₀ s.one hz.ne')) hm

lemma Peak.budget (h : Peak k R f M) (s : Scale k B L R) :
    Budget k L R f (B^2*M) := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (h [] (by simp) 0)
  intro is hi
  apply (perL2_le_const s.pos (fun x _ => h _ hi x)).trans
  rw [mul_assoc, mul_comm (B^2)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hM) (pow_nonneg s.Rpos.le _)
  pay [s.pos, s.two, s.le]

lemma grad_le (hf : SpatiallyPeriodic k L f) (hL : 0 < L) (hk : 1 ≤ k) (x : R3) :
    ‖fderiv ℝ f x‖ ≤ bcNorm k f := by
  simpa using (hf.jetOn hL x (mem_univ _)).fderiv_le zero_lt_one hk

lemma Scale.budgets (s : Scale k B L R) {n : ℕ} (hf : SpatiallyPeriodic n L f) (hn : k < n)
    (h : bcNorm n f ≤ M) :
    Budget k L R f (B^2*M) ∧ ∀ i, Budget k L R (partialDeriv i f) (B^2*M) := by
  have h₀ x := (hf.norm_le s.pos x).trans h
  have hM := (norm_nonneg _).trans (h₀ 0)
  have p := s.peaks hf hn (h.trans (le_mul_of_one_le_left hM (one_le_two.trans s.two)))
  exact ⟨(p.1 h₀).budget s, fun i => (p.2 (fun x => (grad_le hf s.pos (by omega) x).trans h)
    i).budget s⟩

open scoped Real

lemma Budget.jetNorm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : R3 → E} (h : Budget k L R f M) (s : Scale k B L R)
    {n : ℕ} (hf : SpatiallyPeriodic n L f) (hn : k ≤ n) (hj : j+2 ≤ k) :
    JetBoundOn j 1 1 f univ ((j+1) * (B^12 * (√(3^k) * (R^k*M)))) := by
  have := s.Rpos
  have := h.nonneg
  let P := (√(3^k) * (R^k*M))
  have hd i (hi : i ≤ k) : perHd L i f ≤ P := by
    refine (perHd_le_of_iteratedPartialDeriv L (C := R^i*M) (by positivity) ?_).trans
      (mul_le_mul ?_ ?_ (by positivity) (Real.sqrt_nonneg _))
    · rintro is rfl; exact h _ hi
    · exact Real.sqrt_le_sqrt (by push_cast; exact pow_le_pow_right₀ (by norm_num) hi)
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ s.one hi) h.nonneg
  have hs : ContDiff ℝ j f := hf.smooth.of_le (Nat.cast_le.mpr (by omega))
  refine fun x _ => jetAt_unit hs.contDiffAt fun i hi => ?_
  apply (norm_iteratedFDeriv_le_perHd s.pos le_rfl (s := 2) (by decide)
    (hf.smooth.of_le (Nat.cast_le.mpr (by omega))) hf.per x).trans
  have hp : 0 ≤ P := by unfold P; positivity
  pay [hp, s.pos, s.le, s.inv, s.two, hd i (by omega), hd (i+2) (by omega),
    perHd_nonneg L i f, perHd_nonneg L (i+2) f]

/-! ## Sup × L² -/

section Mixed

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u : R3 → F}

private lemma mixed (hf : Peak k R f M) (hu : Budget k L R u N)
    (cu : ContDiff ℝ k u)
    {a b : List (Fin 3)} (hj : j ≤ k) (hab : a.length+b.length = j) :
    Paid L (fun x => ‖iteratedPartialDeriv a f x‖ * ‖iteratedPartialDeriv b u x‖) (R^j*(M*N)) := by
  have hb : b.length ≤ k := by omega
  have ha := hf a (by omega)
  have hp := (norm_nonneg _).trans (ha 0)
  rw [← hab, pow_add, mul_mul_mul_comm (R^a.length) (R^b.length)]
  refine ((Paid.norm (continuous_iteratedPartialDeriv_of_contDiff
    (cu.of_le (Nat.cast_le.mpr hb))) (hu b hb)).scale hp).mono
    fun x => mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _)

lemma Peak.bilin (hf : Peak k R f M) (hu : Budget k L R u N)
    (cf : ContDiff ℝ k f) (cu : ContDiff ℝ k u)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (S : E →L[ℝ] F →L[ℝ] G) :
    Budget k L R (fun x => S (f x) (u x)) (2^k * (‖S‖ * (M*N))) := by
  intro is hi
  rw [mul_left_comm (R^is.length) (2^k), mul_left_comm (R^is.length) ‖S‖]
  have h b := (mixed hf hu cu hi (length_pdLeft_add is b)).scale (norm_nonneg S)
  refine Paid.le ((Paid.subsets h hi).mono fun x => ?_)
  rw [iteratedPartialDeriv_bil is S (cf.of_le (Nat.cast_le.mpr hi)).contDiffAt
    (cu.of_le (Nat.cast_le.mpr hi)).contDiffAt]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [← mul_assoc]
  exact S.le_opNorm₂ ..

end Mixed

variable {v : R3 → R3}

lemma pair_partialDeriv (h : ∀ j ≤ k, ∀ i a b, List.length a + List.length b = j →
      Paid L (fun x => ‖iteratedPartialDeriv a (partialDeriv i v) x‖ *
        ‖iteratedPartialDeriv b f x‖) (R^j*M)) :
    PairCost k L R v f M := by
  intro j hj a b ha hb
  cases a using List.reverseRecOn with
  | nil => simp at ha
  | append_singleton a i =>
    rw [iteratedPartialDeriv_append]
    exact h j hj i a b (by simp at hb; omega)

lemma Budget.pair (h : Budget k L R f N) (cf : ContDiff ℝ k f)
    (hv : ∀ i, Peak k R (partialDeriv i v) M) : PairCost k L R v f (M*N) :=
  pair_partialDeriv fun _ hj i _ _ hab => mixed (hv i) h cf hj hab

lemma PairCost.mono (h : PairCost k L R v f M) (hR : 0 ≤ R) (hm : M ≤ N) :
    PairCost k L R v f N :=
  fun _ hj _ _ ha hb => (h _ hj _ _ ha hb).weaken (by gcongr)

variable [KernelTheory]

/-! ## Budget costs for Biot–Savart -/

private lemma iteratedPartialDeriv_biotSavart (hL : 0 < L)
    (is : List (Fin 3)) (hv : ContDiff ℝ is.length v) :
    iteratedPartialDeriv is (biotSavart L v) = biotSavart L (iteratedPartialDeriv is v) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [iteratedPartialDeriv_cons, iteratedPartialDeriv_cons, ih (hv.of_le (by gcongr; simp)),
      biotSavart_partialDeriv
        (contDiff_iteratedPartialDeriv hv is (by rw [add_comm]; simp)) (.inl hL)]

lemma Budget.biotSavart (h : Budget k L R v M) (hv : SpatiallyPeriodic (k+1) L v) (hL : 0 < L) :
    Budget k L R (PotentialTheory.BiotSavart.biotSavart L v) (bsPerC * L * M) := by
  intro is hi
  have hi' : (is.length : ℕ∞ω)+1 ≤ k+1 := by gcongr
  rw [iteratedPartialDeriv_biotSavart hL _
    (hv.smooth.of_le (le_self_add.trans hi')), mul_left_comm (R^is.length)]
  exact (perL2_biotSavart hL (contDiff_iteratedPartialDeriv hv.smooth is (by rwa [add_comm]))
    (hv.per.iteratedPartialDeriv is)).trans
    (mul_le_mul_of_nonneg_left (h is hi) (mul_nonneg bsPerC_pos.le hL.le))

lemma Budget.biotSavart_curl (h : Budget k L R v M) (hv : SpatiallyPeriodic (k+1) L v) (hL : 0 < L) :
    Budget k L R (PotentialTheory.BiotSavart.biotSavart L (curl v)) (bsPerC * M) := by
  intro is hi
  have hi' : (is.length : ℕ∞ω)+1 ≤ k+1 := by gcongr
  have he : iteratedPartialDeriv is (curl v) = curl (iteratedPartialDeriv is v) :=
    funext fun x => curl_op.iteratedPartialDeriv_comm _ (hv.smooth.of_le hi').contDiffAt
  rw [iteratedPartialDeriv_biotSavart hL _
    (contDiff_curl hv.smooth hi'), he, mul_left_comm (R^is.length)]
  exact (perL2_biotSavart_curl hL (contDiff_iteratedPartialDeriv hv.smooth is (by rwa [add_comm]))
    (hv.per.iteratedPartialDeriv is)).trans
    (mul_le_mul_of_nonneg_left (h is hi) bsPerC_pos.le)

lemma Budget.partialDeriv_biotSavart (h : Budget k L R v M)
    (hv : SpatiallyPeriodic (k+1) L v) (hL : 0 < L) (i : Fin 3) :
    Budget k L R (partialDeriv i (PotentialTheory.BiotSavart.biotSavart L v)) (bsPerC * M) := by
  intro is hi
  have hi' : (is.length : ℕ∞ω)+1 ≤ k+1 := by gcongr
  have he : iteratedPartialDeriv is (partialDeriv i v) = partialDeriv i (iteratedPartialDeriv is v) :=
    funext fun x => iteratedPartialDeriv_partialDeriv _ _ (hv.smooth.of_le hi').contDiffAt
  have hs : ContDiff ℝ 1 (iteratedPartialDeriv is v) :=
    contDiff_iteratedPartialDeriv hv.smooth is (by rwa [add_comm])
  rw [← biotSavart_partialDeriv (hv.smooth.of_le le_add_self)
    (.inl hL), iteratedPartialDeriv_biotSavart hL _ (contDiff_partialDeriv hv.smooth i hi'),
    he, biotSavart_partialDeriv hs (.inl hL), mul_left_comm (R^is.length)]
  exact (perL2_partialDeriv_biotSavart hL hs (hv.per.iteratedPartialDeriv is) i).trans
    (mul_le_mul_of_nonneg_left (h is hi) bsPerC_pos.le)

end

end Vorticity.Chamber.Energy

end

noncomputable section

open Set _root_.MeasureTheory
open scoped ContDiff NormEstimates.FastNormed FastVector

namespace Vorticity.Chamber.Energy

open scoped FastVorticity

/-! ## Tame product estimate on a torus

This is the Gagliardo–Nirenberg input. For a scalar with sup bounded by
one, consider the moment of a derivative of order j, the integral of its
absolute value to power 2k/j (order zero: just use the sup bound). Log
convexity up to constants follows from integration by parts. Scaling
differently at each order gives a discrete maximum principle.
-/

namespace GN

/- Signed power, for integration by parts testing against d^j f. -/

def signed (p x : ℝ) : ℝ := if 0 ≤ x then x^p else -((-x)^p)

lemma d_signed {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (signed p) (p*|x|^(p-1)) x := by
  have pos (hx : 0 ≤ x) : HasDerivWithinAt (signed p) (p*|x|^(p-1)) (Ici 0) x := by
    rw [abs_of_nonneg hx]
    exact (Real.hasDerivAt_rpow_const (.inr hp.le)).hasDerivWithinAt.congr_of_mem
      (fun _ hy => ite_eq_left hy) hx
  have neg (hx : x ≤ 0) : HasDerivWithinAt (signed p) (p*|x|^(p-1)) (Iic 0) x := by
    have h := ((hasDerivAt_id' x).neg.rpow_const (.inr hp.le)).neg
    simp at h
    rw [abs_of_nonpos hx]
    refine h.hasDerivWithinAt.congr_of_mem (fun y hy => ?_) hx
    rcases (mem_Iic.mp hy).eq_or_lt with rfl | hy
    · simp [signed, Real.zero_rpow (show p ≠ 0 by linarith)]
    · exact ite_eq_right hy.not_ge
  rcases lt_trichotomy x 0 with h | h | h
  · exact (neg h.le).hasDerivAt (Iic_mem_nhds h)
  · simpa using (neg h.le).union (pos h.ge)
  · exact (pos h.le).hasDerivAt (Ici_mem_nhds h)

lemma c_signed {p : ℝ} (hp : 1 < p) : ContDiff ℝ 1 (signed p) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (d_signed hp x).differentiableAt, ?_⟩
  rw [show deriv (signed p) = _ from funext fun x => (d_signed hp x).deriv]
  exact continuous_const.mul (continuous_id'.abs.rpow_const fun _ => .inr (by linarith))

lemma mul_signed {p : ℝ} (hp : 1 ≤ p) (x : ℝ) :
    x * signed (p-1) x = |x|^p := by
  have h := (Real.rpow_add_of_nonneg (abs_nonneg x) zero_le_one (sub_nonneg.mpr hp))
  rw [add_sub_cancel, Real.rpow_one] at h
  rw [h]
  unfold signed
  split
  · rw [abs_of_nonneg (by assumption : 0 ≤ x)]
  · rw [abs_of_neg (not_le.mp ‹¬0 ≤ x›), neg_mul, mul_neg]

/- Moment densities. `fee` gives a common-root bound on arguments
from an upper bound on the corresponding P values. -/

def P (k j : ℕ) (x : ℝ) :=
  if j = 0 then 0 else |x|^(2*k/j : ℝ)

variable {k j : ℕ}

lemma p_cont : Continuous (P k j) := by
  unfold P
  split
  · exact continuous_const
  · exact continuous_id'.abs.rpow_const fun _ => .inr (by positivity)

lemma p_nonneg (x : ℝ) : 0 ≤ P k j x := by unfold P; split <;> positivity

open scoped Real

lemma root {S : ℝ} (hs : 0 ≤ S) (hk : 0 < k) : ∃ r : ℝ, 0 ≤ r ∧ (r^k)^2 = S :=
  ⟨√S ^ ((k : ℝ)⁻¹), Real.rpow_nonneg (Real.sqrt_nonneg _) _,
    by rw [Real.rpow_inv_natCast_pow (Real.sqrt_nonneg _) hk.ne', Real.sq_sqrt hs]⟩

lemma charge {r : ℝ} (hr : 0 ≤ r) (hj : 0 < j) : (r^j)^(2*k/j : ℝ) = (r^k)^2 := by
  rw [← Real.rpow_natCast_mul hr, ← pow_mul, ← Real.rpow_natCast]
  push_cast
  rw [mul_div_cancel₀ _ (by positivity), mul_comm (2 : ℝ)]

lemma fee {x r : ℝ} (hk : 0 < k) (hr : 0 ≤ r)
    (hx : j = 0 → |x| ≤ 1) (h : P k j x ≤ (r^k)^2) : |x| ≤ r^j := by
  rcases j.eq_zero_or_pos with rfl | hj
  · simpa using hx rfl
  rw [P, ite_eq_right hj.ne'] at h
  exact (Real.rpow_le_rpow_iff (abs_nonneg _) (pow_nonneg hr _)
    (by positivity : 0 < (2*k/j : ℝ))).mp (h.trans (charge hr hj).ge)

lemma p_gt (h : j+1 < k) : 1 < (2*k/(j+1)-1 : ℝ) := by
  rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
  have : (j : ℝ)+1 < k := by exact_mod_cast h
  linarith

lemma triple {x y z : ℝ} (h : j+1 < k) (hx : j = 0 → |x| ≤ 1) :
    |x| * |y|^(2*k/(j+1)-2 : ℝ) * |z| ≤
      P k j x + P k (j+1) y + P k (j+2) z := by
  have hk : 0 < k := by omega
  let p : ℝ := 2*k/(j+1)
  have hp : 0 ≤ p-2 := by unfold p; linarith only [p_gt h]
  have X : 0 ≤ P k j x := p_nonneg _
  have Y : 0 ≤ P k (j+1) y := p_nonneg _
  have Z : 0 ≤ P k (j+2) z := p_nonneg _
  obtain ⟨r, hr, e⟩ := root (add_nonneg (add_nonneg X Y) Z) hk
  have le := (le_add_of_nonneg_right Z).trans e.ge
  have hx := fee hk hr hx ((le_add_of_nonneg_right Y).trans le)
  have hy := fee hk hr (by simp) ((le_add_of_nonneg_left X).trans le)
  have hz := fee hk hr (by simp) ((le_add_of_nonneg_left (add_nonneg X Y)).trans e.ge)
  rw [mul_right_comm]
  calc
    _ ≤ (r^j * r^(j+2)) * (r^(j+1))^(p-2) :=
      mul_le_mul (mul_le_mul hx hz (abs_nonneg _) (pow_nonneg hr _))
        (Real.rpow_le_rpow (abs_nonneg _) hy hp) (Real.rpow_nonneg (abs_nonneg _) _)
        (mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _))
    _ = _ := by
      rw [show r^j * r^(j+2) = (r^(j+1))^2 by ring, ← Real.rpow_two,
        ← Real.rpow_add_of_nonneg (pow_nonneg hr _) (by norm_num) hp, add_sub_cancel, ← e]
      simpa [p] using charge (k := k) hr (Nat.succ_pos j)

/- Log-convex weights: w(j+1)/w(j) geometric with ratio `factor k`.
This gains a small factor in front of the RHS of the triple inequality
when transferring a derivative in the moment estimate below. -/

def factor (k : ℕ) : ℝ := 8 * (k+1)
def w (k : ℕ) : ℕ → ℝ
| 0 => 1
| j+1 => factor k ^ j * w k j

lemma factor_bound : 1 ≤ factor k := by unfold factor; linarith

lemma w_bound : 1 ≤ w k j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ factor_bound) ih

variable {L : ℝ}

/- r_j = factor k ^ j. Pointwise IBP estimate:
for the chain r_j ∂u=v, r_{j+1} ∂v=z, the middle density is at most
a quarter of the total, modulo an exact derivative. -/

lemma point {u v z : R3 → ℝ} {i : Fin 3} {x : R3}
    (h : j+1 < k) (hx : j = 0 → |u x| ≤ 1) (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x)
    (e₁ : factor k ^ j * partialDeriv i u x = v x)
    (e₂ : factor k ^ (j+1) * partialDeriv i v x = z x) :
    4 * P k (j+1) (v x) ≤
      4 * factor k ^ j * partialDeriv i (fun y => u y * signed (2*k/(j+1)-1) (v y)) x
      + (P k j (u x) + P k (j+1) (v x) + P k (j+2) (z x)) := by
  let p : ℝ := 2*k/(j+1)
  have hp : 1 < p-1 := p_gt h
  have hp' : 0 < p-1 := zero_lt_one.trans hp
  have hb := d_signed hp (v x)
  have hf : 0 < factor k := zero_lt_one.trans_le factor_bound
  have hm : P k (j+1) (v x) = v x * signed (p-1) (v x) := by
    rw [mul_signed (by linarith : 1 ≤ p), P, ite_eq_right (by omega)]
    push_cast; rfl
  have hs : DifferentiableAt ℝ (fun y => signed (p-1) (v y)) x := hb.differentiableAt.comp x hv
  rw [← sub_le_iff_le_add', partialDeriv_mul i hu hs,
    partialDeriv_comp i hb.differentiableAt hv, hb.hasFDerivAt.fderiv]
  calc
    _ = -(4 * (p-1) / factor k * (u x * |v x| ^ (p-2) * z x)) := by
      rw [hm]
      conv_lhs => lhs; rhs; lhs; rw [← e₁]
      rw [← e₂, pow_succ, show p-1-1=p-2 by ring]
      simp
      field_simp
      ring
    _ ≤ |u x| * |v x| ^ (p-2) * |z x| := by
      apply (neg_le_abs _).trans
      rw [abs_mul, abs_of_pos (show 0 < 4*(p-1)/factor k by positivity), abs_mul, abs_mul,
        abs_of_nonneg (show 0 ≤ |v x| ^ (p-2) by positivity)]
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [div_le_one hf]
      have : p ≤ 2*k := div_le_self (by positivity) (by linarith)
      unfold factor; linarith
    _ ≤ _ := triple h hx

def moment (k : ℕ) (L : ℝ) (g : List (Fin 3) → R3 → ℝ) (a : List (Fin 3)) :=
  ∫ x in perBox L, P k a.length (g a x)

/-- Weighted derivatives (one coordinate). -/
structure Chain (k : ℕ) (L : ℝ) (g : List (Fin 3) → R3 → ℝ) (M : ℝ) : Prop where
  reg {a} : List.length a ≤ k → SpatiallyPeriodic 1 L (g a)
  low {a} (x) : List.length a = 0 → |g a x| ≤ 1
  high {a} : List.length a = k → perL2 L (g a) ≤ M
  step {a} (ha : List.length a ≤ k) (i : Fin 3) (x) :
    factor k ^ a.length * partialDeriv i (g a) x = g (i::a) x

namespace Chain

variable {M : ℝ} {g : List (Fin 3) → R3 → ℝ} (c : Chain k L g M) {a : List (Fin 3)}
include c

lemma cont (ha : a.length ≤ k) :
    Continuous (fun x => P k a.length (g a x)) :=
  p_cont.comp (c.reg ha).smooth.continuous

lemma recur (hL : 0 < L) (h : a.length+1 < k) (i : Fin 3) :
    4 * moment k L g (i::a) ≤
      moment k L g a + moment k L g (i::a) + moment k L g (i::i::a) := by
  let φ := signed (2*k/(a.length+1)-1)
  let F x := g a x * φ (g (i::a) x)
  have ha : a.length ≤ k := by omega
  have hu := c.reg ha
  have hv := c.reg (a := i::a) h.le
  have hF : ContDiff ℝ 1 F := hu.smooth.mul ((c_signed (p_gt h)).comp hv.smooth)
  have hzero := integral_perBox_partialDeriv hL hF (hu.per.mul (hv.per.comp φ)) i
  have hi := (continuous_integrableOn_perBox
    (hf := (continuous_partialDeriv_of_contDiff hF i)) L).const_mul (4 * factor k ^ a.length)
  have h₁ := continuous_integrableOn_perBox (hf := (c.cont ha)) L
  have h₂ := continuous_integrableOn_perBox (hf := (c.cont (a := i::a) h.le)) L
  have h₃ := continuous_integrableOn_perBox (hf := (c.cont (a := i::i::a) h)) L
  conv_rhs => rw [← zero_add (_+_+_), ← mul_zero (4 * factor k ^ a.length), ← hzero]
  unfold moment
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add' h₁ h₂,
    ← integral_add' (h₁.add h₂) h₃, ← integral_add' hi ((h₁.add h₂).add h₃)]
  exact integral_mono (h₂.const_mul _) (hi.add ((h₁.add h₂).add h₃)) fun x =>
    point h (c.low x) (hu.smooth.differentiable one_ne_zero x)
      (hv.smooth.differentiable one_ne_zero x) (c.step ha i x)
      (c.step (a := i::a) h.le i x)

lemma nonneg : 0 ≤ M :=
  (perL2_nonneg ..).trans (c.high (a := List.replicate k 0) (by simp))

lemma bound (hL : 0 < L) (ha : a.length ≤ k) :
    Paid L (fun x => √(P k a.length (g a x))) M := by
  refine ⟨_, (c.cont ha).sqrt, le_rfl, ?_⟩
  rw [perL2]
  simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (p_nonneg _)]
  refine Real.sqrt_le_iff.mpr ⟨c.nonneg, ?_⟩
  classical
  let s := (Finset.range (k+1)).biUnion (pdLists 3)
  have mem a : a ∈ s ↔ a.length ≤ k := by simp [s, mem_pdLists]
  obtain ⟨b, hb, max⟩ := s.exists_max_image (moment k L g) ⟨a, (mem a).mpr ha⟩
  apply (max a ((mem _).mpr ha)).trans
  cases b with
  | nil => simpa [moment, P] using sq_nonneg M
  | cons i b =>
    rcases ((mem _).mp hb).lt_or_eq with h | h
    · have h' : b.length+1 < k := h
      apply le_trans _ (sq_nonneg M)
      linarith only [c.recur hL h' i, max b ((mem _).mpr (by omega)), max (i::i::b) ((mem _).mpr h)]
    · refine le_trans ?_ (pow_le_pow_left₀ (perL2_nonneg ..) (c.high h) 2)
      have hk : k ≠ 0 := by simp [← h]
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      rw [moment, h, perL2_sq]
      simp [P, hk, mul_div_cancel_right₀ 2 this]

lemma product {f : List (Fin 3) → R3 → ℝ} {N : ℝ} (d : Chain k L f N) (hL : 0 < L)
    {b : List (Fin 3)} (hab : a.length + b.length = k) :
    Paid L (fun x => |g a x| * |f b x|) (M+N) := by
  rcases k.eq_zero_or_pos with hk | hk
  · refine (((Paid.norm ((c.reg (a := a) (by omega)).smooth.continuous) (c.high (by omega))).weaken
      (le_add_of_nonneg_right d.nonneg)).mono fun x =>
        mul_le_of_le_one_right (abs_nonneg _) (d.low x (by omega)))
  refine ((c.bound hL (a := a) (by omega)).add (d.bound hL (a := b) (by omega))).mono fun x => ?_
  let s := P k a.length (g a x)
  let t := P k b.length (f b x)
  have hs : 0 ≤ s := p_nonneg _
  have hst := le_trans hs (le_max_left s t)
  apply le_trans _ (show √(max s t) ≤ √s + √t by
    rw [Real.sqrt_monotone.map_max]
    exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)))
  obtain ⟨r, hr, e⟩ := root hst hk
  apply (mul_le_mul (fee hk hr (c.low x) ((le_max_left s t).trans e.ge))
    (fee hk hr (d.low x) ((le_max_right s t).trans e.ge))
    (abs_nonneg _) (pow_nonneg hr _)).trans
  rw [← pow_add, hab, ← e, Real.sqrt_sq (pow_nonneg hr _)]

end Chain

/-- Scalar chain attached to a single coordinate. -/
def component (k : ℕ) (G : ℝ) (f : R3 → R3) (i : Fin 3) (a : List (Fin 3)) (x : R3) :=
  (w k a.length / G) • EuclideanSpace.proj i (iteratedPartialDeriv a f x)

variable {R G M : ℝ} {f : R3 → R3}

lemma chain {n : ℕ} (hk : k ≤ n) (hG : 0 < G) (cf : SpatiallyPeriodic (n+1) L f)
    (hf : Budget n L R f M) (bf : ∀ x, ‖f x‖ ≤ G) (i : Fin 3) :
    Chain k L (component k G f i) (w k k / G * (R^k*M)) := by
  have h₁ {a : List (Fin 3)} (ha : a.length ≤ k) : ContDiff ℝ 1 (iteratedPartialDeriv a f) :=
    contDiff_iteratedPartialDeriv cf.smooth a (by rw [add_comm]; gcongr; exact ha.trans hk)
  constructor
  · exact fun {a} ha => ⟨(contDiff_const (c := w k a.length / G)).smul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (h₁ ha)),
      (cf.per.iteratedPartialDeriv a).comp ((w k a.length / G) • (EuclideanSpace.proj i) ·)⟩
  · rintro a x ha
    obtain rfl : a = [] := by simpa using ha
    rw [component, smul_eq_mul, iteratedPartialDeriv_nil,
      List.length_nil, w, one_div, abs_mul, abs_of_pos
      (inv_pos.mpr hG), inv_mul_le_iff₀ hG, mul_one]
    exact (PiLp.norm_apply_le _ _).trans (bf x)
  · rintro a rfl
    have hz := div_nonneg (zero_le_one.trans (w_bound (k := a.length) (j := a.length))) hG.le
    refine Paid.le (((Paid.norm (h₁ le_rfl).continuous (hf a hk)).scale hz).mono fun x => ?_)
    rw [component, norm_smul, Real.norm_of_nonneg hz]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) hz
  · intro a ha j x
    unfold component
    rw [partialDeriv_const_smul, partialDeriv_clm _ _ ((h₁ ha).differentiable one_ne_zero x),
      List.length_cons, w, mul_div_assoc, iteratedPartialDeriv_cons, mul_smul]
    rfl

lemma components (hG : 0 < G) (a : List (Fin 3)) (x : R3) :
    ‖iteratedPartialDeriv a f x‖ ≤ G * ∑ i, |component k G f i a x| := by
  apply (norm_le_sum_coord _).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [component, smul_eq_mul, abs_mul, ← mul_assoc]
  refine le_mul_of_one_le_left (abs_nonneg _) ?_
  rw [abs_div, abs_of_pos hG, mul_div_cancel₀ _ hG.ne']
  exact w_bound.trans (le_abs_self _)

/-- Mixed derivative estimate. -/
lemma product {g : R3 → R3} {N : ℝ} {n : ℕ} (hk : k ≤ n)
    (hG : 0 < G) (hL : 0 < L) (cf : SpatiallyPeriodic (n+1) L f) (cg : SpatiallyPeriodic (n+1) L g)
    (hf : Budget n L R f M) (hg : Budget n L R g N)
    (bf : ∀ x, ‖f x‖ ≤ G) (bg : ∀ x, ‖g x‖ ≤ G)
    {a b : List (Fin 3)} (hab : a.length + b.length = k) :
    Paid L (fun x => ‖iteratedPartialDeriv a f x‖ * ‖iteratedPartialDeriv b g x‖)
      (R^k * (9 * w k k * G * (M + N))) := by
  have h i j := (chain hk hG cf hf bf i).product (chain hk hG cg hg bg j) hL hab
  refine (((Paid.sum fun i => Paid.sum (h i)).scale (mul_nonneg hG.le hG.le)).weaken
    (le_of_eq ?_)).mono fun x => ?_
  · rw [Fintype.card_fin, Nat.cast_ofNat]
    rw [div_eq_mul_inv]
    linear_combination (norm := ring) (9 * w k k * G * R ^ k * (M + N)) * mul_inv_cancel₀ hG.ne'
  · rw [← Finset.sum_mul_sum, mul_mul_mul_comm]
    exact mul_le_mul (components hG _ _) (components hG _ _) (norm_nonneg _) (by positivity)

end GN

/-- Mixed products in active equation. Only low uniform bounds are
needed, using tame estimates and L² bounds for velocity gradient. -/
public lemma chamber_pair [KernelTheory] (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L R G M : ℝ} {H v w : R3 → R3},
      0 < L → 0 < R → 0 < G →
      SpatiallyPeriodic (k+2) L H → SpatiallyPeriodic (k+2) L w →
      v = H + biotSavart L w → (∀ x, ‖fderiv ℝ v x‖ ≤ G) → (∀ x, ‖w x‖ ≤ G) →
      Budget k L R w M → (∀ i, Budget k L R (partialDeriv i H) M) →
      PairCost k L R v w (C*G*M) := by
  obtain ⟨C, hC⟩ := ((Set.finite_le_nat k).image
    (fun j => 9 * GN.w j j * (2 + bsPerC))).bddAbove
  refine ⟨max 1 C, le_max_left .., ?_⟩
  intro L R G M H v w hL hR hG hH hw he hg hlw hm hd
  have hk : (k : ℕ∞ω)+1 ≤ k+2 := by gcongr; decide
  have bs' := hw.biotSavart hL
  have hv : SpatiallyPeriodic (k+2) L v := he.symm ▸ hH.add bs'
  refine pair_partialDeriv fun j hj i a b hab => ?_
  have hm' : Budget k L R (partialDeriv i v) (M + bsPerC*M) := by
    have hx : partialDeriv i v = partialDeriv i H + partialDeriv i (biotSavart L w) := by
      rw [he]
      exact funext fun x => partialDeriv_add_pi i (hH.smooth.differentiable (by simp) x)
        (bs'.smooth.differentiable (by simp) x)
    rw [hx]
    exact (hd i).add (hm.partialDeriv_biotSavart (hw.of_le hk) hL i)
      (contDiff_partialDeriv hH.smooth i hk) (contDiff_partialDeriv bs'.smooth i hk)
  refine (GN.product hj hG hL
    ⟨contDiff_partialDeriv hv.smooth i le_rfl, hv.per.partialDeriv i⟩ (hw.of_le hk)
    hm' hm (fun x => (norm_partialDeriv_le i).trans (hg x)) hlw hab).weaken
    (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hR.le _))
  calc
    _ = 9 * GN.w j j * (2 + bsPerC) * G * M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((hC ⟨j, hj, rfl⟩).trans (le_max_right ..)) hG.le) hm.nonneg

end Vorticity.Chamber.Energy

end

end OAI.Analysis.IncompressibleFlow
