module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.tralBoundsOnCylinder
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FlatCoordinates
public import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.Fourier.RectangularTorus.Series
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.Vertical
import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.Analysis.Calculus.JetBounds.Integral
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Horizontal and mixed spectral bounds

With frequencies up to `K^C R` allowed, horizontal jets at rate `R` suffice
to pay horizontal frequency cost capped at `K`, with polynomial loss.
Use Hartley series and integration by parts with order proportional to `K`
(so we can work with finite jet bounds).

We do the case including vertical differences of order `q`: on having
bounds through order `q+1` separately in that variable we use elementary
interpolation on the Fourier coefficients. We do not need sharp dependence
on `q`.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace VorticityPreparation.VortexLayer.Spec.EvalAux

open Filter
open scoped FastVector

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Budget accounting -/

@[expose] public section

/-- Bounded polynomially. -/
def Poly (f : ℝ → ℝ) : Prop :=
  ∃ n : ℕ, ∀ K : ℝ, 2 ≤ K → 0 ≤ f K ∧ f K ≤ K ^ n

namespace Poly

variable {f g : ℝ → ℝ}

theorem const {x : ℝ} (hx : 0 ≤ x) : Poly (fun _ => x) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x one_lt_two
  exact ⟨n, fun _ h => ⟨hx, hn.le.trans (pow_le_pow_left₀ (by norm_num) h _)⟩⟩

theorem id : Poly (fun K => K) :=
  ⟨1, fun K h => ⟨(by norm_num : (0 : ℝ) ≤ 2).trans h, (pow_one K).symm.le⟩⟩

theorem add (hf : Poly f) (hg : Poly g) : Poly (fun K => f K + g K) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  refine ⟨max n m + 1, fun K h => ⟨add_nonneg (hn K h).1 (hm K h).1, ?_⟩⟩
  have hK := one_le_two.trans h
  apply (add_le_add ((hn K h).2.trans (pow_le_pow_right₀ hK (le_max_left n m)))
    ((hm K h).2.trans (pow_le_pow_right₀ hK (le_max_right n m)))).trans
  rw [pow_succ', ← two_mul]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun K => f K * g K) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  exact ⟨n + m, fun K h => ⟨mul_nonneg (hn K h).1 (hm K h).1,
    (mul_le_mul (hn K h).2 (hm K h).2 (hm K h).1 (by positivity)).trans_eq (pow_add ..).symm⟩⟩

theorem pow (hf : Poly f) (n : ℕ) : Poly (fun K => f K ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using const (x := 1) zero_le_one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem rpow (hf : Poly f) {p : ℝ} (hp : 0 ≤ p) : Poly (fun K => f K ^ p) := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨n * ⌈p⌉₊, fun K h => ⟨Real.rpow_nonneg (hn K h).1 _, ?_⟩⟩
  apply (Real.rpow_le_rpow (hn K h).1 (hn K h).2 hp).trans
  rw [pow_mul, ← Real.rpow_natCast (K ^ n)]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (one_le_two.trans h)) (Nat.le_ceil _)

theorem ceil : Poly (fun K => ↑⌈K⌉₊) := by
  obtain ⟨n, hn⟩ := id.add (const zero_le_one)
  exact ⟨n, fun K h => ⟨Nat.cast_nonneg _, (Nat.ceil_lt_add_one (by positivity)).le.trans
    (hn K h).2⟩⟩

theorem bound (hf : Poly f) (m : ℕ) :
    ∃ n ≥ m, ∀ K : ℝ, 2 ≤ K → f K ≤ K ^ n := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨max m n, le_max_left .., fun K h =>
    (hn K h).2.trans (pow_le_pow_right₀ (one_le_two.trans h) (le_max_right ..))⟩

end Poly

def order (q : ℕ) (K : ℝ) := (⌈K⌉₊ + 3) * (q + 1)

def rate (σ : ℝ) (q : ℕ) (K : ℝ) : ℝ := (order q K : ℝ) ^ max 1 σ

theorem poly_order (q : ℕ) : Poly (fun K => ↑(order q K)) := by
  simp only [order, Nat.cast_mul, Nat.cast_add]
  exact (Poly.ceil.add (Poly.const (by positivity))).mul (Poly.const (by positivity))

theorem exp_le_four (K : ℝ) : Real.exp K ≤ 4 ^ ⌈K⌉₊ := by
  apply (Real.exp_le_exp.mpr (Nat.le_ceil _)).trans
  rw [← mul_one (⌈K⌉₊ : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_one_lt_three.le.trans (by norm_num)) _

end

theorem poly_rate (σ : ℝ) (q : ℕ) : Poly (rate σ q) :=
  (poly_order q).rpow (by positivity)

theorem order_ge (q : ℕ) (K : ℝ) : 3 ≤ order q K :=
  (Nat.le_add_left ..).trans (le_mul_of_one_le_right (by omega) (by omega))

theorem rate_ge (σ : ℝ) (q : ℕ) (K : ℝ) : 1 ≤ rate σ q K :=
  Real.one_le_rpow (Nat.one_le_cast.mpr ((by decide : 1 ≤ 3).trans (order_ge q K))) (by positivity)

/-! ## The spectral estimate

A residual budget per frequency: `slack` is summable up to polynomial
loss, even after paying for each frequency. We want a (large fixed)
power of `slack` to pay for the plain coefficients. Thus `slack`
itself will pay even after vertical differentiation.
-/

abbrev Mode := Fin 2 → ℤ
abbrev freq (k : Mode) : R2 := perFreq 16 k
def decay (k : Mode) : ℝ := ((1 + ‖freq k‖) ^ 3)⁻¹

private theorem period_pos : (0 : ℝ) < 16 := by norm_num

theorem summable_decay : Summable decay :=
  summable_inv_perFreq period_pos (show 2 < 3 from by decide)

def slack (w : Weight) (r : ℝ) (k : Mode) :=
  ((16 * r) ^ 3 * decay k) * Real.exp (-w.cost (freq k))

variable {w : Weight} {r K R σ d A : ℝ} {q : ℕ} {k : Mode}

theorem slack_pos (hr : 1 ≤ r) : 0 < slack w r k := by
  unfold slack decay; positivity

theorem slack_low (hr : 1 ≤ r) (hw : Allows w (4 * r)) (hk : ‖freq k‖ ≤ 4 * r) :
    1 ≤ slack w r k := by
  unfold slack decay
  rw [Real.exp_neg]
  pay [hr, hk, Real.exp_pos (w.cost (freq k)),
    (Real.exp_le_exp.mpr (hw k hk)).trans Real.exp_one_lt_three.le]

theorem slack_high (hr : 1 ≤ r) (hc : w.cap ≤ K) (hk : 4 * r ≤ ‖freq k‖) :
    (r / ‖freq k‖) ^ order q K ≤ slack w r k ^ (q + 1) := by
  have hx : 0 < ‖freq k‖ := by pay
  have h : (r / ‖freq k‖) ^ ⌈K⌉₊ ≤ (4 : ℝ)⁻¹ ^ ⌈K⌉₊ :=
    pow_le_pow_left₀ (by positivity) (by pay) _
  rw [inv_pow] at h
  rw [order, pow_mul, pow_add _ _ 3]
  apply pow_le_pow_left₀ (by positivity)
  rw [slack, decay, Real.exp_neg]
  pay [h, hr, hk, Real.exp_pos (w.cost (freq k)),
    (Real.exp_le_exp.mpr ((w.cost_le (freq k)).trans hc)).trans (exp_le_four K)]

theorem iter_bound {f : R2 → E} {x : R2} (hR : 1 ≤ R)
    (hf : JetBoundAt (order q K) σ R⁻¹ f x A) :
    ‖iteratedFDeriv ℝ (order q K) f x‖ ≤ A * (rate σ q K * R) ^ order q K := by
  apply (hf.iter_le (by positivity) le_rfl).trans
  rw [inv_pow, div_inv_eq_mul, mul_assoc, mul_pow, rate,
    ← Real.rpow_mul_natCast (by positivity), mul_comm (max _ _),
    Real.rpow_natCast_mul (by positivity)]
  have ha := hf.nonneg
  gcongr
  exact_mod_cast Nat.factorial_le_pow (order q K)

theorem coeff_small [CompleteSpace E]
    (hR : 1 ≤ R) (hc : w.cap ≤ K) (hw : Allows w (4 * (rate σ q K * R)))
    {f : R2 → E} (hp : IsPer 16 f) (hf : JetBoundOn (order q K) σ R⁻¹ f Set.univ A) :
    ‖perHartley 16 f k‖ ≤ slack w (rate σ q K * R) k ^ (q + 1) * (2 * A) := by
  let r := rate σ q K * R
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le (rate_ge ..) hR
  have ha := hf.nonneg Set.univ_nonempty
  rcases le_total ‖freq k‖ (4 * r) with hk | hk
  · exact (norm_perHartley_le_const period_pos (fun x _ => (hf.everywhere x).norm_le) k).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (slack_low hr hw hk)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (slack_high hr hc hk) (by positivity))
  have hx : 0 < ‖freq k‖ := lt_of_lt_of_le (by positivity) hk
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀' (by positivity), mul_comm _ (2 * A), mul_assoc]
  exact perHartley_decay_const period_pos _ hf.contDiff hp
    (fun x _ => iter_bound hR (hf.everywhere x)) k

/-! ## Vertical interpolation on each mode -/

def coeff (k : Mode) (f : R3 → E) (z : ℝ) := perHartley 16 (slice f z) k

open _root_.MeasureTheory

theorem coeff_vert [CompleteSpace E] (hd : 0 < d) {f : R3 → E}
    (hc : ∀ z, Continuous (slice f z))
    (hv : ∀ X z, JetBoundAt q 1 d (fun t => f (put X t)) z A) :
    JetBoundOn q 1 d (coeff k f) Set.univ (2 * A) := by
  have j := jetOn_integral
    (μ := volume.restrict (perBox 16))
    (f := fun X z => perCas 16 k X • slice f z X)
    isOpen_univ hd (integrable_const (2 * A))
    (Eventually.of_forall fun X z _ =>
      ((hv X z).const_smul _).weaken
        (mul_le_mul_of_nonneg_right (norm_perCas_le ..) (hv X z).nonneg))
    (fun z _ => ((continuous_perCas ..).smul (hc z)).aestronglyMeasurable)
  rw [setIntegral_const, real_volume_perBox period_pos] at j
  intro z hz
  refine ((j z hz).const_smul _).weaken ?_
  rw [smul_eq_mul, Real.norm_of_nonneg (by positivity), ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

open scoped Real RealInnerProductSpace

def packet (k : Mode) (g : ℝ → E) (x : R3) := perCas 16 k (hor x) • g (x 2)

theorem cas (k : Mode) (x : R2) :
    perCas 16 k x = wave (freq k) 0 x - wave (freq k) (π / 2) x := by
  simp [perCas, perChar, freq, wave, Real.cos_add, dot_eq_inner]

theorem packet_vert {g : ℝ → E} {B : ℝ} (hd : 0 < d) (hg : JetBoundOn q 1 d g Set.univ B)
    (hpay : q.factorial * B ≤ A * Real.exp (-w.cost (freq k))) :
    (Vert w d q).Bounds (packet k g) (2 * A) := by
  rw [vert_iter]
  · intro i hi z
    have a φ := (Atom.plane (freq k) φ _ ((row_term hd (hg.everywhere z) hi).trans hpay)).bounds
    rw [two_mul]
    refine ((a 0).sub (a (π / 2))).congr fun X => ?_
    simp only [packet, hor_put, put_2, iteratedDeriv_fun_const_smul_field, cas]
    rw [← sub_smul, smul_comm]
  · intro X; simp only [packet, hor_put, put_2]
    exact contDiff_const.smul hg.contDiff

theorem interpolate (hd : 0 < d) {g : ℝ → E} {δ : ℝ} (hδ : 0 ≤ δ)
    (hg : JetBoundOn (q + 1) 1 d g Set.univ A)
    (hs : ∀ z, ‖g z‖ ≤ δ ^ (q + 1) * A) :
    JetBoundOn q 1 d g Set.univ (interpCost 1 ^ (q + 1) * (δ * A)) := by
  have hA := hg.nonneg Set.univ_nonempty
  have hr : (1 : ℝ) ≤ (q + 1 : ℕ) := by simp
  intro z _
  have hz := (hg.subset (Set.subset_univ (Metric.closedBall z d))).interp hd (fun x _ => hs x)
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr)) (sub_le_self _ (by positivity)) (i := q)
    (by rw [sub_mul, inv_mul_cancel₀ (by positivity)]; simp)
  rwa [sub_sub_cancel, Real.mul_rpow (by positivity) hA, ← Real.rpow_natCast_mul hδ,
    mul_inv_cancel₀ (by positivity), Real.rpow_one, mul_assoc,
    ← Real.rpow_add_of_nonneg hA (by positivity) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr)),
    add_sub_cancel, Real.rpow_one] at hz

/-! ## Summing the estimates -/

def vertCost (q : ℕ) : ℝ := q.factorial * interpCost 1 ^ (q + 1) * 2

def loss (σ : ℝ) (q : ℕ) (K : ℝ) :=
  (∑' k, decay k) * (2 * vertCost q) * (16 * rate σ q K) ^ 3

theorem poly_loss (σ : ℝ) (q : ℕ) : Poly (loss σ q) :=
  have h := tsum_nonneg (g := decay) (fun k => by unfold decay; positivity)
  have i := interpCost_pos 1
  (Poly.const (by unfold vertCost; positivity)).mul
    (((Poly.const (by positivity)).mul (poly_rate σ q)).pow _)

theorem mixed_loss [CompleteSpace E]
    (hR : 1 ≤ R) (hd : 0 < d) (hc : w.cap ≤ K) (hw : Allows w (4 * (rate σ q K * R)))
    {f : R3 → E} (hp : HPer 16 f)
    (hf : ∀ z, JetBoundOn (order q K) σ R⁻¹ (slice f z) Set.univ A)
    (hv : ∀ X z, JetBoundAt (q + 1) 1 d (fun t => f (put X t)) z A) :
    (Vert w d q).Bounds f (loss σ q K * R ^ 3 * A) := by
  let g k := packet k (coeff k f)
  have hsum (x : R3) : HasSum (fun k => g k x) (f x) := by
    have h3 := ((hf (x 2)).order (order_ge ..)).contDiff
    have hr := hasSum_perHartley period_pos h3 (hp (x 2)) (hor x)
    simpa only [slice, put_hor] using! hr
  let r := rate σ q K * R
  let b k := decay k * ((16 * r) ^ 3 * vertCost q * A)
  have hb : HasSum (fun k => 2 * b k) (loss σ q K * R ^ 3 * A) := by
    have h := (summable_decay.hasSum.mul_right ((16 * r) ^ 3 * vertCost q * A)).mul_left 2
    refine Eq.mp (congrArg (HasSum (fun k => 2 * b k)) ?_) h
    dsimp [r, loss]
    ring
  refine (Vert w d q).limit ?_ hsum hb
  refine Eventually.of_forall fun s => (Vert w d q).sum fun k _ => packet_vert hd
    (interpolate hd (slack_pos (one_le_mul_of_one_le_of_one_le (rate_ge ..) hR)).le
      (coeff_vert hd (fun z => (hf z).contDiff.continuous) hv)
      (fun z => coeff_small hR hc hw (hp _) (hf _))) ?_
  unfold slack b vertCost
  exact le_of_eq (by ring)

/-! ## Conclusion -/

@[expose] public section

/-- Criterion for the horizontal and mixed spectral bounds. -/
structure MixedCriterion (σ : ℝ) (q C : ℕ) : Prop where
  mixed {K R d : ℝ} {w : Weight} (hK : 2 ≤ K) (hR : 1 ≤ R) (hd : 0 < d)
    (hc : w.cap ≤ K) (hw : Allows w (K ^ C * R))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : R3 → E} {A : ℝ} (hp : HPer 16 f)
    (hf : ∀ z, JetBoundOn (order q K) σ R⁻¹ (slice f z) Set.univ A)
    (hv : ∀ X z, JetBoundAt (q + 1) 1 d (fun t => f (put X t)) z A) :
    (Vert w d q).Bounds f ((K * R) ^ C * A)

theorem mixed (σ : ℝ) (q : ℕ) : ∃ C, MixedCriterion σ q C := by
  obtain ⟨a, _, ha⟩ := ((Poly.const (by norm_num : (0 : ℝ) ≤ 4)).mul (poly_rate σ q)).bound 0
  obtain ⟨C, hC, hb⟩ := (poly_loss σ q).bound (max 3 a)
  obtain ⟨h3, hac⟩ := max_le_iff.mp hC
  refine ⟨C, ⟨?_⟩⟩
  intro K R d w hK hR hd hc hw E _ _ _ f A hp hf hv
  have ha' := (ha K hK).trans (pow_le_pow_right₀ (one_le_two.trans hK) hac)
  refine (mixed_loss hR hd hc (hw.mono ?_) hp hf hv).mono ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha' (by positivity)
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hb K hK) (pow_le_pow_right₀ hR h3) (by positivity) (by positivity))
      (hv 0 0).nonneg

theorem MixedCriterion.hor {C : ℕ} (h : MixedCriterion σ 0 C)
    (hK : 2 ≤ K) (hR : 1 ≤ R) (hc : w.cap ≤ K) (hw : Allows w (K ^ C * R))
    [CompleteSpace E] {f : R2 → E} (hp : IsPer 16 f)
    (hf : JetBoundOn (order 0 K) σ R⁻¹ f Set.univ A) :
    (Hor w).Bounds f ((K * R) ^ C * A) := by
  let g (x : R3) := f (VortexLayer.hor x)
  have hg (z : ℝ) : slice g z = f := by ext; simp [slice, g]
  have hp' : HPer 16 g := fun z => show IsPer _ (slice g z) from (hg z).symm ▸ hp
  have hv : ∀ X z, JetBoundAt (0 + 1) 1 1 (fun t => g (put X t)) z A := by
    intro X z
    simp only [g, hor_put]
    exact (JetBoundAt.const ..).weaken (hf.everywhere X).norm_le
  have hm := h.mixed hK hR one_pos hc hw hp' (fun z => by rw [hg]; exact hf) hv
  simpa only [hg] using hm.vert_slice 0

end
end VorticityPreparation.VortexLayer.Spec.EvalAux

end

end OAI.MathematicalPhysics.NavierStokes
