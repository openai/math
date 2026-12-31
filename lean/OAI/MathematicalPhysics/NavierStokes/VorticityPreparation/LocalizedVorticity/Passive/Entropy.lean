module

public import OAI.Analysis.AsymptoticField.Growth
public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
public import OAI.Analysis.Fourier.RectangularTorus.Integral
public import OAI.Analysis.Calculus.RightDerivative.Calculus
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LineDeriv.Basic


open OAI.Analysis.AsymptoticField Tropical
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Metric Filter _root_.MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
namespace VorticityPreparation.LocalizedVorticity.Passive
open scoped FastVector

@[expose] public section

/-! ## Quantitative parameters -/

/-- Room to spare in the various estimates. Main small parameter q,
and M an envelope for cruder bounds. -/
structure Room where
  q : ℝ
  M : ℝ
  pos : 0 < q
  small : q ≤ 1 / 2 ^ 2048
  inv_le : q⁻¹ ≤ M
  slow : M ^ 20000 ≤ Real.exp (q⁻¹ / 64)

section

open Analysis.AsymptoticField

private theorem slow_atTop (d : ℝ) :
    ∀ᶠ x : ℝ in atTop, (x ^ d) ^ 20000 ≤ Real.exp (x / 64) := by
  have h := ((isLittleO_log_rpow_atTop zero_lt_one).const_mul_left (20000 * d)).bound
    (by norm_num : (0 : ℝ) < 1 / 64)
  filter_upwards [h, eventually_gt_atTop 0] with x hi hx
  rw [Real.rpow_one, Real.norm_of_nonneg hx.le] at hi
  have hh := (le_abs_self _).trans hi
  rw [Real.rpow_def_of_pos hx, ← Real.exp_nat_mul, Real.exp_le_exp]
  linarith only [hh]

/-- For applications on separated scales: assign entropy parameters given a
power-small positive q and an arbitrary polynomial K. Indeed we can take M also
polynomial in q⁻¹. -/
theorem ready [Scale] {q K : RepresentativeSequence ℝ} (pos : Ev i, 0 < q i) (small : q ≺ 1)
    (poly : PolyGrowth K) {ε : ℝ} (hε : 0 < ε) :
    Ev i, ∃ R : Room, q i = R.q ∧ R.q ≤ ε ∧ K i ≤ R.M := by
  obtain ⟨e, he, low⟩ := small
  simp only [Pi.one_apply, abs_one, mul_one, scalePower_neg, Pi.inv_apply] at low
  have lo : Ev i, scalePower e i ≤ (q i)⁻¹ := by
    filter_upwards [pos, low] with i hi hu
    pay [hi, hu, scalePower_pos e i]
  have tend := tendsto_atTop_mono' _ lo (scalePower_tendsto he)
  obtain ⟨b, hb⟩ := polyGrowth_iff_le_scalePower.mp poly
  let d := max 1 (b / e)
  have hd : 1 ≤ d := le_max_left ..
  filter_upwards [pos, lo, hb, tend.eventually (slow_atTop d),
    tend.eventually (eventually_ge_atTop ε⁻¹),
    tend.eventually (eventually_ge_atTop (2 ^ 2048))]
    with i hi hn hk hs hiε hi2
  let R : Room := {
    q := q i
    M := (q i)⁻¹ ^ d
    pos := hi
    small := by pay [hi, hi2]
    inv_le := Real.self_le_rpow_of_one_le (by pay [hi2]) hd
    slow := hs }
  refine ⟨R, rfl, show q i ≤ ε by pay [hi, hiε, hε], ((le_abs_self _).trans hk).trans ?_⟩
  calc
    scalePower b i ≤ scalePower (e * d) i :=
      scalePower_mono ((div_le_iff₀' he).mp (le_max_right ..)) i
    _ = (scalePower e i) ^ d := Real.rpow_mul (Scale.pos i).le _ _
    _ ≤ _ := Real.rpow_le_rpow (scalePower_pos _ _).le hn (by linarith only [hd])

end

namespace Room

open Trop (Trigger)
variable (R : Room)

@[trop_rule] theorem q_rule : Trop.Trigger R.q (0 < R.q ∧ R.q ≤ 1 / 2 ^ 2048) :=
  ⟨R.pos, R.small⟩

@[trop_rule] theorem M_rule : Trop.Trigger R.M (R.q⁻¹ ≤ R.M) := R.inv_le

theorem M_pos : 0 < R.M := by pay

theorem q_lt : R.q < 1 := by pay

/-- Very high integer moment (minus 2). -/
def n := ⌈(R.q⁻¹) ^ 2⌉₊

/-- Rapid energy threshold. -/
def tiny := Real.exp (- (R.q⁻¹ / 16))

@[trop_rule] theorem n_rule :
    Trop.Trigger R.n ((R.q⁻¹) ^ 2 ≤ R.n ∧ (R.n : ℝ) ≤ 2 * (R.q⁻¹) ^ 2) := by
  refine ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (sq_nonneg _)).le.trans ?_⟩
  pay

@[trop_rule] theorem tiny_rule :
    Trop.Trigger R.tiny (0 < R.tiny ∧ R.tiny ≤ (R.M ^ 20000)⁻¹) := by
  unfold tiny
  exact ⟨Real.exp_pos _, by pay [R.slow]⟩

/-- Energy growth rate, per unit z². -/
private def rate (w : ℝ) := R.n * w / 2 ^ 18
/-- Smallness from the margin: allows an additive term on the RHS of the
energy inequality, to account for transition effects. -/
private def pad (w : ℝ) := Real.exp (-(R.n * w / 2))

end Room

/-! ## Equation hypotheses -/

section
variable {E : Type*} [NormedAddCommGroup E]

/-- Algebraic small-perturbation condition for the flux.
Local cost z≥1 (we'll budget the time integral of z²).
Floor b permits additive error.
-/
def GoodFlux [NormedSpace ℝ E] (ε z b : ℝ) (u : E) (d F : Fin 3 → E)
    (g : E) : Prop :=
  ∀ ⦃A⦄, b ≤ A → z * ‖u‖ ≤ A → (∀ i, ‖d i‖ ≤ A) →
    (∀ i, ‖F i - d i‖ ≤ ε * A) ∧ ‖g‖ ≤ ε * z * A

end

/-- Divergence-form equation with small perturbations, at a time slice. -/
def Flux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ) (Y : Fin 3 → R3 → R3) (ε z : ℝ) (floor : R3 → ℝ) (s : Set R3)
    (u u' : R3 → E) : Prop :=
  ∃ F : Fin 3 → R3 → E, (∀ i, SpatiallyPeriodic 1 L (F i)) ∧ ∀ x ∈ s,
    GoodFlux ε z (floor x) (u x) (fun i => advect (Y i) u x) (fun i => F i x)
      (u' x - ∑ i, advect (Y i) (F i) x)

/-- Budget z(t) for the time-slice errors: z² has small enough integral,
expressed here through a primitive. -/
structure Budget (a b : ℝ) (z : ℝ → ℝ) : Prop where
  one_le : ∀ t ∈ Ioo a b, 1 ≤ z t
  primitive : ∃ H H' : ℝ → ℝ, ContinuousOn H (Icc a b) ∧
    (∀ t ∈ Icc a b, H t ∈ Icc 0 1024) ∧
    (∀ t ∈ Ioo a b, HasDerivAt H (H' t) t ∧ z t ^ 2 ≤ H' t)

variable {a b : ℝ} {z : ℝ → ℝ}

theorem Budget.mono (hz : Budget a b z) {b' : ℝ} (hb : b' ≤ b) :
    Budget a b' z := by
  have h := Icc_subset_Icc_right (b := a) hb
  have h' := Ioo_subset_Ioo_right (b := a) hb
  obtain ⟨H, H', hc, hh, hd⟩ := hz.primitive
  exact ⟨fun _ ht => hz.one_le _ (h' ht), H, H', hc.mono h, fun _ ht => hh _ (h ht),
    fun _ ht => hd _ (h' ht)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : Room)

namespace Entropy

local notation "q" => R.q

/-- Pointwise algebra condition for dissipativity of the equation,
at margin $w$ and local cost $z$.
For the reaction we only need a one-sided estimate. -/
def Dissipative (w z : ℝ) (u : E) (d F : Fin 3 → E) (g : E) : Prop :=
  ∀ ⦃A⦄, z ≤ A → z * ‖u‖ ≤ A → (∀ i, ‖d i‖ ≤ A) →
    (∀ i, ‖F i - d i‖ ≤ q ^ (3.5 : ℝ) * A) ∧ ⟪u, g⟫ ≤ w / 2 ^ 28 * A ^ 2

/-- Hypothesis on the transition layer of a cutoff. -/
def Transition (w z : ℝ) (dχ : Fin 3 → ℝ) (s : ℝ) : Prop :=
  (∀ i, dχ i = 0) ∨ ((∀ i, |dχ i| ≤ q ^ 4 * z) ∧ s ≤ 1 - w)

/-- Hypotheses on a time slice. All advecting and dissipating vector fields
are solenoidal. The drift leaves the cutoff χ unchanged. -/
def Slice (L w z : ℝ) (χ : R3 → ℝ) (u u' : R3 → E) : Prop :=
  ∃ (v : R3 → R3) (Y : Fin 3 → R3 → R3) (F : Fin 3 → R3 → E),
    SpatiallyPeriodic 1 L v ∧ coordDivergence v = 0 ∧ advect v χ = 0 ∧
    (∀ i, SpatiallyPeriodic 1 L (Y i)) ∧ (∀ i, coordDivergence (Y i) = 0) ∧
    (∀ i, SpatiallyPeriodic 1 L (F i)) ∧
    (∀ x, Transition R w z (fun i => advect (Y i) χ x) ‖u x‖) ∧
    ∀ x, χ x ≠ 0 →
      Dissipative R w z (u x) (fun i => advect (Y i) u x) (fun i => F i x)
        (u' x + advect v u x - ∑ i, advect (Y i) (F i) x)

end Entropy

open Entropy in
/-- Dissipativity in the purely perturbative case with a small margin. -/
theorem Flux.slice {R : Room} {L z : ℝ} {Y : Fin 3 → R3 → R3}
    {χ : R3 → ℝ} {u u' : R3 → E}
    (h : Flux L Y (R.q ^ (3.5 : ℝ)) z (fun _ => z) (Function.support χ) u u')
    (hz : 1 ≤ z)
    (hY : ∀ i, SpatiallyPeriodic 1 L (Y i)) (hD : ∀ i, coordDivergence (Y i) = 0)
    (ht : ∀ x, Transition R (R.q / 4) z (fun i => advect (Y i) χ x) ‖u x‖) :
    Slice R L (R.q / 4) z χ u u' := by
  obtain ⟨F, hF, h⟩ := h
  refine ⟨0, Y, F, ⟨contDiff_const, fun _ _ => rfl⟩, by ext; simp [coordDivergence],
    by simp, hY, hD, hF, ht, ?_⟩
  intro x hx
  simp
  intro A ha hu hd
  obtain ⟨hf, hg⟩ := h x hx ha hu hd
  exact ⟨hf, (real_inner_le_norm ..).trans (by pay [hz, hu, ha, hg])⟩

end

variable {w : ℝ}
variable {E : Type*} [NormedAddCommGroup E]

@[local trop_rule] theorem pad_pos (R : Room) (w) :
    Trop.Trigger (R.pad w) (0 < R.pad w) :=
  Real.exp_pos _

/-! ## Pointwise entropy production inequality -/

namespace Entropy

variable (R : Room)

local notation "q" => R.q

/-- Base of the high power. -/
def T (u : E) : ℝ := (1 + q / 8 + ‖u‖ ^ 2) / 2

@[local trop_rule] theorem T_rule (u : E) :
    Trop.Trigger (T R u) (1 / 2 ≤ T R u ∧ ‖u‖ ^ 2 ≤ 2 * T R u) := by
  unfold T
  constructor <;> pay

theorem T_pos (u : E) : 0 < T R u := by pay

theorem pow_le_pad (hw : w ∈ Icc (q / 4) (1 / 2)) {u : E} (h : ‖u‖ ≤ 1 - w) :
    T R u ^ (R.n + 2) ≤ R.pad w := by
  have hw' : 0 < w := by pay [hw.1]
  calc
    _ ≤ Real.exp (-(w / 2)) ^ (R.n + 2) := by
      refine pow_le_pow_left₀ (T_pos R u).le (le_trans ?_ (Real.add_one_le_exp _)) _
      have hs : ‖u‖ ^ 2 ≤ (1 - w) ^ 2 := by pay [h]
      have : w ^ 2 ≤ w / 2 := by pay [hw', hw.2]
      unfold T
      linarith only [hs, this, hw.1]
    _ ≤ R.pad w := by
      rw [← Real.exp_nat_mul, Room.pad, Real.exp_le_exp]
      push_cast
      linarith only [hw']

/-- Entropy with spatial cutoff χ. -/
def density (χ : ℝ) (u : E) := χ ^ 2 * T R u ^ (R.n + 2)

theorem density_nonneg (χ) (u : E) : 0 ≤ density R χ u :=
  mul_nonneg (sq_nonneg _) (pow_nonneg (T_pos R u).le _)

variable [InnerProductSpace ℝ E]

/-- Directional production from the flux. Summed over slots it supplies the
dissipation controlling the errors. -/
def diss (χ χ' : ℝ) (u d F : E) :=
  χ ^ 2 * T R u * ⟪d, F⟫
  + χ ^ 2 * (R.n + 1 : ℝ) * ⟪u, d⟫ * ⟪u, F⟫
  + 2 * χ * χ' * T R u * ⟪u, F⟫

attribute [local trop_rule] norm_inner_le_norm

variable {R}

/-- Dissipation in a slot. Here $S^2$ measures all the directional derivatives,
and the cutoff envelope β allows the transition term. -/
theorem diss_lower {χ χ' β z S : ℝ} {u d F : E}
    (hw : w ∈ Icc (q / 4) (1 / 2))
    (hχ : 0 ≤ χ) (hβ : χ ≤ β) (hz : 1 ≤ z)
    (hχ' : |χ'| ≤ q ^ 4 * β * z)
    (hd : ‖d‖ ≤ S)
    (hF : ‖F - d‖ ≤ q ^ (3.5 : ℝ) * max S (2 * z * Real.sqrt (T R u))) :
    χ ^ 2 * T R u * ‖d‖ ^ 2 ≤ diss R χ χ' u d F +
      (χ ^ 2 * T R u * S ^ 2 + w / 2 ^ 20 * β ^ 2 * z ^ 2 * T R u ^ 2) / 4 := by
  have hF' : ‖F‖ ≤ 4 * max S (2 * z * Real.sqrt (T R u)) := by
    pay [hz, hd, hF, norm_le_norm_sub_add F d]
  have he :
      |χ ^ 2 * T R u * ⟪d, F - d⟫ +
       χ ^ 2 * (R.n + 1 : ℝ) * ⟪u, d⟫ * ⟪u, F - d⟫ +
       2 * χ * χ' * T R u * ⟪u, F⟫| ≤
       (χ ^ 2 * T R u * S ^ 2 + w / 2 ^ 20 * β ^ 2 * z ^ 2 * T R u ^ 2) / 4 := by
    -- Absorb first-order errors against χ² S²; the β² error
    -- survives but comes with a small coefficient relative to the margin.
    obtain ⟨_, _⟩ := hw
    pay
  have hsq : 0 ≤ χ ^ 2 * (R.n + 1 : ℝ) * ⟪u, d⟫ ^ 2 :=
    mul_nonneg (by pay [hχ]) (sq_nonneg _)
  simp only [inner_sub_right, real_inner_self_eq_norm_sq] at he
  unfold diss
  linear_combination (abs_le.mp he).1 + hsq

theorem production_le {χ β z : ℝ} {dχ : Fin 3 → ℝ} {d F : Fin 3 → E} {u g : E}
    (hw : w ∈ Icc (q / 4) (1 / 2))
    (hχ : 0 ≤ χ) (hβ : χ ≤ β) (hz : 1 ≤ z)
    (hχ' : ∀ i, |dχ i| ≤ q ^ 4 * β * z)
    (h : Dissipative R w z u d F g) :
    χ ^ 2 * T R u * ⟪u, g⟫ - ∑ i, diss R χ (dχ i) u (d i) (F i) ≤
      w / 2 ^ 20 * β ^ 2 * z ^ 2 * T R u ^ 2 := by
  let S := Real.sqrt (∑ i, ‖d i‖ ^ 2)
  have hS : S ^ 2 = ∑ i, ‖d i‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hd (i) : ‖d i‖ ≤ S :=
    Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖d j‖) (Finset.mem_univ i))
  obtain ⟨hF, hg⟩ := h (A := max S (2 * z * Real.sqrt (T R u)))
    (by pay [hz]) (by pay [hz]) (fun i => le_max_of_le_left (hd i))
  have h₁ : χ ^ 2 * T R u * ⟪u, g⟫ ≤
      (χ ^ 2 * T R u * S ^ 2 + w / 2 ^ 20 * β ^ 2 * z ^ 2 * T R u ^ 2) / 4 := by
    pay [hz, hχ, hβ, hg, hw.1, hw.2]
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    diss_lower hw hχ hβ hz (hχ' i) (hd i) (hF i)
  rw [← Finset.mul_sum, ← hS, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₂
  push_cast at h₂
  linear_combination h₁ + h₂

variable (R)

/-- Multiply by this entropy variable and integrate by parts in the slots.
Also the derivative of `density`: test against `u'`. -/
def test (χ : ℝ) (u v : E) :=
  (R.n + 2 : ℝ) * χ ^ 2 * T R u ^ (R.n + 1) * ⟪u, v⟫

/-- Derivative of test in direction slot, with v = flux. -/
def test' (χ χ' : ℝ) (u d v v' : E) :=
  test R χ u v' + (R.n + 2 : ℝ) * T R u ^ R.n * diss R χ χ' u d v

variable {R}

/-- Pointwise entropy production bound *modulo divergence terms*.
Here u' may include transport; F' i is the slot derivative of F i. -/
theorem test_ineq {χ z : ℝ} {dχ : Fin 3 → ℝ} {d F F' : Fin 3 → E} {u u' : E}
    (hw : w ∈ Icc (q / 4) (1 / 2))
    (hχ : 0 ≤ χ) (hχ₁ : χ ≤ 1) (hz : 1 ≤ z)
    (hcut : Transition R w z dχ ‖u‖)
    (h : χ ≠ 0 → Dissipative R w z u d F (u' - ∑ i, F' i)) :
    test R χ u u' - ∑ i, test' R χ (dχ i) u (d i) (F i) (F' i) ≤
      R.rate w * z ^ 2 * (density R χ u + R.pad w) := by
  unfold Room.rate
  have hw' := hw.1
  have hnn := density_nonneg R χ u
  by_cases h0 : χ = 0
  · subst χ
    simpa [test, test', diss] using (show (0 : ℝ) ≤ _ by pay)

  obtain ⟨β, hβ, hcut', hb⟩ :
      ∃ β, χ ≤ β ∧ (∀ i, |dχ i| ≤ q ^ 4 * β * z) ∧
        β ^ 2 * T R u ^ (R.n + 2) ≤ density R χ u + R.pad w := by
    rcases hcut with h' | ⟨h', hu⟩
    · exact ⟨χ, le_rfl, fun i => by rw [h', abs_zero]; pay [hz, hχ],
        le_add_of_nonneg_right (by pay)⟩
    · refine ⟨1, hχ₁, by simpa, ?_⟩
      simpa using (pow_le_pad R hw hu).trans (le_add_of_nonneg_left hnn)
  calc
    _ = (R.n + 2 : ℝ) * T R u ^ R.n *
          (χ ^ 2 * T R u * ⟪u, u' - ∑ i, F' i⟫ - ∑ i, diss R χ (dχ i) u (d i) (F i)) := by
      unfold test' test
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        inner_sub_right, inner_sum]
      ring
    _ ≤ _ := by
      have hprod := production_le hw hχ hβ hz hcut' (h h0)
      rw [pow_add] at hb
      pay [hb, hnn, hz, hχ, hβ, hprod, hw', pow_nonneg (T_pos R u).le R.n]

variable (R)

/-- Spatial average of the entropy density. -/
def energy (L : ℝ) (χ : R3 → ℝ) (u : R3 → E) :=
  perAvg L fun x => density R (χ x) (u x)

def energy' (L : ℝ) (χ : R3 → ℝ) (u u' : R3 → E) :=
  perAvg L fun x => test R (χ x) (u x) (u' x)

/-! ## Differentiate along curves -/

section
variable {s : Set ℝ} {t : ℝ} {u v : ℝ → E} {u' v' : E}

theorem T_deriv (h : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun r => T R (u r)) ⟪u t, u'⟫ s t :=
  ((h.norm_sq.const_add _).div_const 2).congr_deriv (by ring)

theorem density_deriv {χ : ℝ → ℝ} (hc : HasDerivWithinAt χ 0 s t)
    (h : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun r => density R (χ r) (u r)) (test R (χ t) (u t) u') s t := by
  refine ((hc.fun_pow 2).fun_mul ((T_deriv R h).fun_pow (R.n + 2))).congr_deriv ?_
  unfold test
  rw [show R.n + 2 - 1 = R.n + 1 from rfl]
  push_cast
  ring

theorem test_deriv {χ : ℝ → ℝ} {χ'}
    (hc : HasDerivWithinAt χ χ' s t)
    (hu : HasDerivWithinAt u u' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun r => test R (χ r) (u r) (v r))
      (test' R (χ t) χ' (u t) u' (v t) v') s t := by
  refine ((((hc.fun_pow 2).const_mul (R.n + 2 : ℝ)).fun_mul
    ((T_deriv R hu).fun_pow (R.n + 1))).fun_mul (hu.inner ℝ hv)).congr_deriv ?_
  unfold test' test diss
  rw [Nat.add_sub_cancel, show 2 - 1 = (1 : ℕ) from rfl]
  push_cast
  ring

end

variable {L : ℝ} {χ : R3 → ℝ} {u u' v : R3 → E} {k : ℕ∞ω}

theorem smooth_T (hu : SpatiallyPeriodic k L u) : ContDiff ℝ k (fun x => T R (u x)) :=
  (contDiff_const.add (hu.smooth.norm_sq ℝ)).div_const _

theorem per_density (hχ : SpatiallyPeriodic k L χ) (hu : SpatiallyPeriodic k L u) :
    SpatiallyPeriodic k L (fun x => density R (χ x) (u x)) :=
  ⟨(hχ.smooth.pow 2).mul ((smooth_T R hu).pow _),
   fun i x => by rw [hu.per, hχ.per]⟩

theorem per_test (hχ : SpatiallyPeriodic k L χ)
    (hu : SpatiallyPeriodic k L u) (hv : SpatiallyPeriodic k L v) :
    SpatiallyPeriodic k L (fun x => test R (χ x) (u x) (v x)) :=
  ⟨((contDiff_const.mul (hχ.smooth.pow 2)).mul ((smooth_T R hu).pow _)).mul
    (hu.smooth.inner ℝ hv.smooth),
   fun i x => by rw [hu.per, hv.per, hχ.per]⟩

private theorem line {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : R3 → G} (hg : SpatiallyPeriodic 1 L g) (Y : R3 → R3) (x : R3) :
    HasDerivWithinAt (fun r => g (x + r • Y x)) (advect Y g x) univ (0 : ℝ) := by
  rw [advect_eq_fderiv, hasDerivWithinAt_univ]
  exact (hg.smooth.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt (Y x)

theorem adv_test (hχ : SpatiallyPeriodic 1 L χ)
    (hu : SpatiallyPeriodic 1 L u) (hv : SpatiallyPeriodic 1 L v)
    (Y : R3 → R3) (x) :
    advect Y (fun x => test R (χ x) (u x) (v x)) x =
      test' R (χ x) (advect Y χ x) (u x) (advect Y u x) (v x) (advect Y v x) := by
  simpa only [zero_smul, add_zero] using
    (hasDerivWithinAt_univ.mp (line (per_test R hχ hu hv) Y x)).unique
      (hasDerivWithinAt_univ.mp
        (test_deriv R (line hχ Y x) (line hu Y x) (line hv Y x)))

theorem adv_density (hχ : SpatiallyPeriodic 1 L χ) (hu : SpatiallyPeriodic 1 L u)
    {Y : R3 → R3} (hY : advect Y χ = 0) (x) :
    advect Y (fun x => density R (χ x) (u x)) x =
      test R (χ x) (u x) (advect Y u x) := by
  simpa only [zero_smul, add_zero] using
    (hasDerivWithinAt_univ.mp (line (per_density R hχ hu) Y x)).unique
      (hasDerivWithinAt_univ.mp (density_deriv R
        ((line hχ Y x).congr_deriv (congrFun hY x)) (line hu Y x)))

/-! ## Entropy inequality -/

variable {R}

theorem zero_drift (hL : 0 < L) {b : R3 → R3} (hb : SpatiallyPeriodic 1 L b)
    (hz : coordDivergence b = 0) {f : R3 → ℝ} (hf : SpatiallyPeriodic 1 L f) :
    Continuous (advect b f) ∧ perAvg L (advect b f) = 0 :=
  ⟨(contDiff_advect (hb.smooth.of_le zero_le_one) hf.smooth (by simp)).continuous,
    perAvg_advect_zero hL hb.smooth hf.smooth hb.per hf.per (congrFun hz)⟩

/-- Estimate on the derivative of the energy, for any valid slice. -/
theorem Slice.energy'_le {z : ℝ}
    (h : Slice R L w z χ u u') (hw : w ∈ Icc (q / 4) (1 / 2)) (hz : 1 ≤ z)
    (hL : 0 < L) (hχ : SpatiallyPeriodic 1 L χ) (hχ' : ∀ x, χ x ∈ Icc 0 1)
    (hu : SpatiallyPeriodic 1 L u)
    (hA : IntegrableOn (fun x => test R (χ x) (u x) (u' x)) (perBox L)) :
    energy' R L χ u u' ≤ R.rate w * z ^ 2 * (energy R L χ u + R.pad w) := by
  obtain ⟨b, Y, F, hb, hb0, hfreeze, hY, hsol, hF, hcut, h⟩ := h
  let D x := density R (χ x) (u x)
  let A x := test R (χ x) (u x) (u' x)
  let B i := advect (Y i) (fun x => test R (χ x) (u x) (F i x))
  have hd := per_density R hχ hu
  have hD := hd.smooth.continuous
  obtain ⟨hv, hv0⟩ := zero_drift hL hb hb0 hd
  have hav : IntegrableOn (fun x => A x + advect b D x) (perBox L) :=
    hA.add (continuous_integrableOn_perBox (hf := hv) _)
  have hB (i) : Continuous (B i) ∧ perAvg L (B i) = 0 :=
    zero_drift hL (hY i) (hsol i) (per_test R hχ hu (hF i))
  have hs := continuous_finsetSum Finset.univ fun i _ => (hB i).1
  calc
    _ = perAvg L (fun x => A x + advect b D x - ∑ i, B i x) := by
      rw [perAvg_sub hav (continuous_integrableOn_perBox (hf := hs) _),
        perAvg_add hA (continuous_integrableOn_perBox (hf := hv) _),
        perAvg_sum (fun i _ => continuous_integrableOn_perBox (hf := (hB i).1) _),
        Finset.sum_eq_zero (fun i _ => (hB i).2), hv0, add_zero, sub_zero]
      rfl
    _ ≤ perAvg L (fun x => (R.rate w * z ^ 2) • (D x + R.pad w)) := by
      refine perAvg_mono hL (hav.sub (continuous_integrableOn_perBox (hf := hs) _))
        (continuous_integrableOn_perBox (hf := (continuous_const.mul (hD.add continuous_const))) _) ?_
      intro x _
      dsimp only [A, B, D]
      rw [adv_density R hχ hu hfreeze]
      simp_rw [adv_test R hχ hu (hF _)]
      rw [test, test, ← mul_add, ← inner_add_right]
      exact test_ineq hw (hχ' x).1 (hχ' x).2 hz (hcut x) (h x)
    _ = _ := by
      rw [perAvg_smul,
        perAvg_add (continuous_integrableOn_perBox (hf := hD) _)
          (continuous_integrableOn_perBox (hf := continuous_const) _),
        perAvg_const hL]
      rfl

omit [InnerProductSpace ℝ E] in
/-- Start below one, obtain rapid smallness of the energy. -/
theorem energy_initial (hw : w ∈ Icc (q / 4) (1 / 2))
    (hL : 0 < L) (hχ : ∀ x, χ x ∈ Icc 0 1)
    (hi : ∀ x, χ x ≠ 0 → ‖u x‖ ≤ 1 - w) :
    energy R L χ u ≤ R.pad w := by
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs, energy]
  refine norm_perAvg_le_const hL fun x _ => ?_
  rw [Real.norm_of_nonneg (density_nonneg ..), density]
  by_cases hx : χ x = 0
  · rw [hx, zero_pow (by decide), zero_mul]
    pay
  · pay [(hχ x).1, (hχ x).2, pow_le_pad R hw (hi x hx)]

theorem cube_test {f : R3 → ℝ} {x : R3} {r : ℝ}
    (hc : Continuous f) (hp : IsPer L f) (hn : ∀ y, 0 ≤ f y)
    (hr : 0 < r) (hr' : r ≤ L)
    (hi : ∀ y ∈ closedBall x r, 1 ≤ f y) :
    r ^ 3 ≤ L ^ 3 * perAvg L f := by
  have hc' : Continuous (fun y => f (x + y)) := hc.comp (continuous_const.add continuous_id)
  have hL := hr.trans_le hr'
  calc
    _ = ∫ _ : R3 in perBox r, (1 : ℝ) := by
      rw [setIntegral_const, real_volume_perBox hr, smul_eq_mul, mul_one]
    _ ≤ ∫ y in perBox r, f (x + y) := by
      refine setIntegral_mono_on (continuous_integrableOn_perBox (hf := continuous_const) _)
        (continuous_integrableOn_perBox (hf := hc') _) (measurableSet_perBox _) fun y hy => hi _ ?_
      rw [mem_closedBall, dist_eq_norm_sub, add_sub_cancel_left]
      exact (norm_le_of_mem_perBox_three hr.le hy).trans
        (mul_le_of_le_one_left hr.le (by norm_num))
    _ ≤ ∫ y in perBox L, f (x + y) :=
      setIntegral_mono_set (continuous_integrableOn_perBox (hf := hc') _) (.of_forall fun _ => hn _)
        (.of_forall fun y hy i =>
          Ico_subset_Ico (by gcongr) (by gcongr) (hy i))
    _ = _ := by rw [integral_perBox_comp_add_left hL hp, integral_perBox_eq hL, smul_eq_mul]

/-- A point spike and a crude derivative bound force too much energy on a cube. -/
theorem lt_one_of_low_energy {x : R3} (hL : L ∈ Icc R.M⁻¹ R.M)
    (hχ : SpatiallyPeriodic 1 L χ) (hu : SpatiallyPeriodic 1 L u)
    (he : energy R L χ u ≤ 4 * R.tiny)
    (hd : ∀ y ∈ closedBall x ((R.M ^ 4096)⁻¹), ‖fderiv ℝ u y‖ ≤ R.M ^ 2048)
    (hx : ∀ y ∈ closedBall x ((R.M ^ 4096)⁻¹), χ y = 1) :
    ‖u x‖ < 1 := by
  by_contra! hu1
  have hden := per_density R hχ hu
  suffices hs : ((R.M ^ 4096)⁻¹) ^ 3 ≤ L ^ 3 * energy R L χ u by
    pay [hs, hL.1, hL.2, he]
  refine cube_test hden.smooth.continuous hden.per (fun _ => density_nonneg ..)
    (by pay) (by pay [hL.1]) (x := x) fun y hy => ?_
  rw [density, hx y hy, one_pow, one_mul]
  have hdif : ‖u y - u x‖ ≤ q / 16 := by
    refine ((convex_closedBall x _).norm_image_sub_le_of_norm_fderiv_le
      (fun _ _ => hu.smooth.differentiable one_ne_zero _)
      (fun z hz => hd z hz) (mem_closedBall_self (by pay)) hy).trans ?_
    rw [mem_closedBall, dist_eq_norm_sub] at hy
    pay [hy]
  refine one_le_pow₀ ?_
  unfold T
  linarith only [hu1, hdif, norm_sub_norm_le (u x) (u y),
    norm_sub_rev (u x) (u y), sq_nonneg (‖u y‖ - 1)]

/-! ## Time evolution -/

variable {a b t : ℝ} {z : ℝ → ℝ}

/-- Close the differential inequality for total energy. -/
theorem gronwall (hz : Budget a b z) (hab : a ≤ b) (hw : w ∈ Icc (q / 4) (1 / 2))
    {e e' : ℝ → ℝ} (he : HasDerivR e e' (Icc a b)) (ha : e a ≤ R.pad w)
    (hd : ∀ t ∈ Ioo a b, e' t ≤ R.rate w * z t ^ 2 * (e t + R.pad w)) :
    e b ≤ 4 * R.tiny := by
  obtain ⟨H, H', hc, hh, hd'⟩ := hz.primitive
  -- Strict supersolution at contact, to use Mathlib's right-derivative fencing lemma.
  let B (t : ℝ) := 4 * (R.pad w * Real.exp (4 * R.rate w * H t))
  have hrate : 0 < R.rate w := by unfold Room.rate; pay [hw.1]
  have hB (t) (ht : t ∈ Icc a b) : 4 * R.pad w ≤ B t := by
    have : 0 ≤ 4 * R.rate w * H t := by pay [hrate, (hh t ht).1]
    unfold B
    pay [Real.one_le_exp this]
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hBb : B b ≤ 4 * R.tiny := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Room.pad, Room.rate, Room.tiny, ← Real.exp_add, Real.exp_le_exp]
    rw [neg_add_le_iff_le_add, ← sub_eq_add_neg, le_sub_iff_add_le]
    pay [hw.1, (hh b hb).2]
  refine le_trans ?_ hBb
  rcases hab.eq_or_lt with rfl | hlt
  · pay [ha, hB a hb]

  -- Start slightly after a.
  have ev : ∀ᶠ s in 𝓝[>] a, e s < 2 * R.pad w :=
    ((he.cont a ⟨le_rfl, hab⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hlt)).eventually
      (gt_mem_nhds (by pay [ha]))
  obtain ⟨s, hs, hs'⟩ := (ev.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hlt))).exists
  have hi : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs'.1.le
  have ho : Ico s b ⊆ Ioo a b := fun _ ht => ⟨hs'.1.trans_le ht.1, ht.2⟩
  refine image_le_of_deriv_right_lt_deriv_boundary' (B := B)
    (B' := fun t => B t * (4 * R.rate w * H' t)) (he.cont.mono hi)
    (fun _ ht => he.right (Ioo_subset_Ico_self (ho ht))) ?_ ?_ ?_ ?_ ⟨hs'.2.le, le_rfl⟩
  · pay [hs, hB s (Ioo_subset_Icc_self hs')]
  · unfold B
    have := hc.mono hi
    fun_prop
  · intro t ht
    unfold B
    simp only [mul_assoc]
    refine HasDerivAt.hasDerivWithinAt ?_
    exact (((((hd' t (ho ht)).1.const_mul _).const_mul _).exp).const_mul _).const_mul _
  · intro t ht heq
    pay [hrate, heq, hB t (Ioo_subset_Icc_self (ho ht)), hd t (ho ht), hz.one_le t (ho ht),
      (hd' t (ho ht)).2]

local notation "I" => Icc a b

/-- Right derivative through spatial average. Just need a uniform bound
on the pointwise time derivative; this gives a bound on slopes and thus DCT.
Integrability of the derivative follows as a bonus (no regularity needed on it). -/
theorem deriv_avg {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g g' : ℝ → V d → F} {C : ℝ}
    (hL : 0 < L) (dt : HasDtR g g' I)
    (hi : ∀ t ∈ I, IntegrableOn (g t) (perBox L))
    (hb : ∀ t ∈ Ico a b, ∀ x, ‖g' t x‖ ≤ C) :
    HasDerivR (fun t => perAvg L (g t)) (fun t => perAvg L (g' t)) I ∧
      ∀ t ∈ Ico a b, IntegrableOn (g' t) (perBox L) := by
  have hl (s) (hs : s ∈ I) (t) (ht : t ∈ I) (x) : ‖g s x - g t x‖ ≤ C * |s - t| :=
    (dt x).norm_sub (fun r hr => hb r hr x) hs ht
  have hc : ContinuousOn (fun t => perAvg L (g t)) I := by
    refine (LipschitzOnWith.of_dist_le_mul (K := C.toNNReal) ?_).continuousOn
    intro s hs t ht
    rw [dist_eq_norm_sub, Real.dist_eq, ← perAvg_sub (hi s hs) (hi t ht)]
    exact (norm_perAvg_le_const hL (fun x _ => hl s hs t ht x)).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))

  suffices ∀ t ∈ Ico a b,
      HasDerivWithinAt (fun s => perAvg L (g s)) (perAvg L (g' t)) (Ici t) t ∧
      IntegrableOn (g' t) (perBox L) from
    ⟨.of_right hc (fun t ht => (this t ht).1), fun t ht => (this t ht).2⟩
  intro t ht
  have ht' := Ico_subset_Icc_self ht
  let μ := volume.restrict (perBox (d := d) L)
  let D (s) x := (s - t)⁻¹ • (g s x - g t x)
  have hev : ∀ᶠ s in 𝓝[>] t, s ∈ I :=
    mem_of_superset (Icc_mem_nhdsGT ht.2) (Icc_subset_Icc_left ht.1)
  have hm : ∀ᶠ s in 𝓝[>] t, AEStronglyMeasurable (D s) μ :=
    hev.mono fun s hs => ((hi s hs).sub (hi t ht')).aestronglyMeasurable.const_smul _
  have hd (x) : Tendsto (fun s => D s x) (𝓝[>] t) (𝓝 (g' t x)) := by
    have := hasDerivWithinAt_iff_tendsto_slope.mp ((dt x).right ht)
    rw [Ici_sdiff_left] at this
    exact this
  have hC : Integrable (fun _ => C) μ := continuous_integrableOn_perBox (hf := continuous_const) _
  constructor
  · have h : Tendsto (fun s => ∫ x, D s x ∂μ) (𝓝[>] t) (𝓝 (∫ x, g' t x ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence _ hm ?_ hC (.of_forall hd)
      filter_upwards [hev, eventually_mem_nhdsWithin] with s hs hts
      refine .of_forall fun x => ?_
      simp only [D, norm_smul, norm_inv, Real.norm_eq_abs]
      exact (inv_mul_le_iff₀ (abs_pos.mpr (sub_pos.mpr hts).ne')).mpr
        ((hl s hs t ht' x).trans_eq (mul_comm ..))
    have h' : Tendsto (fun s => perAvg L (D s)) (𝓝[>] t) (𝓝 (perAvg L (g' t))) :=
      h.const_smul _
    rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
    refine h'.congr' (hev.mono fun s hs => ?_)
    simp only [D]
    rw [perAvg_smul, perAvg_sub (hi s hs) (hi t ht'), slope_def_module]
  · obtain ⟨u, hu, hm⟩ := exists_seq_forall_of_frequently hm.frequently
    exact hC.mono'
      (aestronglyMeasurable_of_tendsto_ae atTop hm (.of_forall fun x => (hd x).comp hu))
      (.of_forall (hb t ht))

/-- Convenience for equations already carrying `CxRPer` regularity. -/
public theorem bound_of_cxRPer {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → R3 → F} (h : CxRPer k L f I) (hL : 0 < L) :
    ∃ C, ∀ t ∈ Ico a b, ∀ x, ‖f t x‖ ≤ C := by
  have h₀ : CxRPer (↑(0 : ℕ)) L f I := h.of_le (by simp)
  obtain ⟨C, hb⟩ := h₀.bdd 0 le_rfl
  exact ⟨C, fun t ht x =>
    ((h₀.slice t (Ico_subset_Icc_self ht)).norm_le hL x).trans (hb t (Ico_subset_Icc_self ht))⟩

variable {f f' : ℝ → R3 → E}

theorem energy_deriv (hL : 0 < L) (hχ : SpatiallyPeriodic 1 L χ)
    (hf : CxPer 1 L f I)
    (hf' : ∃ C, ∀ t ∈ Ico a b, ∀ x, ‖f' t x‖ ≤ C) (dt : HasDtR f f' I) :
    HasDerivR (fun t => energy R L χ (f t)) (fun t => energy' R L χ (f t) (f' t)) I ∧
    ∀ t ∈ Ico a b, IntegrableOn (fun x => test R (χ x) (f t x) (f' t x)) (perBox L) := by
  obtain ⟨C, hb⟩ := hf'
  -- The entropy variable multiplying f' is spatially C¹ and bounded.
  have hm : CxPer 1 L (fun t x =>
      (R.n + 2 : ℝ) * χ x ^ 2 * T R (f t x) ^ (R.n + 1)) I :=
    ⟨(hχ.cxPer.toSpatialContDiffOn.postcomp _ (contDiff_const.mul (contDiff_id.pow 2))).mul
      (hf.toSpatialContDiffOn.postcomp _
        (((contDiff_const.add (contDiff_id.norm_sq ℝ)).div_const _).pow _)),
      fun t ht i x => by rw [hχ.per, hf.per t ht]⟩
  obtain ⟨B, hB⟩ := bound_of_cxRPer
    ((hm.bil0 hf hL .smul).cxRPer hL isCompact_Icc) hL
  refine deriv_avg (C := B * C)
    hL ?_ (fun t ht => continuous_integrableOn_perBox
      (hf := (per_density R hχ (hf.slice t ht)).smooth.continuous) _)
    ?_
  · refine fun x => ⟨?_, fun t ht =>
      density_deriv R (hasDerivWithinAt_const ..) ((dt x).deriv t ht)⟩
    exact continuousOn_const.mul
      (((continuousOn_const.add ((dt x).cont.norm.pow 2)).div_const _).pow _)
  · intro t ht x
    rw [test, ← real_inner_smul_left]
    have := hB t ht x
    exact (norm_inner_le_norm ..).trans
      (mul_le_mul this (hb t ht x) (norm_nonneg _) ((norm_nonneg _).trans this))

/-- **No spike**. Energy argument across the entire interval, with
a crude endpoint gradient bound at the test time. We may test at interior
points of the plateau of the cutoff χ. -/
public theorem no_spike (hL : L ∈ Icc R.M⁻¹ R.M) (hw : w ∈ Icc (R.q / 4) (1 / 2))
    (hf : CxPer 1 L f I)
    (hf' : ∃ C, ∀ t ∈ Ico a b, ∀ x, ‖f' t x‖ ≤ C) (dt : HasDtR f f' I)
    (hz : Budget a b z) (hχ : SpatiallyPeriodic 1 L χ) (hc : ∀ x, χ x ∈ Icc 0 1)
    (hs : ∀ t ∈ Ioo a b, Slice R L w (z t) χ (f t) (f' t))
    (hi : ∀ x, χ x ≠ 0 → ‖f a x‖ ≤ 1 - w)
    (ht : t ∈ I)
    {x} (hd : ∀ y ∈ closedBall x ((R.M ^ 4096)⁻¹), ‖fderiv ℝ (f t) y‖ ≤ R.M ^ 2048)
    (hx : ∀ y ∈ closedBall x ((R.M ^ 4096)⁻¹), χ y = 1) :
    ‖f t x‖ < 1 := by
  have hLp := (inv_pos.mpr R.M_pos).trans_le hL.1
  refine lt_one_of_low_energy hL hχ (hf.slice _ ht) ?_ hd hx
  obtain ⟨he, hi'⟩ := energy_deriv (R := R) hLp hχ hf hf' dt
  refine gronwall (hz.mono ht.2) ht.1 hw
    (he.mono (Icc_subset_Icc_right ht.2))
    (energy_initial hw hLp hc hi) ?_
  intro s hs'
  have hs₁ := Ioo_subset_Ioo_right ht.2 hs'
  have hs₂ := Ioo_subset_Icc_self hs₁
  exact (hs _ hs₁).energy'_le hw (hz.one_le _ hs₁) hLp hχ hc
    (hf.slice _ hs₂) (hi' s (Ioo_subset_Ico_self hs₁))

end Entropy
end VorticityPreparation.LocalizedVorticity.Passive

end

end OAI.MathematicalPhysics.NavierStokes
