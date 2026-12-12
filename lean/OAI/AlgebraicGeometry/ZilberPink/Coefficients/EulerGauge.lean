module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import OAI.NumberTheory.Transcendence.MumfordTate.M.RHResidue

/-!
# Removing a nonresonant simple pole analytically
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open Finset Filter Topology

section

variable {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]

/-- Formal recurrence solving `zG' = GA - A(0)G`. -/
private def Recurs (a b : ℕ → E) : Prop :=
  ∀ n : ℕ, (n:ℂ) • b n =
    (∑ i ∈ range (n+1), b i * a (n-i)) - a 0 * b n

private lemma Recurs.scale {a b : ℕ → E} (h : Recurs a b) (z : ℂ) :
    Recurs (fun i => z^i • a i) (fun i => z^i • b i) := by
  intro n
  beta_reduce
  rw [smul_comm, h, smul_sub, smul_sum, pow_zero, one_smul, mul_smul_comm]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add,
    Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi))]

private lemma Recurs.bound {a b : ℕ → E} (h : Recurs a b)
    (ha : Summable fun i => ‖a i‖) :
    ∃ M : ℝ, ∀ n, ‖b n‖ ≤ M := by
  let D := (∑' i, ‖a i‖) + ‖a 0‖
  obtain ⟨d,hd⟩ := exists_nat_gt D
  refine ⟨∑ i ∈ range d, ‖b i‖, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases small : n < d
    · exact single_le_sum (f := fun j => ‖b j‖) (by intros; positivity) (mem_range.mpr small)
    by_contra! big
    have pos : 0 < ‖b n‖ := lt_of_le_of_lt (by positivity) big
    have hb i (hi : i ∈ range (n+1)) : ‖b i‖ ≤ ‖b n‖ := by
      rcases (Nat.lt_succ_iff.mp (mem_range.mp hi)).eq_or_lt with rfl|hi
      · exact le_rfl
      · exact (ih _ hi).trans big.le
    have hs : ‖∑ i ∈ range (n+1), b i * a (n-i)‖ ≤ (∑' i, ‖a i‖) * ‖b n‖ :=
      calc
        _ ≤ ∑ i ∈ range (n+1), ‖a (n-i)‖ * ‖b n‖ :=
          (norm_sum_le ..).trans (sum_le_sum fun i hi => (norm_mul_le ..).trans (by
            rw [mul_comm]; gcongr; exact hb _ hi))
        _ ≤ _ := by
          rw [← sum_mul, show ∑ i ∈ range (n+1), ‖a (n-i)‖ =
            ∑ i ∈ range (n+1), ‖a i‖ from sum_range_reflect (fun i => ‖a i‖) (n+1)]
          gcongr
          exact ha.sum_le_tsum _ (by intros; positivity)
    have hn : (n:ℝ) * ‖b n‖ ≤ D * ‖b n‖ := by
      unfold D
      rw [← Complex.norm_natCast, ← norm_smul, h, add_mul]
      exact (norm_sub_le ..).trans (add_le_add hs (norm_mul_le ..))
    exact (hd.trans_le (Nat.cast_le.mpr (le_of_not_gt small))).not_ge
      ((mul_le_mul_iff_of_pos_right pos).mp hn)

variable [FiniteDimensional ℂ E]

private lemma recurrence (a : ℕ → E)
    (h : ∀ n : ℕ, 0 < n → ∀ X : E, (n:ℂ) • X = X * a 0 - a 0 * X → X = 0) :
    ∃ b, b 0 = 1 ∧ Recurs a b := by
  let L (n : ℕ) : E →ₗ[ℂ] E := {
    toFun X := (n:ℂ) • X - (X * a 0 - a 0 * X)
    map_add' _ _ := by simp only [smul_add, add_mul, mul_add]; abel
    map_smul' c X := by
      rw [smul_comm, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← smul_sub]
      rfl }
  have hs (n : ℕ) (hn : 0 < n) : Function.Surjective (L n) :=
    LinearMap.injective_iff_surjective.mp
      ((injective_iff_map_eq_zero _).mpr fun X hX => h n hn X (sub_eq_zero.mp hX))
  choose Y hY using hs
  let F (n : ℕ) (b : ∀ i, i < n → E) : E := if hn : 0 < n then Y n hn
    (∑ i ∈ range n, (if hi : i < n then b i hi else 0) * a (n-i)) else 1
  let b : ℕ → E := wellFounded_lt.fix F
  have eqn n : b n = F n (fun i _ => b i) := wellFounded_lt.fix_eq F _
  have b0 : b 0 = 1 := by rw [eqn]; simp [F]
  refine ⟨b,b0,fun n => ?_⟩
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [b0]
  rw [sum_range_succ, Nat.sub_self, add_sub_assoc, ← sub_eq_iff_eq_add]
  change L n (b n) = _
  rw [eqn]; unfold F; rw [dite_eq_left hn, hY]
  exact sum_congr rfl fun i hi => by rw [dite_eq_left (mem_range.mp hi)]

private lemma solve {A : ℂ → E}
    (ha : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ A z)
    (h : ∀ n : ℕ, 0 < n → ∀ X : E, (n:ℂ) • X = X * A 0 - A 0 * X → X = 0) :
    ∃ G : ℂ → E, G 0 = 1 ∧ ∀ᶠ z in 𝓝 0,
      DifferentiableAt ℂ G z ∧ z • deriv G z = G z * A z - A 0 * G z := by
  have := FiniteDimensional.complete ℂ E
  let := NormedSpace.restrictScalars ℝ ℂ E
  have := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨p,hp⟩ : AnalyticAt ℂ A 0 :=
    DifferentiableOn.analyticAt (fun z hz => DifferentiableAt.differentiableWithinAt hz) ha
  let a := p.coeff
  have h0 : a 0 = A 0 := hp.coeff_zero _
  have has : ∀ᶠ z in 𝓝 0, HasSum (fun n => z^n • a n) (A z) := by
    simpa only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff] using hp.eventually_hasSum
  rw [← h0] at h
  obtain ⟨b,b0,hb⟩ := recurrence a h
  let f (n : ℕ) (z : ℂ) := z^n • b n
  refine ⟨fun z => ∑' n, f n z, ?_, ?_⟩
  · dsimp
    rw [tsum_eq_single 0 (fun i hi => by simp [f, hi])]
    simp [f, b0]
  obtain ⟨w,hw,wn⟩ := ((has.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := ({0}ᶜ : Set ℂ)))).exists
  obtain ⟨M,hM⟩ := (hb.scale w).bound hw.summable.norm
  let U := Metric.ball (0:ℂ) (‖w‖/2)
  have Uo : IsOpen U := Metric.isOpen_ball
  have U0 : U ∈ 𝓝 (0:ℂ) := Metric.ball_mem_nhds _ (half_pos (norm_pos_iff.mpr wn))
  have le (n : ℕ) (z : ℂ) (hz : z ∈ U) :
      ‖f n z‖ ≤ (1/2:ℝ)^n * M := calc
    _ ≤ (1/2:ℝ)^n * ‖w^n • b n‖ := by
      unfold f
      rw [norm_smul, norm_pow, norm_smul, norm_pow, ← mul_assoc, ← mul_pow]
      have : ‖z‖ ≤ 1/2 * ‖w‖ := by
        rw [mul_comm, ← mul_div_assoc, mul_one]
        rw [← dist_zero_right]; exact (Metric.mem_ball.mp hz).le
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (hM n) (by positivity)
  have geo := (summable_geometric_two.mul_right M)
  have df (n : ℕ) : DifferentiableOn ℂ (f n) U := by unfold f; fun_prop
  filter_upwards [has, U0] with z hz zu
  refine ⟨(Complex.differentiableOn_tsum_of_summable_norm geo df Uo le).differentiableAt
    (Uo.mem_nhds zu), ?_⟩
  have sn : Summable fun i => ‖f i z‖ :=
    geo.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => le i z zu)
  apply ((Complex.hasSum_deriv_of_summable_norm geo df Uo le zu).const_smul z).unique
  rw [← hz.tsum_eq, ← h0]
  convert! (hasSum_sum_range_mul_of_summable_norm sn hz.summable.norm).sub
    (sn.of_norm.hasSum.mul_left (a 0)) using 1
  funext n
  have ed : z • deriv (f n) z = (n:ℂ) • f n z := by
    unfold f
    rw [((hasDerivAt_pow n z).smul_const (b n)).deriv, smul_smul, smul_smul]
    congr 1
    cases n <;> simp [pow_succ]
    ring
  rw [ed]
  simpa only [pow_zero, one_smul] using hb.scale z n

end

open Matrix

@[expose] public section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- No two eigenvalues of a residue matrix differ by a positive integer. -/
def Nonresonant (B : Matrix ι ι ℂ) : Prop :=
  ∀ x : ℂ, (B - x • 1).det = 0 →
    ∀ n : ℕ, 0 < n → (B - (x + n) • 1).det ≠ 0

variable {B : Matrix ι ι ℂ}

lemma Nonresonant.of_nilpotent (h : IsNilpotent B) : Nonresonant B := by
  have only (x : ℂ) (e : (B - x • 1).det = 0) : x = 0 := by
    by_contra hx
    have := (Matrix.isUnit_iff_isUnit_det _).mp (h.smul x⁻¹).isUnit_one_sub
    apply this.ne_zero
    rw [show 1 - x⁻¹ • B = (-x⁻¹) • (B - x • 1) by
      rw [neg_smul, smul_sub, inv_smul_smul₀ hx, neg_sub],
      det_smul, e, mul_zero]
  intro x hx n hn e
  have hp := only _ e
  rw [only _ hx, zero_add] at hp
  exact (ne_of_gt hn) (by exact_mod_cast hp)

/-- Nonresonance permits analytic reduction to a constant Euler system. -/
theorem exists_euler_gauge {A : ℂ → Matrix ι ι ℂ}
    (ha : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ A z)
    (hn : Nonresonant (A 0)) :
    ∃ G : ℂ → Matrix ι ι ℂ, G 0 = 1 ∧ ∀ᶠ z in 𝓝 0,
      DifferentiableAt ℂ G z ∧ z • deriv G z = G z * A z - A 0 * G z := by
  open scoped Matrix.Norms.Operator in
    refine solve ha ?_
  intro n np X e
  by_contra ne
  have er : A 0 * X = X * (A 0 - (n:ℂ) • 1) := by
    rw [mul_sub, Matrix.mul_smul, mul_one, e, sub_sub_cancel]
  obtain ⟨x,hx,hxn⟩ := OAI.NumberTheory.Transcendence.MumfordTate.M.RH.shared_eigen ne er
  exact hn x hx n np (by rwa [add_comm, add_smul, ← sub_sub])

local notation "M" => Matrix ι ι ℂ

-- As in OAI.NumberTheory.Transcendence.Curves.Conn.Ray.
open scoped Matrix.Norms.Operator in
private lemma ratio {U : Set ℂ} (ho : IsOpen U) (hc : IsConnected U)
    {F G W : ℂ → M}
    (df : ∀ z ∈ U, HasDerivAt F (F z * W z) z ∧ IsUnit (F z))
    (dg : ∀ z ∈ U, HasDerivAt G (G z * W z) z ∧ IsUnit (G z)) :
    ∃ C : M, IsUnit C ∧ ∀ z ∈ U, F z = C * G z := by
  let R (z) := F z * Ring.inverse (G z)
  have dr z (hz : z ∈ U) : HasDerivAt R 0 z := by
    obtain ⟨g,ug⟩ := dg z hz
    have di : HasDerivAt (Ring.inverse ∘ G)
        (-(Ring.inverse (G z) * (G z * W z) * Ring.inverse (G z))) z := by
      rw [show Ring.inverse (G z) = _ from Ring.inverse_unit ug.unit]
      exact (hasFDerivAt_ringInverse ug.unit).comp_hasDerivAt z g
    convert! (df z hz).1.mul di using 1
    rw [← mul_assoc _ (G z), Ring.inverse_mul_cancel _ ug, one_mul,
      Function.comp_apply, mul_neg, mul_assoc, add_neg_cancel]
  obtain ⟨x,hx⟩ := hc.nonempty
  refine ⟨R x, (df x hx).2.mul (dg x hx).2.ringInverse, fun z hz => ?_⟩
  rw [ho.is_const_of_deriv_eq_zero (f := R) hc.isPreconnected
    (fun z hz => (dr z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (dr z hz).deriv) hx hz]
  unfold R; rw [mul_assoc, Ring.inverse_mul_cancel _ (dg z hz).2, mul_one]

/-- Explicit logarithmic expression on a tail.
The tail filter has a base of connected opens (e.g. upper half-planes).
`ℓ` is the logarithmic coordinate; the local coordinate is `exp (ℓ z)`.
-/
theorem exists_log_form {A P : ℂ → M} {ℓ d : ℂ → ℂ} {L : Filter ℂ}
    (ha : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ A z)
    (hn : Nonresonant (A 0))
    (base : ∀ s ∈ L, ∃ U ∈ L, IsOpen U ∧ IsConnected U ∧ U ⊆ s)
    (small : Tendsto (fun z => Complex.exp (ℓ z)) L (𝓝 0))
    (hp : ∀ᶠ z in L, HasDerivAt ℓ (d z) z ∧ IsUnit (P z) ∧
      HasDerivAt P (P z * (d z • A (Complex.exp (ℓ z)))) z) :
    ∃ (C : M) (G : ℂ → M), IsUnit C ∧ G 0 = 1 ∧
      (∀ᶠ z in 𝓝 0, DifferentiableAt ℂ G z ∧ IsUnit (G z)) ∧
      (∀ᶠ z in L, P z = C * NormedSpace.exp (ℓ z • A 0) * G (Complex.exp (ℓ z))) := by
  open scoped Matrix.Norms.Operator in
    obtain ⟨G,h0,hg⟩ := exists_euler_gauge ha hn
    have ug : ∀ᶠ z in 𝓝 0, IsUnit (G z) :=
      hg.self_of_nhds.1.continuousAt (Units.isOpen.mem_nhds (show IsUnit (G 0) by simp [h0]))
    obtain ⟨U,hU,ho,hc,hs⟩ := base _ (hp.and (small.eventually (hg.and ug)))
    let q z := Complex.exp (ℓ z)
    let F z := NormedSpace.exp (ℓ z • A 0) * G (q z)
    have df z (hz : z ∈ U) : HasDerivAt F (F z * (d z • A (q z))) z ∧ IsUnit (F z) := by
      obtain ⟨⟨dl,-⟩,⟨dg,eq⟩,unitG⟩ := hs hz
      change q z • _ = _ at eq
      refine ⟨?_, (NormedSpace.isUnit_exp _).mul unitG⟩
      have dq : HasDerivAt q (d z * q z) z := by rw [mul_comm]; exact dl.cexp
      convert! ((hasDerivAt_exp_smul_const (A 0) _).scomp z dl).mul
        (dg.hasDerivAt.scomp z dq) using 1
      erw [mul_smul, eq]
      simp only [F, Function.comp_apply, q, Matrix.mul_smul, Matrix.smul_mul,
        mul_assoc, mul_sub, ← smul_add, add_sub_cancel]
      rfl
    obtain ⟨C,hC,h⟩ := ratio ho hc (W := fun z => d z • A (q z)) (F := P)
      (fun z hz => (hs hz).1.2.symm) df
    refine ⟨C,G,hC,h0,(hg.mono fun _ h => h.1).and ug, ?_⟩
    filter_upwards [hU] with z hz
    rw [mul_assoc]
    exact h z hz

end

end OAI.AlgebraicGeometry.ZilberPink.Coefficients
