module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries

/-!
Analytic and algebraic basics of convergent q-series.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open UpperHalfPlane Filter
open Function.Periodic (qParam)
open scoped ModularForm MatrixGroups Manifold Topology

variable {w : ℝ} {f g : ℍ → ℂ} {a b : ℕ → ℂ}

theorem qParam_add (w) (z u : ℂ) :
    qParam w (z+u) = qParam w z * qParam w u := by
  unfold qParam
  rw [mul_add, add_div, Complex.exp_add]

theorem qParam_width (hw : w ≠ 0) : qParam w w = 1 := by
  unfold qParam
  rw [mul_div_cancel_right₀ _ (by exact_mod_cast hw), Complex.exp_two_pi_mul_I]

theorem Period.periodic (hf : Period w f) :
    Function.Periodic (f ∘ ofComplex) w := by
  intro z
  simp only [Function.comp_apply]
  rw [add_comm]
  rcases lt_or_ge 0 z.im with h|h
  · rw [ofComplex_apply_of_im_pos (by simpa using h), ofComplex_apply_of_im_pos h]
    exact hf ⟨z,h⟩
  · rw [ofComplex_apply_of_im_nonpos (by simpa using h), ofComplex_apply_of_im_nonpos h]

theorem QSeries.period (h : QSeries w f a) (hw : w ≠ 0) : Period w f := by
  intro z
  refine (h (w +ᵥ z)).unique ?_
  simpa [qParam_add, qParam_width hw] using h z

theorem mdifferentiable_qParam (w) : MDiff fun z : ℍ => qParam w z :=
  (show Differentiable ℂ (qParam w) from by unfold qParam; fun_prop).mdifferentiable.comp
    mdifferentiable_coe

theorem QSeries.bounded (h : QSeries w f a) (hw : 0 < w) :
    IsBoundedAtImInfty f := isBoundedAtImInfty_of_hasSum_qExpansion hw h

private theorem q_diff (h : QSeries w f a) (hw : 0 < w) (z : ℍ) :
    MDiffAt f z ∧ HasSum (fun n => deriv (fun x => a n * qParam w x ^ n) (z:ℂ))
      (deriv (f ∘ ofComplex) z) := by
  let v : ℍ := ⟨⟨0,z.im/2⟩,half_pos z.im_pos⟩
  let U := {x : ℂ | v.im < x.im}
  let F n x := a n * qParam w x ^ n
  have hu : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hz : (z:ℂ) ∈ U := half_lt_self z.im_pos
  have hd : ∀ n, DifferentiableOn ℂ (F n) U := by
    unfold F qParam
    fun_prop
  have hs := (h v).summable.norm
  have hb (n) (x) (hx : x ∈ U) : ‖F n x‖ ≤ ‖F n v‖ := by
    simp only [F, norm_mul,norm_pow,Function.Periodic.norm_qParam]
    change v.im < x.im at hx
    gcongr ?_ * Real.exp (?_ / ?_) ^ n
    exact mul_le_mul_of_nonpos_left hx.le (by have := Real.pi_pos; linarith)
  have he : f ∘ ofComplex =ᶠ[𝓝 (z:ℂ)] fun x => ∑' n, F n x := by
    filter_upwards [hu.mem_nhds hz] with x hx
    rw [Function.comp_apply,ofComplex_apply_of_im_pos (lt_trans v.im_pos hx)]
    exact (h _).tsum_eq.symm
  rw [UpperHalfPlane.mdifferentiableAt_iff, he.deriv_eq]
  exact ⟨((Complex.differentiableOn_tsum_of_summable_norm hs hd hu hb).differentiableAt
    (hu.mem_nhds hz)).congr_of_eventuallyEq he, Complex.hasSum_deriv_of_summable_norm hs hd hu hb hz⟩

namespace QSeries

theorem holo (h : QSeries w f a) (hw : 0 < w) : MDiff f := fun z => (q_diff h hw z).1

open scoped Real in
theorem normalizedDeriv (h : QSeries w f a) (hw : 0 < w) :
    QSeries w (fun z => (2*π*Complex.I)⁻¹ * deriv (f ∘ ofComplex) z)
      (fun n => a n * (n/w)) := by
  intro z
  let t : ℂ := 2*π*Complex.I
  have ht : t ≠ 0 := Complex.two_pi_I_ne_zero
  refine ((q_diff h hw z).2.mul_left t⁻¹).congr_fun fun n => ?_
  have hF (x) : a n * qParam w x ^ n = a n * Complex.exp (n*(t*x/w)) := by
    rw [Complex.exp_nat_mul]
    rfl
  simp_rw [hF]
  have hd := (((((hasDerivAt_id' (z:ℂ)).const_mul t).div_const w).const_mul
    (n:ℂ)).cexp.const_mul (a n)).deriv
  rw [hd,Complex.exp_nat_mul]
  change _ = _ * (_ * (qParam w z ^ n * _))
  rw [eq_inv_mul_iff_mul_eq₀ ht]
  ring


theorem analytic (h : QSeries w f a) (hw : 0 < w) :
    AnalyticAt ℂ (cuspFunction w f) 0 :=
  analyticAt_cuspFunction_zero hw (h.period hw.ne').periodic (h.holo hw) (h.bounded hw)

theorem qcoef_eq (h : QSeries w f a) (hw : 0 < w) :
    qcoef w f = a := by
  let F : C(ℍ,ℂ) := ⟨f,(h.holo hw).continuous⟩
  funext n
  exact (qExpansion_coeff_unique F hw (h.analytic hw) h n).symm

theorem unique (h : QSeries w f a) (h' : QSeries w f b) (hw : 0 < w) :
    a = b := (h.qcoef_eq hw).symm.trans (h'.qcoef_eq hw)

theorem ext (h : QSeries w f a) (h' : QSeries w g a) :
    f = g := funext fun z => (h z).unique (h' z)

theorem limit (h : QSeries w f a) (hw : 0 < w) :
    Tendsto f atImInfty (𝓝 (a 0)) := by
  rw [← h.qcoef_eq hw,qcoef,qExpansion_coeff_zero hw (h.analytic hw)
    (h.period hw.ne').periodic, ← cuspFunction_apply_zero hw (h.analytic hw)
    (h.period hw.ne').periodic]
  simpa only [Function.comp_def, eq_cuspFunction _ hw.ne' (h.period hw.ne').periodic] using
    (h.analytic hw).continuousAt.tendsto.comp (qParam_tendsto_atImInfty hw)

theorem of_bounded (hw : 0 < w) (hp : Period w f)
    (h : MDiff f) (hb : IsBoundedAtImInfty f) :
    QSeries w f (qcoef w f) := hasSum_qExpansion hw hp.periodic h hb

theorem zero : QSeries w 0 0 := by
  intro z
  simp

theorem add (h : QSeries w f a) (h' : QSeries w g b) :
    QSeries w (f+g) (a+b) := by
  intro z
  simpa [add_mul] using (h z).add (h' z)

theorem neg (h : QSeries w f a) : QSeries w (-f) (-a) := by
  intro z
  simpa using (h z).neg

theorem sub (h : QSeries w f a) (h' : QSeries w g b) :
    QSeries w (f-g) (a-b) := by simpa only [sub_eq_add_neg] using h.add h'.neg

theorem smul (h : QSeries w f a) (c : ℂ) : QSeries w (c • f) (c • a) := by
  intro z
  simpa [mul_assoc] using (h z).mul_left c

theorem sum {ι : Type*} {s : Finset ι}
    {F : ι → ℍ → ℂ} {A : ι → ℕ → ℂ} (h : ∀ i ∈ s, QSeries w (F i) (A i)) :
    QSeries w (∑ i ∈ s, F i) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

theorem mul (h : QSeries w f a) (h' : QSeries w g b) :
    QSeries w (f*g) (fun n => ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) := by
  intro z
  have ha := (h z).summable.norm
  have hb := (h' z).summable.norm
  rw [Pi.mul_apply, ← (h z).tsum_eq, ← (h' z).tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hb]
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm
    ha hb).of_norm.hasSum.congr_fun fun n => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp,pow_add]
  exact mul_mul_mul_comm _ _ _ _

theorem single (n : ℕ) (c : ℂ) :
    QSeries w (fun z => c*qParam w z^n) (fun m => if m=n then c else 0) := by
  intro z
  refine (hasSum_ite_eq n _).congr_fun fun m => ?_
  dsimp only
  split
  · rename_i e; rw [e]
  · rw [zero_mul]

theorem const (c : ℂ) : QSeries w (fun _ => c) (fun m => if m=0 then c else 0) := by
  simpa using single (w := w) 0 c

theorem shift (h : QSeries w f a) (x : ℝ) :
    QSeries w (fun z => f (x +ᵥ z)) (fun n => a n * qParam w x ^ n) := by
  intro z
  simpa [qParam_add,mul_pow,mul_assoc] using h (x +ᵥ z)

variable {d : ℕ}

private theorem dilate_hasSum_iff (hd : 0 < d) {q t : ℂ} :
    HasSum (fun n => (if d ∣ n then a (n/d) else 0) * q ^ n) t ↔
    HasSum (fun n => a n * (q^d) ^ n) t := by
  rw [← (mul_right_injective₀ hd.ne').hasSum_iff]
  · simp [Function.comp_def,Nat.mul_div_cancel_left _ hd,pow_mul]
  · intro n hn
    rw [_root_.ite_eq_right, zero_mul]
    rintro ⟨k,rfl⟩
    exact hn ⟨k,rfl⟩

theorem widen (h : QSeries w f a) (hd : 0 < d) :
    QSeries (d*w) f (fun n => if d ∣ n then a (n/d) else 0) := by
  intro z
  refine (dilate_hasSum_iff hd).mpr ((h z).congr_fun fun n => ?_)
  suffices qParam (d*w) z ^ d = qParam w z from by rw [this]
  rw [qParam, ← Complex.exp_nat_mul,qParam]
  push_cast
  rw [← mul_div_assoc, mul_div_mul_left _ _ (show (d:ℂ) ≠ 0 by exact_mod_cast hd.ne')]

theorem stretch (h : QSeries w f a) (hd : 0 < d) {R : ℍ → ℍ}
    (hR : ∀ z : ℍ, (R z : ℂ) = d * z) :
    QSeries w (fun z => f (R z)) (fun n => if d ∣ n then a (n/d) else 0) := by
  intro z
  refine (dilate_hasSum_iff hd).mpr ((h (R z)).congr_fun fun n => ?_)
  rw [hR,qParam,qParam,← Complex.exp_nat_mul]
  rw [← mul_div_assoc,mul_left_comm (d:ℂ)]

end QSeries

variable {d : ℕ} [NeZero d]

theorem qParam_div (hw : w ≠ 0) (b : ℤ) :
    qParam w (w*b/d) = ZMod.stdAddChar (b : ZMod d) := by
  rw [qParam,ZMod.stdAddChar_coe, ← mul_div_assoc, div_right_comm,
    mul_left_comm _ (w:ℂ), mul_div_cancel_left₀ _ (by exact_mod_cast hw : (w:ℂ) ≠ 0)]

theorem qParam_val (hw : w ≠ 0) (x : ZMod d) :
    qParam w (w*x.val/d) = ZMod.stdAddChar x := by
  simpa using (qParam_div (d := d) hw x.val)

/-- Project onto a progression. -/
def slice (w : ℝ) (r : ZMod d) (f : ℍ → ℂ) : ℍ → ℂ :=
  (d:ℂ)⁻¹ • ∑ x : ZMod d, ZMod.stdAddChar (x * -r) •
    fun z => f ((w*x.val/d) +ᵥ z)

theorem QSeries.slice (h : QSeries w f a) (hw : w ≠ 0) (r : ZMod d) :
    QSeries w (slice w r f) (fun n => if (n : ZMod d) = r then a n else 0) := by
  have gx (x : ZMod d) := (h.shift (w*x.val/d)).smul (ZMod.stdAddChar (x * -r))
  have g := (QSeries.sum (s := Finset.univ) (fun x _ => gx x)).smul ((d:ℂ)⁻¹)
  unfold Modular.slice
  convert g using 1
  funext n
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  push_cast
  have e (x : ZMod d) :
      ZMod.stdAddChar (x * -r) * (a n * qParam w (w * x.val / d)^n) =
        ZMod.stdAddChar (x * ((n:ZMod d)-r)) * a n := by
    rw [qParam_val hw, ← AddChar.map_nsmul_eq_pow, mul_comm (a n),
      ← mul_assoc, ← AddChar.map_add_eq_mul,nsmul_eq_mul]
    congr 2
    ring
  simp_rw [e]
  rw [← Finset.sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),
    ZMod.card]
  simp only [sub_eq_zero]
  split
  · rw [inv_mul_cancel_left₀ (by simp [NeZero.ne d])]
  · simp

theorem QSeries.compress (h : QSeries w f a) (hw : w ≠ 0)
    {R : ℍ → ℍ} (hR : ∀ z, (R z : ℂ) = z / d) :
    QSeries w (fun z => Modular.slice w (0 : ZMod d) f (R z)) (fun n => a (d*n)) := by
  intro z
  have hz : qParam w z = qParam w (R z) ^ d := by
    rw [hR,qParam,qParam,← Complex.exp_nat_mul, ← mul_div_assoc, mul_left_comm (d:ℂ),
      mul_div_cancel₀ _ (by simp [NeZero.ne d])]
  rw [hz]
  refine (QSeries.dilate_hasSum_iff (a := fun n => a (d*n)) (NeZero.pos _)).mp
    ((h.slice hw 0 (R z)).congr_fun fun n => ?_)
  simp only [ZMod.natCast_eq_zero_iff]
  split
  · rw [Nat.mul_div_cancel' ‹d ∣ n›]
  · rfl

namespace PolyGrowth

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound (Poly)

theorem power (h : PolyGrowth a) :
    ∃ k : ℕ, ∀ n, ‖a n‖ ≤ (2 + n : ℝ)^k := by
  obtain ⟨P,h⟩ := h
  obtain ⟨k,hk⟩ := P.power
  simp only [abs_norm, Nat.abs_cast] at h
  exact ⟨k,fun n => (h n).trans (hk _ (by positivity))⟩

theorem of_isBigO {k : ℕ} (h : a =O[atTop] (fun n => (n : ℝ)^k)) :
    PolyGrowth a := by
  obtain ⟨C,hC⟩ := Asymptotics.isBigO_iff.mp h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC
  obtain ⟨M,hM⟩ := Finite.exists_le (fun n : Fin N => ‖a n‖)
  refine ((Poly.const _ |M|).add ((Poly.const _ |C|).mul ((Poly.refl _).pow k))).of_le'
    (fun n => ?_)
  rw [abs_norm]
  rcases lt_or_ge n N with hn|hn
  · exact (hM ⟨n,hn⟩).trans ((le_abs_self M).trans (le_add_of_nonneg_right (by positivity)))
  · refine (hN _ hn).trans (le_add_of_nonneg_of_le (abs_nonneg _) ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)

open Real

private theorem exp_aux {y : ℝ} (hy : 0 < y) (n k : ℕ) :
    (2+n : ℝ)^k * exp (-n*y) ≤
      (exp 2 * (k+2).factorial * (1+y⁻¹)^(k+2)) * (1 / (2+n : ℝ)^2) := by
  have hh : (2+n : ℝ) ≤ (2+n*y) * (1+y⁻¹) := by
    rw [mul_add,mul_one,add_mul, mul_assoc, mul_inv_cancel₀ hy.ne', mul_one]
    linarith [show 0 ≤ (n*y : ℝ) by positivity, inv_pos.mpr hy]
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity),
    mul_right_comm _ (exp _), ← pow_add, neg_mul, exp_neg,
    ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have h := pow_div_factorial_le_exp (2+n*y) (by positivity) (k+2)
  rw [div_le_iff₀ (by positivity), exp_add] at h
  calc
    _ ≤ ((2+n*y) * (1+y⁻¹))^(k+2) := by gcongr
    _ ≤ (exp 2 * exp (n*y) * (k+2).factorial) * (1+y⁻¹)^(k+2) := by
      rw [mul_pow]
      gcongr
    _ = _ := by ring

theorem qsum_spec (ha : PolyGrowth a) (hw : 0 < w) :
    QSeries w (qsum w a) a ∧ Controlled (qsum w a) := by
  obtain ⟨k,hk⟩ := ha.power
  let Y (z : ℍ) := 2*π*z.im/w
  let r (n : ℕ) := 1 / (2+n : ℝ)^2
  let B (z : ℍ) := exp 2 * (k+2).factorial * (1 + (Y z)⁻¹)^(k+2)
  have hr : Summable r := by
    simpa [r, add_comm] using (summable_nat_add_iff 2).mpr
      (summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have h (z : ℍ) (n) : ‖a n * qParam w z ^ n‖ ≤ B z * r n := by
    have hy : 0 < Y z := by unfold Y; have := z.im_pos; positivity
    rw [norm_mul,norm_pow,Function.Periodic.norm_qParam, ← exp_nat_mul,
      show (n:ℝ)*(-2*π*(z:ℂ).im/w) = -n*Y z by unfold Y; rw [coe_im]; ring]
    exact (mul_le_mul_of_nonneg_right (hk n) (exp_pos _).le).trans (exp_aux hy n k)
  have hs : QSeries w (qsum w a) a :=
    fun z => ((hr.mul_left (B z)).of_norm_bounded (h z)).hasSum
  refine ⟨hs,hs.holo hw,?_⟩
  have hi : Poly radius (fun z => z.im⁻¹) := by
    refine (Poly.refl _).of_le' fun z => ?_
    rw [abs_of_pos (inv_pos.mpr z.im_pos)]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have hy : Poly radius (fun z => (Y z)⁻¹) := by
    simp only [Y,div_eq_mul_inv,mul_inv]
    exact (((Poly.const _ _).mul (Poly.const _ _)).mul hi).mul (Poly.const _ _)
  have hB : Poly radius B :=
    (Poly.const _ _).mul (((Poly.const _ _).add hy).pow _)
  refine (hB.mul (Poly.const _ (∑' n, r n))).of_le' (fun z => ?_)
  rw [abs_norm]
  exact tsum_of_norm_bounded (hr.hasSum.mul_left (B z)) (h z)

theorem qseries (ha : PolyGrowth a) (hw : 0 < w) :
    QSeries w (qsum w a) a := (ha.qsum_spec hw).1

end PolyGrowth

theorem QSeries.controlled (h : QSeries w f a) (hw : 0 < w) (ha : PolyGrowth a) :
    Controlled f := by
  rw [h.ext (ha.qseries hw)]
  exact (ha.qsum_spec hw).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
