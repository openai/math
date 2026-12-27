module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.FiniteGrowth.Moment
public import Mathlib.Analysis.Complex.LocallyUniformLimit


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

open BSDSpec.Track
namespace FiniteGrowth

variable {P : ℂ → ℝ} (h : FiniteGrowth P)
variable {x z w : ℂ} {k n : ℕ} {R : ℝ}

/-- Exponents for the growth bound proved directly. -/
def Exponent (P : ℂ → ℝ) (k : ℕ) (q : ℝ) : Prop :=
  (k = 2 ∧ q = 2) ∨ (k < q ∧ q ≤ k+1 ∧ Summable (invWeight P q))

/-- Multiplicities. For k = 2 we require control of the
truncated inverse-square sum, via a pairing condition. -/
structure Weights (P : ℂ → ℝ) (k n : ℕ) (p m : ℂ → ℕ) : Prop where
  left (w : ℂ) : p w ≤ n * |residue P w|
  right (w : ℂ) : m w ≤ n * |residue P w|
  paired : k = 2 → ∃ c : ℝ, ∀ w, (m w - p w : ℝ) = c * residue P w

def twin (k p m : ℕ) (z : ℂ) := primary k z ^ m * primary k (-Complex.I*z) ^ p

def crop (h : FiniteGrowth P) (k : ℕ) (p m : ℂ → ℕ) (X : ℝ) (z : ℂ) : ℂ :=
  ∏ w ∈ h.atoms X, twin k (p w) (m w) (z/w)

lemma crop_zero (k p m X) : h.crop k p m X 0 = 1 := by simp [crop,twin,primary_zero]

private def twinTerm (k p m : ℕ) (z : ℂ) :=
  m * tailTerm k z + p * tailTerm k (-Complex.I*z)

private lemma twin_small {p m : ℕ} {a : ℝ} (hp : p ≤ a) (hm : m ≤ a)
    (k : ℕ) (hz : ‖z‖ ≤ 1/2) :
    twin k p m z = Complex.exp (twinTerm k p m z) ∧
      ‖twinTerm k p m z‖ ≤ 4*a*‖z‖^(k+1) := by
  have ha := (Nat.cast_nonneg _).trans hp
  have hz' : ‖-Complex.I*z‖ ≤ 1/2 := by simpa using hz
  constructor
  · rw [twin, twinTerm, Complex.exp_add, Complex.exp_nat_mul,
      Complex.exp_nat_mul, exp_tailTerm k (by rintro rfl; norm_num at hz),
      exp_tailTerm k (by intro e; rw [e] at hz'; norm_num at hz')]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  refine (add_le_add (mul_le_mul hm (small k hz) (norm_nonneg _) ha)
    (mul_le_mul hp (small k hz') (norm_nonneg _) ha)).trans ?_
  rw [norm_mul,norm_neg,Complex.norm_I]; exact le_of_eq (by ring)

lemma analytic_tailTerm (k : ℕ) (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (tailTerm k) z := by
  have h : 1-z ∈ Complex.slitPlane := Or.inl (by
    rw [Complex.sub_re,Complex.one_re]
    linarith [Complex.re_le_norm z])
  exact ((analyticAt_const.sub analyticAt_id).clog h).add (analytic_correction k z)

variable {p m : ℂ → ℕ} {q X Y : ℝ}

private lemma small_ratio (hz : ‖z‖ ≤ X/2) (hw : X < ‖w‖) :
    ‖z/w‖ ≤ 1/2 := by
  rw [norm_div,div_le_iff₀ (by linarith [norm_nonneg z])]
  linarith

private lemma single_far (g : Weights P k n p m) (hz : ‖z‖ ≤ X/2) (hw : X < ‖w‖) :
    twin k (p w) (m w) (z/w) = Complex.exp (twinTerm k (p w) (m w) (z/w)) ∧
    ‖twinTerm k (p w) (m w) (z/w)‖ ≤ invWeight P (k+1) w * (4*n*X^(k+1)) := by
  obtain ⟨e,b⟩ := twin_small (g.left w) (g.right w) k (small_ratio hz hw)
  refine ⟨e,b.trans ?_⟩
  rw [norm_div,div_pow,invWeight,← Nat.cast_add_one,rpow_natCast]
  calc
    _ ≤ 4*(n*|residue P w|) * (X^(k+1) / ‖w‖^(k+1)) := by
      gcongr; linarith [norm_nonneg z]
    _ = _ := by ring

private lemma crop_far (g : Weights P k n p m) (hY : X ≤ Y) (hz : ‖z‖ ≤ X/2) :
    h.crop k p m Y z = Complex.exp (∑ w ∈ h.atoms Y \ h.atoms X,
      twinTerm k (p w) (m w) (z/w)) * h.crop k p m X z := by
  rw [Complex.exp_sum,crop,← Finset.prod_sdiff (h.atoms_mono hY)]
  exact congrArg (· * _) (Finset.prod_congr rfl fun w hw =>
    (single_far g hz (h.annulus hw)).1)

private lemma local_limit (g : Weights P k n p m)
    (hs : Summable (invWeight P (k+1))) (hX : 0 ≤ X) :
    ∃ f, DifferentiableOn ℂ f (ball 0 (X/2)) ∧ ∀ z ∈ ball 0 (X/2),
      Tendsto (fun Y => h.crop k p m Y z) atTop (𝓝 (f z)) := by
  let a w z := if X < ‖w‖ then twinTerm k (p w) (m w) (z/w) else (0:ℂ)
  have da (w) : DifferentiableOn ℂ (a w) (ball 0 (X/2)) := by
    dsimp [a]; split
    next hw =>
      intro z hz
      have h₁ : ‖z/w‖ < 1 :=
        (small_ratio (mem_ball_zero_iff.mp hz).le hw).trans_lt (by norm_num)
      have h₂ : ‖-Complex.I*(z/w)‖ < 1 := by simpa using h₁
      have d : DifferentiableAt ℂ (fun z => z/w) z := by fun_prop
      exact ((((analytic_tailTerm k h₁).differentiableAt.comp z d).const_mul _).add
        (((analytic_tailTerm k h₂).differentiableAt.comp z
          (d.const_mul (-Complex.I))).const_mul _)).differentiableWithinAt
    exact differentiableOn_const _
  have bound (w) (z) (hz : z ∈ ball 0 (X/2)) :
      ‖a w z‖ ≤ invWeight P (k+1) w * (4*n*X^(k+1)) := by
    dsimp [a]; split
    next hw => exact (single_far g (mem_ball_zero_iff.mp hz).le hw).2
    rw [norm_zero]
    exact mul_nonneg (invWeight_nonneg ..) (by positivity)
  refine ⟨fun z => Complex.exp (∑' w, a w z) * h.crop k p m X z,
    ((Complex.differentiableOn_tsum_of_summable_norm
      (hs.mul_right _) da isOpen_ball bound).cexp).mul ?_, ?_⟩
  · unfold crop twin primary correction
    fun_prop
  intro z hz
  have ha : Summable (fun w => a w z) :=
    (hs.mul_right _).of_norm_bounded (fun w => bound w z hz)
  have null (w) (hw : residue P w = 0) : a w z = 0 := by
    have := bound w z hz
    simpa [invWeight,hw] using this
  refine ((h.radial_tsum ha null).cexp.mul_const _).congr' ?_
  filter_upwards [eventually_ge_atTop X] with Y hY
  rw [h.crop_far g hY (mem_ball_zero_iff.mp hz).le]
  have e : (h.atoms Y).filter (fun w => X < ‖w‖) = h.atoms Y \ h.atoms X := by
    ext w
    rw [Finset.mem_filter, Finset.mem_sdiff, h.mem_atoms,h.mem_atoms,← not_le]
    tauto
  simp only [a,← Finset.sum_filter,e]

private lemma fac_bound (w : ℂ) : ‖primary 2 w‖ ≤ exp (2*‖w‖ + (w^2/2).re) := by
  rw [primary,correction_two,norm_mul,Complex.norm_exp,Complex.add_re,
    two_mul, add_assoc, exp_add ‖w‖]
  gcongr
  · refine (norm_sub_le ..).trans ?_
    rw [norm_one, add_comm]
    exact add_one_le_exp _
  · exact Complex.re_le_norm _

private lemma twin_bound {p k : ℕ} {a : ℝ} (hp : ↑p ≤ a) (hk : ↑k ≤ a) (w : ℂ) :
    ‖twin 2 p k w‖ ≤ exp (4*a*‖w‖ + (k-p : ℝ)*(w^2/2).re) := by
  rw [twin, norm_mul,norm_pow,norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (fac_bound w) k)
    (pow_le_pow_left₀ (norm_nonneg _) (fac_bound _) p) (by positivity)
    (by positivity)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← exp_add, Real.exp_le_exp,
    norm_mul,norm_neg,Complex.norm_I, one_mul,
    show (-Complex.I*w)^2/2 = -(w^2/2) by rw [mul_pow,neg_sq,Complex.I_sq]; ring, Complex.neg_re]
  nlinarith [mul_le_mul_of_nonneg_right (add_le_add hk hp) (norm_nonneg w)]

private lemma norm_crop (L : ℂ → ℝ) {D : ℝ}
    (one : ∀ w, ‖twin k (p w) (m w) (z/w)‖ ≤ exp (L w))
    (all : (∑ w ∈ h.atoms X, L w) ≤ D) :
    ‖h.crop k p m X z‖ ≤ exp D := by
  rw [crop,norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun w _ => one w)).trans ?_
  rwa [← exp_sum, exp_le_exp]

private lemma near (g : Weights P 2 n p m) :
    ∃ D ≥ 0, ∀ X : ℝ, 1 ≤ X → ∀ z, ‖z‖ ≤ X → ‖h.crop 2 p m X z‖ ≤ exp (D*X^2) := by
  obtain ⟨A,a,hA⟩ := h.trunc_first
  obtain ⟨K,kp,hK⟩ := h.signed_bound
  obtain ⟨c,diff⟩ := g.paired rfl
  refine ⟨4*n*A + K*|c|/2, by positivity, fun X hX z hz => ?_⟩
  refine h.norm_crop (fun w =>
    (|residue P w| / ‖w‖) * (4*n*‖z‖) +
      (((residue P w : ℂ)/w^2) * (c*z^2/2)).re) ?_ ?_
  · intro w
    have b := twin_bound (g.left w) (g.right w) (z/w)
    rw [diff, norm_div] at b
    have e (r : ℝ) :
        (((r:ℂ)/w^2) * (c*z^2/2)).re = c*r*((z/w)^2/2).re := by
      rw [← Complex.re_ofReal_mul]
      congr 1; push_cast; ring
    rw [e]
    convert b using 3
    ring
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.re_sum,
      ← Finset.sum_mul, add_mul]
    apply add_le_add
    · refine (mul_le_mul (hA X hX) (show 4*n*‖z‖ ≤ 4*n*X by gcongr)
        (by positivity) (by positivity)).trans ?_
      exact le_of_eq (by ring)
    · refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul,norm_div,norm_mul,norm_pow,Complex.norm_real,
        Real.norm_eq_abs,Complex.norm_ofNat]
      refine le_trans (b := K*(|c| * X^2/2)) ?_ (by apply le_of_eq; ring)
      gcongr
      exact hK X hX

private lemma bound_two (g : Weights P 2 n p m) :
    ∃ A ≥ 0, ∀ X : ℝ, 1 ≤ X → ∀ z, ‖z‖ ≤ X/2 →
      ∀ Y, X ≤ Y → ‖h.crop 2 p m Y z‖ ≤ exp (A*X^2) := by
  obtain ⟨C,hc,hC⟩ := h.trunc_tail (by norm_num) h.slope_two
    (show (2:ℝ) < ↑(2:ℕ)+1 by norm_num)
  obtain ⟨D,hd,hD⟩ := h.near g
  refine ⟨4*n*C+D, by positivity, fun X hX z hz Y hY => ?_⟩
  rw [h.crop_far g hY hz, norm_mul, Complex.norm_exp, add_mul, exp_add]
  refine mul_le_mul (exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_))
    (hD X hX z (by linarith)) (by positivity) (by positivity)
  refine ((norm_sum_le ..).trans (Finset.sum_le_sum fun w hw =>
    (single_far g hz (h.annulus hw)).2)).trans ?_
  rw [← Finset.sum_mul, Finset.sum_sdiff_eq_sub (h.atoms_mono hY)]
  refine (mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr (hC X hX Y)) (by positivity)).trans ?_
  rw [show (2:ℝ)-(↑(2:ℕ)+1)=-1 by norm_num, rpow_neg_one]
  apply le_of_eq; field_simp
  ring

private lemma bound_above (g : Weights P k n p m)
    (hl : k < q) (hu : q ≤ k+1) (hs : Summable (invWeight P q)) :
    ∃ A ≥ 0, ∀ z X, ‖h.crop k p m X z‖ ≤ exp (A * ‖z‖^q) := by
  obtain ⟨C,hc,hC⟩ := primary_bound hl hu
  have hnn : 0 ≤ ∑' w, invWeight P q w := tsum_nonneg (invWeight_nonneg P q)
  refine ⟨(∑' w, invWeight P q w)*(2*n*C), by positivity, fun z X => ?_⟩
  refine h.norm_crop (fun w => invWeight P q w * (2*n*C*‖z‖^q)) ?_ ?_
  · intro w
    rw [twin,norm_mul,norm_pow,norm_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC _) _)
      (pow_le_pow_left₀ (norm_nonneg _) (hC _) _) (by positivity) (by positivity)).trans ?_
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp,
      norm_mul,norm_neg,Complex.norm_I,one_mul,← add_mul]
    refine (mul_le_mul_of_nonneg_right (add_le_add (g.right w) (g.left w)) (by positivity)).trans ?_
    rw [norm_div,div_rpow (norm_nonneg _) (norm_nonneg _),invWeight]
    exact le_of_eq (by ring)
  · rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (hs.sum_le_tsum _
      (fun _ _ => invWeight_nonneg ..)) (by positivity)).trans ?_
    exact le_of_eq (by ring)

lemma harvest (g : Weights P k n p m) (hs : Summable (invWeight P (k+1))) :
    ∃ f, AnalyticOnNhd ℂ f univ ∧ f 0 = 1 ∧
      (∀ z, Tendsto (fun X => h.crop k p m X z) atTop (𝓝 (f z))) ∧
      ∀ q, Exponent P k q → Bound f q := by
  let f z := limUnder atTop (fun X => h.crop k p m X z)
  have loc (z : ℂ) : AnalyticAt ℂ f z ∧
      Tendsto (fun X => h.crop k p m X z) atTop (𝓝 (f z)) := by
    obtain ⟨X,hX⟩ := exists_gt (2*‖z‖)
    have hz : z ∈ ball 0 (X/2) := mem_ball_zero_iff.mpr (by linarith)
    obtain ⟨F,d,t⟩ := h.local_limit g hs (show 0 ≤ X by linarith [norm_nonneg z])
    have e : EqOn F f (ball 0 (X/2)) := fun y hy => (t y hy).limUnder_eq.symm
    exact ⟨(d.analyticOnNhd isOpen_ball z hz).congr
      (e.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)), e hz ▸ t z hz⟩
  refine ⟨f,fun z _ => (loc z).1, ?_, fun z => (loc z).2, fun r e => ?_⟩
  · apply tendsto_nhds_unique (loc 0).2
    simp [crop_zero]
  rcases e with ⟨rfl,rfl⟩|⟨hl,hu,hq⟩
  · obtain ⟨A,ha,hA⟩ := h.bound_two g
    refine ⟨A*8, fun z => le_of_tendsto (loc z).2.norm ?_⟩
    filter_upwards [eventually_ge_atTop (1+2*‖z‖)] with X hx
    refine (hA (1+2*‖z‖) (by linarith [norm_nonneg z]) z (by linarith) X hx).trans ?_
    rw [exp_le_exp,rpow_two,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1-2*‖z‖)]) ha
  · obtain ⟨A,ha,hA⟩ := h.bound_above g hl hu hq
    refine ⟨A, fun z => (le_of_tendsto (loc z).2.norm (.of_forall (hA z))).trans ?_⟩
    gcongr; linarith

end FiniteGrowth
end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
