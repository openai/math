module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.RawBase.Random

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

namespace RawBase
open Gap
variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
variable {n : ℕ}

variable (R : RawBase C)

abbrev VPort (n : ℕ) := Signed (Fin n) → ℝ

def signal (s : R.S) (u v : R.I → ℝ) (q : Fin n → ℝ) (ω : Sample R.I n) : ℝ :=
  R.M.paid s u v (fun i => Gap.row ω.1 i q) (fun i => Gap.row ω.2 i q) / √R.M.r

lemma cash_pad (s : R.S) (u v : Fin 2 → R.I → ℝ) (x : VPort n) (ω) :
    R.cash s u v (signedMap (R.pad ω) *ᵥ x) =
      ∑ d, R.signal s (u d) (v d) (getSign d x) ω := by
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [signal,Match.paid,Match.paid,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [←getSign_apply d,get_signedMap,pad_vec,ite_eq_left,ite_eq_right (by decide : (1:Fin 2) ≠ 0)]
  rw [div_eq_mul_inv, ← R.amp_sq]
  ring

lemma signal_centered (s : R.S) u v (q : Fin n → ℝ) :
    (𝔼 ω, R.signal s u v q ω) = 0 := by
  have hz (i : R.I) : (𝔼 g, Gap.row g i q) = 0 := by
    simp [Gap.row,Finset.expect_sum_comm, ← Finset.expect_mul]
  have hsq (i : R.I) : (𝔼 g, (Gap.row g i q)^2) = q ⬝ᵥ q := by simp [sq,row_two]
  simp only [signal,Match.paid, ← Finset.expect_div, Finset.expect_sum_comm]
  rw [Finset.sum_eq_zero,zero_div]
  intro i _
  rw [expect_sample]
  simp [Finset.expect_add_distrib, ← Finset.mul_expect,Finset.expect_sub_distrib,hsq, ← Finset.expect_mul,hz]

def ideal (s : R.S) (x : VPort n) (ω : Sample R.I n) : ℝ :=
  R.M.charge ω (getSign 0 x) s - R.M.charge ω (getSign 1 x) s

def beat (s : R.S) (a : Fin 2) (x : VPort n) (ω : Sample R.I n) : ℝ :=
  R.P.slope s (substitute (R.jack ω) (probe a x))

lemma cov_ideal (hne : R.M.A.Nonempty) (s : R.S) (a b : Fin 2) (x y : VPort n) :
    (𝔼 ω, R.ideal s x ω * R.ideal s y ω) = template _ (probe a x) (probe b y) := by
  simp [ideal,sub_mul,mul_sub,Finset.expect_sub_distrib,R.M.cov_charge hne,template_probe]
  ring

lemma norm_sign (x : VPort n) (hx : x ⬝ᵥ x = 1) (d) :
    (getSign d x ⬝ᵥ getSign d x)^2 ≤ 1 := by
  let m d := getSign d x ⬝ᵥ getSign d x
  have hm d : 0 ≤ m d := by
    simpa [m] using dotProduct_star_self_nonneg (getSign d x)
  have e : ∑ e : Fin 2, m e = 1 := by
    simpa only [m,getSign_apply,dotProduct,Fintype.sum_prod_type] using hx
  have le : m d ≤ 1 := e ▸ Finset.single_le_sum (fun i _ => hm i) (Finset.mem_univ d)
  change m d ^ 2 ≤ 1
  nlinarith [hm d]

lemma ideal_bd (hne : R.M.A.Nonempty) (s : R.S) (x : VPort n) (hx : x ⬝ᵥ x = 1) :
    (𝔼 ω, (R.ideal s x ω)^2) ≤ 2 := by
  simp_rw [sq,R.cov_ideal hne _ 0 0,template_probe]
  linarith [norm_sign x hx 0,norm_sign x hx 1,
    sq_nonneg (getSign 0 x ⬝ᵥ getSign 1 x),sq_nonneg (getSign 1 x ⬝ᵥ getSign 0 x)]

namespace Calibrated
variable {R} {ε : ℝ} (h : R.Calibrated ε) {s : R.S} (hs : 0 < len C (R.X s))
include h hs

lemma beat_centered (x : VPort n) :
    (𝔼 ω, R.beat s 0 x ω) = 0 := by
  obtain ⟨u,v,-,-,e⟩ := h.A s hs
  simp [beat,jack,← mulVec_mulVec,e,cash_pad,Finset.expect_add_distrib,signal_centered]

lemma beat_ideal (x : VPort n) (ω) : R.beat s 1 x ω = R.ideal s x ω := by
  rw [beat,substitute_probe,jack,← mulVec_mulVec,h.B s hs,cash_pad,Fin.sum_univ_two]
  simp [signal,ideal,Match.charge,Match.paid]
  ring

lemma beat_plus (x : Fin n → ℝ) (ω) :
    R.beat s 1 (atSign 0 x) ω = R.M.charge ω x s := by
  simp [h.beat_ideal hs,ideal,Match.charge,Gap.row]

lemma beat_minus (x : Fin n → ℝ) (ω) :
    R.beat s 1 (atSign 1 x) ω = -R.M.charge ω x s := by
  simp [h.beat_ideal hs,ideal,Match.charge,Gap.row]

lemma noise (hne : R.M.A.Nonempty) (a : Fin 2) (x : VPort n) (hx : x ⬝ᵥ x = 1) :
    (𝔼 ω, (R.beat s a x ω - R.ideal s x ω)^2) ≤ 84 * ε^2 := by
  rcases show a = 1 ∨ a = 0 by omega with rfl|rfl
  · simp [h.beat_ideal hs]; positivity
  obtain ⟨u,v,hu,hv,e⟩ := h.A s hs
  let f d ω := R.signal s (u d) (v d) (getSign d x) ω -
    (if d = 0 then 1 else -1)*R.M.charge ω (getSign d x) s
  have hf d : (𝔼 ω, (f d ω)^2) ≤ 21 * ε^2 := by
    apply (R.M.paid_charge_sq s hne _ _ _ _ _ (hu d) (hv d)).trans
    exact mul_le_of_le_one_right (by positivity) (norm_sign x hx d)
  have bd ω : (R.beat s 0 x ω - R.ideal s x ω)^2 ≤ 2 * ((f 0 ω)^2 + (f 1 ω)^2) := by
    have eq : R.beat s 0 x ω - R.ideal s x ω = f 0 ω + f 1 ω := by
      simp [f,beat,jack,← mulVec_mulVec,e,cash_pad,ideal]; ring
    rw [eq]; linear_combination sq_nonneg (f 0 ω - f 1 ω)
  refine (Finset.expect_le_expect (fun ω _ => bd ω)).trans ?_
  rw [←Finset.mul_expect,Finset.expect_add_distrib]
  linarith [hf 0,hf 1]

end Calibrated

private lemma noisy_cov {Ω : Type} [Fintype Ω] (a b x y : Ω → ℝ)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hx : (𝔼 i, (x i)^2) ≤ 2) (hy : (𝔼 i, (y i)^2) ≤ 2)
    (ha : (𝔼 i, (a i - x i)^2) ≤ 84*ε^2) (hb : (𝔼 i, (b i - y i)^2) ≤ 84*ε^2) :
    |(𝔼 i, a i * b i) - (𝔼 i, x i * y i)| ≤ 170*ε := by
  let r i := ε^2*((x i)^2+(y i)^2) + 2*((a i-x i)^2+(b i-y i)^2)
  have hr i : |2*ε*(a i*b i - x i*y i)| ≤ r i := by
    unfold r
    set u := a i-x i; set v := b i-y i
    rw [show a i = u+x i by simp [u], show b i = v+y i by simp [v]]
    rw [abs_le]
    constructor
    · linear_combination sq_nonneg (ε*x i + v) + sq_nonneg (ε*y i + u) +
        ε * sq_nonneg (u+v) + (u^2+v^2)*he'
    · linear_combination sq_nonneg (ε*x i - v) + sq_nonneg (ε*y i - u) +
        ε * sq_nonneg (u-v) + (u^2+v^2)*he'
  have bd : (𝔼 i, r i) ≤ 340 * ε^2 := by
    simp only [r,Finset.expect_add_distrib,← Finset.mul_expect]
    linear_combination ε^2*hx + ε^2*hy + 2*ha + 2*hb
  have lo := Finset.expect_le_expect (s:=Finset.univ) (fun i _ => (abs_le.mp (hr i)).1)
  have hi := Finset.expect_le_expect (s:=Finset.univ) (fun i _ => (abs_le.mp (hr i)).2)
  rw [Finset.expect_neg_distrib] at lo
  rw [←Finset.mul_expect,Finset.expect_sub_distrib] at lo hi
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ he <;> linarith

variable {R}

lemma Calibrated.cov_beat {ε : ℝ} (h : R.Calibrated ε) (he : 0 < ε) (he' : ε ≤ 1)
    (hne : R.M.A.Nonempty) {s} (hs : 0 < len C (R.X s)) (a b)
    (x y : VPort n) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    |(𝔼 ω, R.beat s a x ω * R.beat s b y ω) - template _ (probe a x) (probe b y)| ≤
      170 * ε := by
  rw [← R.cov_ideal hne s]
  exact noisy_cov _ _ _ _ he he' (R.ideal_bd hne s x hx) (R.ideal_bd hne s y hy)
    (h.noise hs hne a x hx) (h.noise hs hne b y hy)

end RawBase
end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
