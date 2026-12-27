module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Ell

/-!
# Analytic Tate sums

Analyticity of a two-variable sum is particularly convenient via
Banach-algebra operations on bounded sequences.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Tate

open Topology Filter
open BoundedContinuousFunction

variable {q s : ℂ}

def core (q s : ℂ) := ∑' n : ℕ, q^n / (1 - q^n * s)^2

def OK (q s : ℂ) := ‖q‖ < 1 ∧ ∀ n : ℕ, q^n * s ≠ 1

private abbrev B := ℕ →ᵇ ℂ

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private def gen (f : ℕ → E) (q : ℂ) := ∑' n : ℕ, q^n • f n

omit [CompleteSpace E] in
private lemma le {f : ℕ → E} (hf : ∀ n, ‖f n‖ ≤ 1) (q : ℂ) (n) :
    ‖q^n • f n‖ ≤ ‖q‖^n := by
  rw [norm_smul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) (hf n)

private lemma sum {f : ℕ → E} (hf : ∀ n, ‖f n‖ ≤ 1) (hq : ‖q‖ < 1) :
    HasSum (fun n ↦ q^n • f n) (gen f q) :=
  ((summable_geometric_of_lt_one (norm_nonneg q) hq).of_norm_bounded (le hf q)).hasSum

private lemma an {f : ℕ → E} (hf : ∀ n, ‖f n‖ ≤ 1) (hq : ‖q‖ < 1) :
    AnalyticAt ℂ (gen f) q := by
  obtain ⟨r,a,b⟩ := exists_between hq
  have o : IsOpen {z : ℂ | ‖z‖ < r} := isOpen_lt continuous_norm continuous_const
  refine (Complex.differentiableOn_tsum_of_summable_norm (F := fun n z ↦ z^n • f n)
    (summable_geometric_of_lt_one ((norm_nonneg _).trans a.le) b) (fun _ ↦ by fun_prop) o
    (fun n z h ↦ (le hf z n).trans (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt h) n))).analyticAt
    (o.mem_nhds a)

end

private def ev (n : ℕ) : B →L[ℂ] ℂ := evalCLM ℂ n
private lemma ev_le (n) : ‖ev n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]
    exact norm_coe_le_norm f n

private lemma sum_eval (hq : ‖q‖ < 1) (f : B) :
    HasSum (fun n ↦ q^n * f n) (gen ev q f) := by
  have h := (ContinuousLinearMap.apply ℂ ℂ f).hasSum (sum (f := ev) ev_le hq)
  refine h.congr_fun ?_
  intro n
  simp [ev]

private def e (n : ℕ) : B :=
  ofNormedAddCommGroupDiscrete (fun m ↦ if n = m then 1 else 0) 1
    (fun _ ↦ by split <;> simp)

private lemma e_le (n) : ‖e n‖ ≤ 1 :=
  (norm_le zero_le_one).mpr fun m ↦ by
    change ‖if n = m then (1:ℂ) else 0‖ ≤ 1
    split <;> simp

private lemma g (hq : ‖q‖ < 1) (n) : gen e q n = q^n := by
  calc
    _ = ∑' m, ev n (q^m • e m) := ((ev n).hasSum (sum e_le hq)).tsum_eq.symm
    _ = _ := by
      change ∑' m, q^m * (if m = n then (1:ℂ) else 0) = _
      simp

private def d (p : ℂ × ℂ) : B := 1 - p.2 • gen e p.1

private lemma d_eq (hq : ‖q‖ < 1) (s n) : d (q,s) n = 1 - q^n*s := by
  change 1 - s * gen e q n = _
  rw [g hq,mul_comm]

private lemma ad (hq : ‖q‖ < 1) (s) : AnalyticAt ℂ d (q,s) :=
  analyticAt_const.sub (analyticAt_snd.smul ((an e_le hq).comp (f := Prod.fst) (x := (q,s)) analyticAt_fst))

/-- Bounded sequence of denominators' inverses; even when one denominator vanishes. -/
private lemma iv (hq : ‖q‖ < 1) (s) :
    ∃ f : B, ∀ n, f n = (1 - q^n*s)⁻¹ := by
  have t : Tendsto (fun n : ℕ ↦ (1 - q^n*s)⁻¹) cofinite (𝓝 (1 - 0*s)⁻¹) := by
    rw [Nat.cofinite_eq_atTop]
    exact (tendsto_const_nhds.sub
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const s)).inv₀ (by simp)
  obtain ⟨b,hb⟩ := t.norm.bddAbove_range_of_cofinite
  exact ⟨ofNormedAddCommGroupDiscrete _ b (fun n ↦ hb (Set.mem_range_self n)),fun _ ↦ rfl⟩

private lemma unit_d (h : OK q s) : IsUnit (d (q,s)) := by
  obtain ⟨f,hf⟩ := iv h.1 s
  refine isUnit_iff_exists_inv.mpr ⟨f,?_⟩
  ext n : 1
  change d (q,s) n * f n = 1
  rw [d_eq h.1,hf,mul_inv_cancel₀ (sub_ne_zero.mpr (h.2 n).symm)]

private lemma identity (hq : ‖q‖ < 1) (f : B)
    (hf : ∀ n, f n = (1 - q^n*s)⁻¹) :
    HasSum (fun n : ℕ ↦ q^n / (1 - q^n*s)^2) (gen ev q (f*f)) := by
  refine (sum_eval hq (f*f)).congr_fun ?_
  intro n
  change _ = q^n * (f n * f n)
  rw [hf,← pow_two,inv_pow,div_eq_mul_inv]

private lemma iv_eq (hq : ‖q‖ < 1) (h : IsUnit (d (q,s))) (n) :
    Ring.inverse (d (q,s)) n = (1 - q^n*s)⁻¹ := by
  apply Eq.symm
  apply inv_eq_of_mul_eq_one_left
  rw [← d_eq hq]
  exact congrArg (fun f : B ↦ f n) (Ring.inverse_mul_cancel _ h)

lemma analytic_core (h : OK q s) :
    AnalyticAt ℂ (Function.uncurry core) (q,s) := by
  have i : AnalyticAt ℂ Ring.inverse (d (q,s)) := analyticAt_inverse (unit_d h).unit
  have j := i.comp (ad h.1 s)
  have g := (an (f := ev) ev_le h.1).comp (x := (q,s)) (f := Prod.fst) analyticAt_fst
  have k := ((ContinuousLinearMap.id ℂ (B →L[ℂ] ℂ)).analyticAt_bilinear _).comp
    (g.prod (j.mul j))
  refine k.congr ?_
  filter_upwards [(ad h.1 s).continuousAt (Units.isOpen.mem_nhds (unit_d h)),
    (continuous_fst.norm.tendsto (q,s)).eventually (gt_mem_nhds h.1)]
    with p hp e
  exact (identity e _ (iv_eq e hp)).tsum_eq.symm

lemma open_ok (h : OK q s) : ∀ᶠ p in 𝓝 (q,s), OK p.1 p.2 := by
  filter_upwards [(ad h.1 s).continuousAt (Units.isOpen.mem_nhds (unit_d h)),
    (continuous_fst.norm.tendsto (q,s)).eventually (gt_mem_nhds h.1)]
    with p hp w
  refine ⟨w,fun n h ↦ ?_⟩
  have i : Ring.inverse (d p) n * d (p.1,p.2) n = 1 :=
    congrArg (fun f : B ↦ f n) (Ring.inverse_mul_cancel _ hp)
  rw [d_eq w,h] at i
  simp at i

lemma OK.next (h : OK q s) : OK q (q*s) :=
  ⟨h.1,fun n ↦ by simpa [pow_succ,mul_assoc] using h.2 (n+1)⟩

lemma OK.ne (h : OK q s) : 1 - s ≠ 0 :=
  sub_ne_zero.mpr (by simpa using (h.2 0).symm)

lemma core_step (hq : ‖q‖ < 1) (s) :
    core q s = 1/(1-s)^2 + q * core q (q*s) := by
  obtain ⟨f,hf⟩ := iv hq s
  rw [core,(identity hq f hf).summable.tsum_eq_zero_add,core,← tsum_mul_left,pow_zero,one_mul]
  congr 1
  exact tsum_congr fun n ↦ by rw [pow_succ,mul_assoc]; ring


def tail : Bool → ℂ → ℂ → ℂ
  | false => core
  | true => fun q s ↦ fderiv ℂ (fun p ↦ p.2 * core p.1 p.2) (q,s) (0,1)

def phi (i : Bool) (q s : ℂ) := s * tail i q s

lemma analytic_tail (i : Bool) (h : OK q s) :
    AnalyticAt ℂ (Function.uncurry (tail i)) (q,s) := by
  cases i
  · exact analytic_core h
  · exact ((ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)).analyticAt _).comp
      ((analyticAt_snd.mul (analytic_core h)).fderiv)

lemma analytic_phi {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {f g : E → ℂ} (i : Bool)
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (h : OK (f x) (g x)) :
    AnalyticAt ℂ (fun z ↦ phi i (f z) (g z)) x :=
  hg.mul ((analytic_tail i h).comp (f := fun z ↦ (f z,g z)) (hf.prod hg))

lemma phi_step (hq : ‖q‖ < 1) (s) :
    phi false q s = s/(1-s)^2 + phi false q (q*s) := by
  simp only [phi,tail]
  rw [core_step hq s]; ring

lemma deriv_phi (h : OK q s) :
    HasDerivAt (phi false q) (tail true q s) s :=
  (analyticAt_snd.mul (analytic_core h)).differentiableAt.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s q).prodMk (hasDerivAt_id' s))

def head : Bool → ℂ → ℂ
  | false,s => 1/(1-s)^2
  | true,s => (1+s)/(1-s)^3

lemma tail_step (i) (h : OK q s) :
    tail i q s = head i s + q * tail i q (q*s) := by
  cases i
  · exact core_step h.1 s
  · have d : HasDerivAt (fun s ↦ s/(1-s)^2) (head true s) s := by
      convert! (hasDerivAt_id' s).div (((hasDerivAt_id' s).const_sub 1).pow 2)
        (pow_ne_zero _ h.ne) using 1
      norm_num [head]; field_simp [h.ne]; ring
    rw [mul_comm]
    refine (deriv_phi h).unique ?_
    have l : HasDerivAt (q * ·) q s := by simpa using (hasDerivAt_id' s).const_mul q
    exact (d.add ((deriv_phi h.next).comp s l)).congr_of_eventuallyEq
      (Eventually.of_forall (phi_step h.1))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Tate
