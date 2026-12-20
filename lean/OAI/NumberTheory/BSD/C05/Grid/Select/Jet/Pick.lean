module

public import OAI.NumberTheory.BSD.C05.Grid.Select.Compare
public import OAI.NumberTheory.BSD.C05.Grid.Select.Jet.Mean
public import OAI.NumberTheory.BSD.C05.Grid.Probe.Score
import OAI.NumberTheory.RankCircuits.Cash.Field

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Topology
open scoped Matrix
namespace OAI.NumberTheory.BSD.C05.Select


/-- Parameters. -/
structure Tune where
  L : ℝ
  big : 8 ≤ L
  T : ℚ
  t : ℝ
  pos : 0 < t
  prod : t * L = 1
  high : 1 ≤ T
  high_spec : (T : ℝ) = L^2

namespace Tune
open Jet

variable (p : Tune)

lemma L_pos : 0 < p.L := by cash only [p.big]
lemma small : p.t ≤ 1 := by cash only [p.big, p.prod]

def eps : ℝ := p.t ^ 3
def H : ℝ := (p.T : ℝ) ^ 2

lemma eps_pos : 0 < p.eps := pow_pos p.pos _
lemma H_pos : 0 < p.H := by rw [H, p.high_spec]; have := p.L_pos; positivity

def z (g : Pair) : Pair := p.t • g
def X (g : Pair) : Pair := base + p.z g

lemma eff (g) : p.L • p.X g = p.L • base + g := by
  rw [X, z, smul_add, smul_smul, mul_comm, p.prod, one_smul]

def Small (g) := ‖p.z g‖ ≤ 1/64

lemma norm_z (g) : ‖p.z g‖ = p.t * ‖g‖ := by rw [z, norm_smul, Real.norm_of_nonneg p.pos.le]

private lemma base_diag (b i) : 1/4 ≤ base b i i ∧ base b i i ≤ 1 := by
  cases b <;> fin_cases i <;> norm_num [base]

lemma X_diag (g b i) : p.X g b i i ≤ 1 + ‖p.z g‖ := by
  rw [X, Pi.add_apply, Herm.add_apply]
  exact add_le_add (base_diag ..).2 ((le_abs_self _).trans (coord_le ..))

lemma Small.thick {p : Tune} {g} (h : p.Small g) (b i) : 1 ≤ p.L * p.X g b i i := by
  rw [X, Pi.add_apply, Herm.add_apply]
  cash only [p.big, (coord_le (p.z g) b i i).trans h, (base_diag b i).1]

private lemma detPD (A : Probe.Mat) (ha : 0 < A 0 0)
    (hd : 0 < A 0 0 * A 1 1 - A 0 1 ^ 2) : A.PD := by
  rw [Herm.pd_iff_quad]
  intro v hv
  rw [Herm.quad_eq]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Probe.symmetric A 1 0]
  by_cases h : v 1 = 0
  · have : v 0 ≠ 0 := fun e => hv (funext fun i => by fin_cases i <;> assumption)
    cash
  have h1 : 0 < v 1 ^ 2 := by positivity
  rw [← mul_lt_mul_iff_right₀ ha]
  linear_combination sq_nonneg (A 0 0 * v 0 + A 0 1 * v 1) + v 1 ^ 2 * hd

lemma Small.box {p : Tune} {g} (h : p.Small g) (b) : Probe.OpenBox (p.X g b) := by
  have h0 := (coord_le (p.z g) b 0 0).trans h
  have h1 := (coord_le (p.z g) b 1 1).trans h
  have h2 := (coord_le (p.z g) b 0 1).trans h
  constructor <;> apply detPD <;> cases b <;> simp [X, base] <;> cash

def drift (g : Pair) := ((p.H + ‖g‖)^2 - p.H^2) / p.H^2

lemma lane_drift (g : Pair) :
    1 - p.drift g ≤
      max (p.H + g false 0 0) 0 * max (p.H + g true 0 0) 0 / p.H^2 := by
  rw [drift, sub_le_iff_le_add', ← add_div, le_div_iff₀ (pow_pos p.H_pos _)]
  cash only [p.H_pos, coord_le g false 0 0, coord_le g true 0 0]

private def w (g : Pair) := p.eps * (1 + ‖g‖ ^ 3)

private lemma eps_le (g) : p.eps ≤ p.w g := by
  cash only [p.eps_pos, norm_nonneg g] unfold [w]

private lemma norm_le (g) : ‖p.z g‖ ^ 3 ≤ p.w g := by
  rw [p.norm_z, mul_pow, w, eps]
  cash only [p.pos]

private lemma invH : (p.H)⁻¹ ≤ p.eps := by
  rw [H, p.high_spec, show (p.L ^ 2) ^ 2 = p.L ^ 4 by cash, ← inv_pow,
    show p.L⁻¹ = p.t from (inv_eq_of_mul_eq_one_left p.prod), eps]
  cash only [p.pos, p.small]

private lemma drift_le (g) : p.drift g ≤ 3 * p.w g := by
  have h := p.invH
  have h0 : 0 < p.H⁻¹ := inv_pos.mpr p.H_pos
  have h1 : p.eps ≤ 1 := pow_le_one₀ p.pos.le p.small
  have hr := norm_nonneg g
  rw [show p.drift g = 2 * p.H⁻¹ * ‖g‖ + (p.H⁻¹)^2 * ‖g‖^2 by
    have := p.H_pos; rw [drift]; field_simp; cash, w]
  have h2 : (p.H⁻¹)^2 ≤ p.eps := by cash
  have hr2 : 2 * ‖g‖ + ‖g‖^2 ≤ 3 * (1 + ‖g‖ ^ 3) := by
    rcases le_total ‖g‖ 1 with h|h <;> cash only [hr, h]
  have := p.eps_pos
  linear_combination (2*‖g‖)*h + ‖g‖^2*h2 + p.eps*hr2

private def error (g) := 100000000 * p.w g

private lemma covers (g) : 12 * ‖p.z g‖^3 + p.drift g + p.eps ≤ p.error g := by
  cash only [p.drift_le g, p.norm_le g, p.eps_pos, p.eps_le g] unfold [error]

private lemma tail {g} (h : ¬ p.Small g) :
    |jet (p.z g)| + 10 * (1 + ‖p.z g‖) + p.drift g ≤ p.error g := by
  have h' : ∀ x : ℝ, 1/64 < x →
      11 * (1+x)^2 + 10 * (1+x) ≤ 99999997 * x^3 := by
    intro x hx
    cash
  cash only [h' _ (not_le.mp h), abs_jet (p.z g), p.drift_le g, p.norm_le g] unfold [error]

def pred (g) := 1 + jet (p.z g)

/-- Lane estimates, s = normalized kernel length, v = normalized high volume. -/
structure Lane (g : Pair) (s v : ℝ) : Prop where
  s_nonneg : 0 ≤ s
  s_full : p.Small g → charge (p.X g) ≤ s
  v_full : 1 - p.drift g ≤ v

/-- Step estimates, f = relative high volume without shift. -/
structure Step (g : Pair) (s v f : ℝ) : Prop where
  s_le : s ≤ 10 * (1 + ‖p.z g‖)
  v_le : v ≤ f + p.drift g
  f_le : f ≤ 1

private lemma lane {g s v} (h : p.Lane g s v) :
    p.pred g - p.error g ≤ s + v := by
  by_cases hs : p.Small g
  · cash only [abs_charge_sub_jet _ (le_trans hs (by cash)), p.covers g,
      p.eps_pos, h.s_full hs, h.v_full] unfold [X, pred]
  cash only [p.tail hs, norm_nonneg (p.z g), h.s_nonneg, h.v_full] unfold [pred]

private lemma step {g s v f} (h : p.Step g s v f)
    (he : p.pred g + p.error g < s + v) :
    p.Small g ∧ 1 - f + p.eps < s - charge (p.X g) := by
  have hs : p.Small g := by
    by_contra bad
    cash only [he, p.tail bad, h.s_le, h.v_le, h.f_le] unfold [pred]
  refine ⟨hs, ?_⟩
  cash only [he, abs_charge_sub_jet _ (le_trans hs (by cash)), p.covers g,
    h.v_le] unfold [X, pred]

def loss (C : ℝ) := (100000000 * (1 + allowance (Fin 2) C 3)) * p.eps

def Enough (β C : ℝ) : Prop := 2 * p.loss C < 5/32 * β * p.t^2

theorem exists_enough (β C : ℝ) (hβ : 0 < β) : ∃ p : Tune, p.Enough β C := by
  let k := 100000000 * (1 + allowance (Fin 2) C 3)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 8 (2*k / (5/32 * β)))
  have h8 := (le_max_left ..).trans hn.le
  have hp : 0 < (n : ℝ) := lt_of_lt_of_le (by norm_num) h8
  refine ⟨⟨n, h8, (n : ℚ)^2, (n : ℝ)⁻¹, by positivity, inv_mul_cancel₀ hp.ne', ?_, by norm_cast⟩,
    show 2 * (k * (n : ℝ)⁻¹ ^ 3) < _ from ?_⟩
  · exact_mod_cast one_le_pow₀ (le_trans (by norm_num) h8) (n := 2)
  · change _ < 5/32 * β * (n : ℝ)⁻¹ ^ 2
    field_simp
    cash

variable {P : Bool → OpenProb} {g : ∀ b, (P b).Ω → Pair} {β C : ℝ}

private lemma avg_error (h : ExactLaw P g β C) (b) :
    Integrable (fun x => p.error (g b x)) (P b).μ ∧
    ∫ x, p.error (g b x) ∂(P b).μ ≤ p.loss C := by
  have hm := (h.allPow b).norm_pow 3
  unfold error w
  constructor
  · exact (((integrable_const _).add hm).const_mul _).const_mul _
  · rw [integral_const_mul, integral_const_mul, integral_add (integrable_const _) hm,
      show ∫ _ : (P b).Ω, (1:ℝ) ∂(P b).μ = 1 by simp]
    cash only [p.eps_pos, h.moment b 3 (by decide)] unfold [loss]

/-- Extract a step with desired gap (and desired a.e. properties `Q`). -/
theorem pick (h : ExactLaw P g β C) (hgain : p.Enough β C)
    {s v : ∀ b, (P b).Ω → ℝ} (hs : Compare P s) (hv : Compare P v)
    (hlane : ∀ x, p.Lane (g false x) (s false x) (v false x))
    (f : (P true).Ω → ℝ)
    {Q : (P true).Ω → Prop} (hq : ∀ᵐ x ∂(P true).μ, Q x)
    (hstep : ∀ x, Q x → p.Step (g true x) (s true x) (v true x) (f x)) :
    ∃ x, Q x ∧ p.Small (g true x) ∧
      1 - f x + p.eps < s true x - charge (p.X (g true x)) := by
  suffices hex : ∃ x, Q x ∧
      p.pred (g true x) + p.error (g true x) < s true x + v true x by
    obtain ⟨x, hx, he⟩ := hex
    exact ⟨x, hx, p.step (hstep x hx) he⟩
  by_contra! bad
  have hd : Disc P g p.pred (-(5/32 * β * p.t^2)) :=
    ((Disc.const 1).add (jet_price h (by cash only [p.pos,p.small]))).congr
      (fun _ => rfl) (zero_add _)
  have hc := hs.add hv
  obtain ⟨h₁, h₂⟩ := p.avg_error h false
  obtain ⟨h₃, h₄⟩ := p.avg_error h true
  have hlower := integral_mono ((hd.integrable false).sub h₁) (hc.integrable false)
    (fun x => p.lane (hlane x))
  have hupper := integral_mono_ae (hc.integrable true) ((hd.integrable true).add h₃)
    (hq.mono bad)
  have hi := hlower.trans (hc.le.trans hupper)
  rw [integral_sub' (hd.integrable false) h₁, integral_add' (hd.integrable true) h₃] at hi
  linarith only [hi, h₂, h₄, hd.eq, show 2 * p.loss C < _ from hgain]

end Tune
end OAI.NumberTheory.BSD.C05.Select
