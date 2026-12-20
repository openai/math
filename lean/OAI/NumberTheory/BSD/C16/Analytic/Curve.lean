module

public import OAI.NumberTheory.BSD.AnalyticInput
public import OAI.NumberTheory.RankCircuits.XL.Modularity
public import OAI.NumberTheory.RankCircuits.XL.Classic.Cadence
import OAI.NumberTheory.BSD.C16.Analytic.Ramp
import OAI.NumberTheory.RankCircuits.Analytic.HW.Model
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
Modular-curve data and elliptic ramp estimate.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C16.Analytic

open RankCircuits
open RankCircuits.EC (Geo)
open RankCircuits.XL.Classic RankCircuits.XL.Classic.Cadence
open UpperHalfPlane CongruenceSubgroup
open Transcendence.MixedTate.Modular (fricke)
open Complex Filter Topology
open scoped Real

/-- Choices obtained by modularity for our curve. -/
public structure CurveForm (E : Geo) (N : ℕ) [NeZero N] where
  A : Atlas
  poly (q : Nat.Primes) :
    ((E.over ℚ).baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q
  f : CuspForm (Gamma0 N) 2
  score : Score f A.tune
  w : ℂ
  sign : w = 1 ∨ w = -1
  eqn : fricke N f = -w • (f : ℍ → ℂ)

namespace CurveForm

public theorem obtain_form (hm : XL.Modularity) (E : Geo) :
    ∃ (N : ℕ) (_ : NeZero N), Nonempty (CurveForm E N) := by
  obtain ⟨A,⟨N,hn⟩,hp⟩ := hm (E.over ℚ) inferInstance
  let : NeZero N := ⟨hn.pos.ne'⟩
  obtain ⟨f,hs,he⟩ := hn.cusp
  refine ⟨N,inferInstance,?_⟩
  rcases he with he|he
  · exact ⟨A,hp,f,hs,-1,Or.inr rfl,by simpa using he⟩
  · exact ⟨A,hp,f,hs,1,Or.inl rfl,by simpa using he⟩

variable {E : Geo} {N : ℕ} [NeZero N] (F : CurveForm E N)

public theorem trace :
    ∀ᶠ p in cofinite, F.A.trace p = frobTrace E p := by
  filter_upwards [RankCircuits.HW.eventually_lp (E := E.over ℚ) E.admissible.2.2.2 1
    (by rw [one_smul]; rfl)] with p hp
  rw [show RankCircuits.HW.lp (E.over ℚ) p = F.A.poly p from F.poly p, Atlas.poly] at hp
  have h := congrArg (fun f => Polynomial.coeff f 1) hp
  simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using! h

theorem norm_w : ‖F.w‖ = 1 := by rcases F.sign with h|h <;> simp [h]

theorem w_ne : F.w ≠ 0 := norm_ne_zero_iff.mp (by rw [F.norm_w]; norm_num)

/-- As in Atlas.Strong.complete, on the chosen form. -/
theorem completion : RankCircuits.HW.IsCompletion (E.over ℚ) (plain F.f) (completed F.f) := by
  obtain ⟨hd,hf⟩ := fe F.w_ne F.eqn
  refine ⟨⟨plain_diff hd,?_⟩,hd,⟨N,NeZero.pos N,?_⟩,F.w,F.sign,hf⟩
  · intro s hs
    rw [plain_eq F.score hs]
    unfold RankCircuits.HW.localFactor
    simp_rw [F.poly]
    exact F.A.euler hs
  · intro s hs
    rw [← scale_eq]
    exact plain_complete hs

public theorem unique {L : ℂ → ℂ} (hL : RankCircuits.HW.IsLFunction (E.over ℚ) L) :
    L = plain F.f := by
  apply (hL.1.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (F.completion.1.1.differentiableOn.analyticOnNhd isOpen_univ) (z₀ := 2)
  filter_upwards [(DirSeries.half_open (3/2)).eventually_mem (by norm_num)] with z hz
  exact (hL.2 z hz).unique (F.completion.1.2 z hz)

section Growth

theorem tail : ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ x : ℝ, 1 ≤ x →
    ‖F.f (ray √N x)‖ ≤ C * Real.exp (-c*x) := by
  have hd : 0 < √(N:ℝ) := by have := NeZero.pos N; positivity
  obtain ⟨b,hb,ho⟩ := CuspFormClass.exp_decay_atImInfty' F.f
  obtain ⟨C,hC,h⟩ := (ho.comp_tendsto (ray_top hd)).exists_pos
  obtain ⟨M,hM⟩ := eventually_atTop.mp h.bound
  let c := b / √N
  have hc : 0 < c := div_pos hb hd
  have hf := F.f.holo'.continuous.comp_continuousOn (ray_cont hd)
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.mono (show Set.Icc 1 M ⊆ _ from fun _ h => zero_lt_one.trans_le h.1))
  refine ⟨c,hc,max C (D / Real.exp (-c*M)), hC.trans_le (le_max_left _ _), ?_⟩
  intro x hx
  rcases le_total M x with e|e
  · refine (hM x e).trans ?_
    simp only [Function.comp_apply, ray_im hd (by cash : 0 < x),
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      show -b*(x/√N) = -c*x by unfold c; ring]
    gcongr; exact le_max_left _ _
  · refine (hD x ⟨hx,e⟩).trans ?_
    cash [Real.exp_pos (-c*M),
      Real.exp_le_exp.mpr (by cash : -c*M ≤ -c*x)]

theorem decay : ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ x : ℝ, 0 < x →
    ‖F.f (ray √N x)‖ ≤ C * Real.exp (-c*x) := by
  obtain ⟨c,hc,C,hC,h⟩ := F.tail
  refine ⟨c,hc,max C ((2*C/c^2)/Real.exp (-c)), hC.trans_le (le_max_left _ _), ?_⟩
  intro x hx
  rcases le_total 1 x with e|e
  · exact (h x e).trans (by gcongr; exact le_max_left _ _)
  let y := 1/x
  have hy : 0 < y := one_div_pos.mpr hx
  apply le_trans (b := 2*C/c^2)
  · rw [show x = 1/y by simp [y], ray_invert F.eqn _ hy, smul_eq_mul,
      norm_mul, norm_mul, F.norm_w, one_mul, norm_real, Real.rpow_two,
      Real.norm_eq_abs, abs_sq]
    refine (mul_le_mul_of_nonneg_left (h y (by unfold y; cash)) (sq_nonneg _)).trans ?_
    have key := Real.pow_div_factorial_le_exp (c*y) (by positivity) 2
    norm_num [Nat.factorial] at key
    rw [neg_mul, Real.exp_neg]
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linear_combination 2*C*key
  · nth_rw 1 [← div_mul_cancel₀ (2*C/c^2) (Real.exp_pos (-c)).ne']
    gcongr
    · exact le_max_right _ _
    · cash

theorem log_bound {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ z : ℂ, 0 ≤ z.re → ∀ x : ℝ, 0 < x →
      Real.log x*z.re ≤ K + ε*‖z‖^2 + c*x := by
  let k := ε*c/2
  have hk : 0 < k := by unfold k; positivity
  refine ⟨(Real.log k)^2 / (2*ε), fun z hz x hx => ?_⟩
  have hp : 0 < k*x := by positivity
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hp)
  rw [Real.log_sqrt hp.le, Real.log_mul hk.ne' hx.ne'] at h
  have h₁ : -Real.log k * z.re ≤ (Real.log k)^2 / (2*ε) + ε*z.re^2/2 := by
    field_simp; cash [sq_nonneg (Real.log k + ε*z.re)]
  have h₂ : 2*√(k*x)*z.re ≤ ε*z.re^2/2 + c*x := by
    apply le_of_mul_le_mul_left _ hε
    cash [sq_nonneg (2*√(k*x)-ε*z.re), Real.sq_sqrt hp.le]
  have h₃ : ε*z.re^2 ≤ ε*‖z‖^2 := by gcongr; exact re_le_norm z
  linear_combination h₁ + h₂ + 2*z.re*h + h₃ + 2*hz

def X (z : ℂ) := completed F.f (1+z)

theorem symmetry (z : ℂ) : F.X (-z) = F.w * F.X z := by
  rw [X, X, show 1 + -z = 2-(1+z) by ring, (fe F.w_ne F.eqn).2]

open MeasureTheory in
theorem growth : _root_.OAI.NumberTheory.HeckeWeil.E1.SmallGrowth F.X := by
  intro ε hε
  obtain ⟨c,hc,C,hC,h⟩ := F.decay
  obtain ⟨K,hK⟩ := log_bound (half_pos hc) hε
  let D := Real.log (C * (1/(c/2))) + K
  have bound (z : ℂ) (hz : 0 ≤ z.re) : ‖F.X z‖ ≤ Real.exp (D + ε*‖z‖^2) := by
    have hn : -(c/2) < 0 := by cash
    unfold X completed mellin
    rw [show 1+z-1 = z by ring]
    refine le_trans (norm_integral_le_of_norm_le
      ((integrableOn_exp_mul_Ioi hn 0).const_mul (C * Real.exp (K + ε*‖z‖^2)))
      ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [smul_eq_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx,
        Real.rpow_def_of_pos hx]
      refine (mul_le_mul_of_nonneg_left (h x hx) (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm _ C, mul_assoc C, ← Real.exp_add, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hC.le
      rw [Real.exp_le_exp]
      linear_combination hK z hz x hx
    · rw [integral_const_mul, integral_exp_mul_Ioi hn, mul_zero, Real.exp_zero,
        neg_div_neg_eq]
      unfold D
      rw [add_assoc, Real.exp_add (Real.log _), Real.exp_log (by positivity)]
      exact le_of_eq (by ring)
  refine ⟨D, fun z => ?_⟩
  rcases le_total 0 z.re with hz|hz
  · exact bound z hz
  · simpa [F.symmetry, F.norm_w] using bound (-z) (by simpa using hz)

end Growth

def scaleLog (N : ℕ) := - Real.log (2*π/√N)

theorem scale_exp (N : ℕ) [NeZero N] :
    scale N = fun s => Complex.exp (scaleLog N * s) := by
  have hn := NeZero.pos N
  have hp : 0 < 2*π/√N := by positivity
  ext s
  rw [scale, Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'),
    ← Complex.ofReal_log hp.le, scaleLog, ofReal_neg, neg_mul, mul_neg]

theorem spectral (har : Arithmetic) {a : ℕ}
    (ha : analyticOrderAt (plain F.f) 1 = a) : Spectral F.X a where
  diff := F.completion.2.1.comp ((differentiable_const (1:ℂ)).add differentiable_id)
  growth := F.growth
  fe := ⟨_,F.w_ne,F.symmetry⟩
  line z hz := by
    have h := (har (E.over ℚ) inferInstance).2.1 _ _ F.completion _ hz
    simp at h; exact h
  center := by
    have hs : AnalyticAt ℂ (fun s => (scale N s)⁻¹) 1 := by
      refine AnalyticAt.inv ?_ (scale_ne _)
      rw [scale_exp]; fun_prop
    have hg : AnalyticAt ℂ (fun s => (Complex.Gamma s)⁻¹) 1 :=
      Complex.differentiable_one_div_Gamma.differentiableOn.analyticOnNhd
        isOpen_univ _ trivial
    have hd := F.completion.2.1.differentiableOn.analyticOnNhd isOpen_univ 1 trivial
    change analyticOrderAt ((completed F.f * (fun s => (scale N s)⁻¹)) *
      (fun s => (Complex.Gamma s)⁻¹)) 1 = _ at ha
    rw [analyticOrderAt_mul (hd.mul hs) hg, analyticOrderAt_mul hd hs,
      hs.analyticOrderAt_eq_zero.mpr (inv_ne_zero (scale_ne _)),
      hg.analyticOrderAt_eq_zero.mpr (by simp), add_zero, add_zero] at ha
    rw [analyticOrderNatAt, show F.X = completed F.f ∘ (fun z => 1+z) from rfl,
      analyticOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by simp),
      add_zero, ha]
    simp

section Euler

open RankCircuits.DirSeries
open RankCircuits.HW (Table)

/-- Frobenius roots (unnormalized), including the ramified cases. -/
structure Roots (p : Nat.Primes) where
  α : ℂ
  β : ℂ
  sum : α + β = F.A.trace p
  prod : α * β = F.A.det p
  bound₁ : ‖α‖ ≤ √(p.val:ℝ)
  bound₂ : ‖β‖ ≤ √(p.val:ℝ)

theorem roots (p : Nat.Primes) : Nonempty (Roots F p) := by
  classical
  by_cases h : F.A.good p
  · let x : ℝ := F.A.trace p / 2
    have ht : (F.A.trace p : ℝ)^2 ≤ 4 * p.val := by exact_mod_cast F.A.hasse p
    let y := √((p.val:ℝ)-x^2)
    have hy : y^2 = (p.val:ℝ)-x^2 := Real.sq_sqrt (by unfold x; cash)
    let α : ℂ := ⟨x,y⟩
    have hn : normSq α = p.val := by simp [α, normSq_apply, ← sq, hy]
    have hn' : ‖α‖ ≤ √(p.val:ℝ) := by rw [← hn, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
    refine ⟨α, starRingEnd ℂ α, ?_, ?_, hn', by simpa using hn'⟩
    · apply Complex.ext <;> simp [α, x]
    · rw [Complex.mul_conj, hn, Atlas.det, ite_eq_left h]; simp
  · refine ⟨F.A.trace p,0,add_zero _,by simp [Atlas.det, h],?_,by simp⟩
    have ht : |(F.A.trace p : ℝ)| ≤ 1 := by exact_mod_cast F.A.bad p h
    simpa using ht.trans (Real.one_le_sqrt.mpr (by exact_mod_cast p.property.one_le))

def power (p : Nat.Primes) : ℕ → ℝ
  | 0 => 2
  | 1 => F.A.trace p
  | j+2 => F.A.trace p * power p (j+1) - F.A.det p * power p j

variable {F} {p : Nat.Primes}

theorem Roots.power_eq (R : Roots F p) (k : ℕ) :
    (F.power p k : ℂ) = R.α^k + R.β^k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [power]
  | one => simpa [power] using R.sum.symm
  | more k h h' =>
    rw [power]; push_cast
    rw [h,h',← R.sum,← R.prod]; ring

theorem p_pos (p : Nat.Primes) : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos

theorem sqrt_pos (p : Nat.Primes) : 0 < √(p.val:ℝ) :=
  Real.sqrt_pos_of_pos (p_pos p)

variable (F)

def table : Table where
  a q := F.power q.p q.k / √(q.p.val:ℝ)^q.k
  bound q := by
    obtain ⟨R⟩ := F.roots q.p
    rw [abs_div, abs_of_pos (pow_pos (sqrt_pos _) _),
      div_le_iff₀ (pow_pos (sqrt_pos _) _),
      ← Real.norm_eq_abs, ← norm_real, R.power_eq]
    refine (norm_add_le ..).trans ?_
    rw [norm_pow, norm_pow, two_mul]
    gcongr
    · exact R.bound₁
    · exact R.bound₂

theorem table_eq (hg : F.A.good p) (ht : F.A.trace p = frobTrace E p) (k : ℕ) :
    F.power p k / √(p.val:ℝ)^k = frobPower E p k := by
  rw [div_eq_iff (pow_pos (sqrt_pos _) _).ne']
  induction k using Nat.twoStepInduction with
  | zero => simp [power, frobPower]
  | one =>
    rw [power, frobPower, ht, pow_one, div_mul_cancel₀ _ (sqrt_pos _).ne']
  | more k h h' =>
    rw [power, frobPower, ht, h, h', Atlas.det, ite_eq_left hg, Int.cast_natCast, pow_succ,
      pow_succ]
    linear_combination frobPower E p k * √(p.val:ℝ)^k * Real.sq_sqrt (p_pos p).le -
      (frobPower E p (k+1) * √(p.val:ℝ)^(k+1)) *
      div_mul_cancel₀ (frobTrace E p : ℝ) (sqrt_pos p).ne'

/-- Monomial at an Euler factor. -/
def base (p : Nat.Primes) (s : ℂ) : ℂ := (p.val : ℂ)^(-(1+s))

theorem base_eq (p : Nat.Primes) (s : ℂ) :
    (√(p.val:ℝ) : ℂ) * base p s = Complex.exp (-(s+1/2)*logp p) := by
  rw [base, ← ofReal_natCast, Complex.cpow_def_of_ne_zero
    (ofReal_ne_zero.mpr (p_pos p).ne'), ← ofReal_log (p_pos p).le,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos (p_pos p), ofReal_exp, ← Complex.exp_add]
  unfold logp; push_cast; ring_nf

variable {s : ℂ}

theorem small {z : ℂ} (hz : ‖z‖ ≤ √(p.val:ℝ)) (hs : 1/2 < s.re) :
    ‖z * base p s‖ < 1 := by
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans_lt ?_
  rw [← abs_of_pos (sqrt_pos p), ← Real.norm_eq_abs, ← norm_real,
    ← norm_mul, base_eq, Complex.norm_exp, Real.exp_lt_one_iff]
  simp; cash [logp_pos p]

variable {F}

theorem Roots.factor (R : Roots F p) (s : ℂ) :
    RankCircuits.HW.localFactor (E.over ℚ) (1+s) p =
      ((1 - R.α * base p s)*(1 - R.β * base p s))⁻¹ := by
  simp only [RankCircuits.HW.localFactor, F.poly, Atlas.poly, base,
    Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_one,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Int.coe_castRingHom]
  congr 1
  rw [← R.sum, ← R.prod]
  ring

theorem Roots.term_eq (R : Roots F p) (s : ℂ) (k : ℕ+) :
    term F.table.coeff (s+1/2) (p,k) =
      (R.α * base p s)^k.val / k.val + (R.β * base p s)^k.val / k.val := by
  rw [term, Table.coeff]
  change (((F.power p k.val / √(p.val:ℝ)^k.val : ℝ):ℂ) / k.val) *
    Complex.exp (-(s+1/2) * ((k.val * logp p : ℝ) : ℂ)) = _
  push_cast
  rw [R.power_eq, mul_left_comm (-(s+1/2):ℂ), Complex.exp_nat_mul,
    ← base_eq, mul_pow]
  have h : ((√(p.val:ℝ):ℂ)^k.val) ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr (sqrt_pos _).ne')
  rw [div_right_comm, ← mul_assoc, div_mul_cancel₀ _ h, mul_pow, mul_pow]
  ring

-- As in RankCircuits.Analytic.HW.Euler.
theorem logseries {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ+ => z^k.val / k.val) (-Complex.log (1-z)) ∧ 1-z ≠ 0 := by
  constructor
  · refine (Function.Injective.hasSum_iff (g := fun k : ℕ+ => k.val)
      Subtype.val_injective ?_).mpr (hasSum_taylorSeries_neg_log hz)
    rintro (_|n) hn
    · simp
    · exact (hn ⟨⟨_,n.succ_pos⟩, rfl⟩).elim
  · rw [sub_ne_zero]; rintro rfl; simp at hz

variable (F)

theorem local_exp (hs : 1/2 < s.re) (p : Nat.Primes) :
    RankCircuits.HW.localFactor (E.over ℚ) (1+s) p =
      Complex.exp (∑' k, term F.table.coeff (s+1/2) (p,k)) := by
  obtain ⟨R⟩ := F.roots p
  obtain ⟨ha,ha'⟩ := logseries (small R.bound₁ hs)
  obtain ⟨hb,hb'⟩ := logseries (small R.bound₂ hs)
  simp_rw [R.term_eq]
  rw [(ha.add hb).tsum_eq, exp_add, exp_neg, exp_neg, exp_log ha', exp_log hb',
    ← mul_inv, R.factor]

theorem plain_exp (hs : 1/2 < s.re) :
    plain F.f (1+s) = Complex.exp (total F.table.coeff (s+1/2)) := by
  apply (F.completion.1.2 _ (by simp; cash)).unique
  have h := (F.table.coeff_abs (show 1 < (s+1/2).re by simp; cash)).sum
  rw [total, h.tsum_prod]
  unfold HasProd
  simp_rw [F.local_exp hs, ← Complex.exp_sum]
  exact (continuous_exp.tendsto _).comp h.prod.hasSum

def reg (s : ℂ) :=
  scaleLog N * (1+s) + total F.table.coeff (s+1/2)

theorem X_exp (hs : 1/2 < s.re) :
    F.X s = Complex.Gamma (1+s) * Complex.exp (F.reg s) := by
  rw [X, plain_complete (by simp; cash), scale_exp, F.plain_exp hs, reg, exp_add]
  ring

theorem reg_deriv (hs : 1/2 < s.re) :
    HasDerivAt F.reg (scaleLog N - F.table.tone s) s := by
  obtain ⟨σ,h₁,h₂⟩ := exists_between (show 1 < (s+1/2).re by simp; cash)
  have h := (F.table.coeff_abs h₁).hasDerivAt h₂
  apply ((((hasDerivAt_id' s).const_add 1).const_mul (scaleLog N : ℂ)).add
    (h.comp s ((hasDerivAt_id' s).add_const (1/2)))).congr_deriv
  simp [Table.tone, sub_eq_add_neg]

theorem logder (hs : 1/2 < s.re) :
    logDeriv F.X s = logDeriv Complex.Gamma (1+s) + (scaleLog N - F.table.tone s) := by
  have hp : 0 < (1+s).re := by simp; cash
  have hg := differentiableAt_Gamma (1+s) (by
    intro n hn; rw [hn] at hp; simp at hp; cash)
  have hd : DifferentiableAt ℂ (fun z => (1:ℂ)+z) s := by fun_prop
  have hr := F.reg_deriv hs
  have eq : F.X =ᶠ[𝓝 s] fun z =>
      (Complex.Gamma ∘ (fun u => 1+u)) z * (Complex.exp ∘ F.reg) z :=
    ((DirSeries.half_open _).eventually_mem hs).mono fun _ h => F.X_exp h
  erw [logDeriv_apply, eq.deriv_eq, eq.eq_of_nhds, ← logDeriv_apply,
    logDeriv_mul (f := Complex.Gamma ∘ (fun u => 1+u)) (g := Complex.exp ∘ F.reg) s
      (Gamma_ne_zero_of_re_pos hp) (exp_ne_zero _)
      (hg.comp s hd) (hr.differentiableAt.cexp),
    logDeriv_comp hg hd,
    logDeriv_comp (differentiable_exp _) hr.differentiableAt,
    hr.deriv, logDeriv_exp]
  simp

theorem expansion : Expansion F.X 0 F.table.tone := by
  refine ⟨scaleLog N,1,1,by norm_num,by norm_num,?_⟩
  intro t ht
  rw [F.logder (by simp; cash), add_re, sub_re, ofReal_re, ofReal_one,
    one_mul, one_mul, add_comm (t:ℂ) 1]
  ring

end Euler

public theorem estimate (har : Arithmetic) {a : ℕ}
    (ha : analyticOrderAt (plain F.f) 1 = a) :
    ∃ S₀ ∈ (cofinite : Filter Nat.Primes), ∀ S ⊆ S₀, S ∈ cofinite →
      ∃ c C : ℝ, ∀ x : ℝ, 0 ≤ x → ∀ s : Finset Nat.Primes,
        (∀ p, logp p ≤ x → (p ∈ s ↔ p ∈ S)) →
        |rampSum s (frobPower E) x - (-(a : ℝ)*x^2/2 + c*x)| ≤ C := by
  refine ⟨{p | F.A.good p ∧ F.A.trace p = frobTrace E p}, F.A.often.and F.trace,
    fun S h hS => ?_⟩
  simpa using explicit_ramp F.table S hS (F.spectral har ha) F.expansion
    (frobPower E) (fun _ hp => F.table_eq (h hp).1 (h hp).2 _)

end CurveForm
end OAI.NumberTheory.BSD.C16.Analytic
