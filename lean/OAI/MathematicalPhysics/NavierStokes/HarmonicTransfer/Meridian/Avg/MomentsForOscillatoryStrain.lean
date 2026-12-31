module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Avg.FilteredAlgebraForAveraging
public import OAI.Analysis.AsymptoticField.StandardScale.Elem
import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.TransferOfMeridianPolynomials
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.Analysis.AsymptoticField.RepOn.IntegralRep


open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Meridian.Avg
open NavierStokes Analysis.AsymptoticField Set Filter
open scoped FastNormed FastCol FastAv

abbrev Rows (k : ℕ) := Fin (k / 2 + 1)

/-- Response at stretch `D`. -/
def response {𝕜 : Type} [Field 𝕜] (k : ℕ) (i : Rows k) (D : 𝕜) : 𝕜 :=
  zon 𝕜 k i * D ^ (k - 2 * i.val) / D ^ (i.val + 1)

/-! ## Independence over ℝ -/

namespace RealGram
open Real

def weight (s : ℝ) := 1 - cos (2 * π * s)
def factor (h s : ℝ) := 1 + h ^ 2 * weight s
def row (h : ℝ) (k : ℕ) (i : Rows k) (s : ℝ) := response k i (factor h s)

theorem weight_nonneg (s) : 0 ≤ weight s := sub_nonneg.mpr (cos_le_one _)

theorem factor_pos (h s) : 0 < factor h s :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg h) (weight_nonneg s))

@[fun_prop] theorem weight_cont : Continuous weight := by unfold weight; fun_prop

@[fun_prop] theorem factor_cont (h) : Continuous (factor h) := by unfold factor; fun_prop

theorem row_joint (k i) : Continuous (fun x : ℝ × ℝ => row x.1 k i x.2) := by
  have hf : Continuous (fun x : ℝ × ℝ => factor x.1 x.2) := by unfold factor; fun_prop
  exact (continuous_const.mul (hf.pow _)).div (hf.pow _)
    (fun x => pow_ne_zero _ (factor_pos x.1 x.2).ne')

@[fun_prop] theorem row_cont (h k i) : Continuous (row h k i) :=
  (row_joint k i).comp (f := fun s => (h, s)) (continuous_const.prodMk continuous_id)

variable {k : ℕ} {h : ℝ}

def combo (h : ℝ) (k : ℕ) (a : Bin k ℝ) (s : ℝ) := ∑ i, a i * row h k i s

@[fun_prop] theorem combo_cont (h k a) : Continuous (combo h k a) := by
  unfold combo; fun_prop

private theorem independent (hh : 0 < h) {a : Bin k ℝ}
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, 0 < weight s → combo h k a s = 0) :
    a = 0 := by
  let n (i : Rows k) := (k - 2 * i.val) + (k / 2 - i.val)
  have hi : Function.Injective n := fun i j e => Fin.ext (by unfold n at e; omega)
  let p := ∑ i, Polynomial.monomial (n i) (a i * zon ℝ k i)
  have eq (s) : p.eval (factor h s) = combo h k a s * factor h s ^ (k / 2 + 1) := by
    unfold p combo
    rw [Polynomial.eval_finsetSum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have e : factor h s ^ (k / 2 + 1) =
        factor h s ^ (k / 2 - i.val) * factor h s ^ (i.val + 1) :=
      (congrArg (fun n : ℕ => factor h s ^ n)
        (by omega : k / 2 + 1 = (k / 2 - i.val) + (i.val + 1))).trans (pow_add ..)
    rw [Polynomial.eval_monomial, row, response, e,
      show factor h s ^ n i = _ from pow_add _ _ _]
    field_simp [(factor_pos h s).ne']
  have hl : factor h 0 < factor h (1 / 2) := by
    simp only [factor, weight, mul_zero, cos_zero, sub_self, add_zero,
      show 2 * π * (1 / 2) = π by ring, cos_pi, lt_add_iff_pos_right]
    exact mul_pos (by positivity) (by norm_num)
  have hp : p = 0 := by
    refine p.eq_zero_of_infinite_isRoot ((Set.Ioo_infinite hl).mono (fun y hy => ?_))
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc (by norm_num) (factor_cont h).continuousOn
      (Ioo_subset_Icc_self hy)
    have hw : 0 < weight s := by
      by_contra! hw
      have hz := le_antisymm hw (weight_nonneg s)
      have he : factor h 0 = factor h s := by rw [factor, factor, hz]; simp [weight]
      exact hy.1.ne he
    show p.eval (factor h s) = 0
    rw [eq, ha s ⟨hs.1, hs.2.trans (by norm_num)⟩ hw, zero_mul]
  funext i
  have hz : p.coeff (n i) = 0 := by simp [hp]
  simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hi.eq_iff, zon_ne_zero] using hz

def test (h : ℝ) (k : ℕ) (a : Bin k ℝ) (i : Rows k) (s : ℝ) :=
  weight s * combo h k a s * row h k i s

theorem test_cont (h k a i) : Continuous (test h k a i) := by unfold test; fun_prop

/-- Weighted Gram operator. -/
def gram (h : ℝ) (k : ℕ) : Bin k ℝ →ₗ[ℝ] Bin k ℝ where
  toFun a i := ∫ s in (0 : ℝ)..1, test h k a i s
  map_add' a b := by
    funext i
    rw [Pi.add_apply, ← intervalIntegral.integral_add
      ((test_cont h k a i).intervalIntegrable ..)
      ((test_cont h k b i).intervalIntegrable ..)]
    simp [test, combo, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' r a := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    simp [test, combo, mul_assoc, ← Finset.mul_sum]
    ring

theorem gram_surjective (hh : 0 < h) (k : ℕ) : Function.Surjective (gram h k) := by
  refine LinearMap.injective_iff_surjective.mp (injective_iff_map_eq_zero _ |>.mpr ?_)
  intro a ha
  have he : ∫ s in (0 : ℝ)..1, weight s * combo h k a s ^ 2 = 0 := by
    have eq (s) : weight s * combo h k a s ^ 2 = ∑ i, a i * test h k a i s := by
      rw [sq, ← mul_assoc, show combo h k a s = _ from (rfl : _ = ∑ i, a i * row h k i s)]
      rw [Finset.mul_sum (a := weight s * _)]
      refine Finset.sum_congr rfl (fun _ _ => ?_)
      unfold test combo; ring
    simp_rw [eq]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
      change ∑ i, a i * gram h k a i = 0
      simp [ha]
    · intro i _
      exact (continuous_const.mul (test_cont h k a i)).intervalIntegrable ..
  refine independent hh (fun s hs hw => ?_)
  by_contra hn
  exact he.not_gt (intervalIntegral.integral_pos zero_lt_one
    (weight_cont.mul ((combo_cont h k a).pow 2)).continuousOn
    (fun s _ => mul_nonneg (weight_nonneg s) (sq_nonneg _))
    ⟨s, hs, mul_pos hw (sq_pos_of_ne_zero hn)⟩)

end RealGram

/-! ## Profiles on Col -/

section
variable [Scale]

theorem all_av {Y Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [Model Y (fun _ => Y₀)] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [ModelNorm Y (fun _ => Y₀)] [FiniteDimensional ℝ Y₀]
    {f : 𝓡 → Y} (hf : Regular f) (ha : AvReg f) (hp : Function.Periodic f 1)
    (t) : AvRegAt f t := by
  obtain ⟨s, hs, hl⟩ := shift_limited t
  have hm : AvMapAt (fun y => y + s) t := by fun_prop
  simpa only [period_int hf.ni hp hs _] using hm.thenAv (ha hl)

/-- Smooth periodic with bounds on derivatives, not required even here. -/
structure Wave (f : 𝓡 → 𝓡) : Prop where
  reg : Regular f
  av : AvReg f
  period : Function.Periodic f 1

theorem Wave.atAll {f} (hf : Wave f) (t) : AvRegAt f t :=
  all_av hf.reg hf.av hf.period t

theorem Wave.order {f} (hf : Wave f) (p : Params) :
    Order p 0 (fun x => f x.1.2) := by
  refine ⟨hf.reg.comp (f := fun x : X => x.1.2) (by fun_prop) (fun _ _ => trivial),
    fun hu _ _ => period_int hf.reg.ni hf.period hu.2 _, fun x _ => ?_⟩
  simpa using (AvMapAt.id (x := x)).fst.snd.thenAv (hf.atAll _)

/-- An even oscillation. -/
structure Profile (f : 𝓡 → 𝓡) : Prop extends Wave f where
  even : Function.Even f

def τ : 𝓡 := 2 * cpi

def pulse (s : 𝓡) := 1 - ccos (τ * s)
def sway (h s : 𝓡) := 1 + h ^ 2 * pulse s
def shape (h : 𝓡) (k : ℕ) (i : Rows k) (s : 𝓡) := response k i (sway h s)

theorem two_fixed : fixed (2 : ℝ) = 2 := (represents_fixed _).eq repTwo

theorem τ_fixed : τ = fixed (2 * Real.pi) := by rw [fixed_mul, two_fixed]; rfl

theorem τ_ne : τ ≠ 0 := mul_ne_zero (by norm_num) cpi_pos.ne'

@[simp] theorem τ_limited : Limited τ := τ_fixed ▸ limited_fixed _

@[simp] theorem pulse_zero : pulse 0 = 0 := by simp [pulse]

theorem pulse_range (s) : pulse s ∈ Icc (0 : 𝓡) 2 := by
  obtain ⟨ha, hb⟩ := abs_le.mp (abs_ccos_le_one (τ * s))
  exact ⟨sub_nonneg.mpr hb, (sub_le_sub_left ha 1).trans (by norm_num)⟩

theorem pulse_profile : Profile pulse where
  reg := by unfold pulse; fun_prop
  av := by unfold pulse; fun_prop (disch := simp)
  period s := by rw [pulse, pulse, mul_add, mul_one, τ, ccos_periodic]
  even s := by simp [pulse]

variable {h : 𝓡}

@[simp] theorem sway_start (h) : sway h 0 = 1 := by simp [sway]

theorem sway_ge (h s) : 1 ≤ sway h s :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg h) (pulse_range s).1)

theorem sway_le (h s) : sway h s ≤ 1 + h ^ 2 * 2 :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (pulse_range s).2 (sq_nonneg h))

theorem sway_ne (h s) : sway h s ≠ 0 := (zero_lt_one.trans_le (sway_ge h s)).ne'

theorem sway_unit (h s) : 1 ≼ₐ sway h s :=
  VScale.arch.of_le zero_le_one (sway_ge h s)

theorem sway_profile (hh : Limited h) : Profile (sway h) where
  reg := .add (.const _) (.mul (.const _) pulse_profile.reg)
  av := .add (.const limited_one) (.mul (.const (hh.pow _)) pulse_profile.av)
  period s := by rw [sway, sway, pulse_profile.period]
  even s := by rw [sway, sway, pulse_profile.even s]

theorem zon_val_limited (k i) : Limited (zon 𝓡 k i) := by
  rw [zon, (represents_zonCoeff ..).eq (represents_fixed _)]
  exact limited_fixed _

theorem shape_profile (hh : Limited h) (k i) : Profile (shape h k i) where
  reg :=
    let g := (sway_profile hh).reg
    .div (.mul (.const _) (g.pow _)) (g.pow _) (fun _ _ => pow_ne_zero _ (sway_ne _ _))
  av := fun _ hs =>
    let hd := (sway_profile hh).av hs
    ((AvRegAt.const (zon_val_limited k i)).mul (hd.pow _)).div (hd.pow _)
      (VScale.arch.of_le zero_le_one (one_le_pow₀ (sway_ge _ _)))
  period s := by rw [shape, shape, (sway_profile hh).period]
  even s := by rw [shape, shape, (sway_profile hh).even s]

/-! ## Exact dual profiles -/

private def key (h : ℝ) (k : ℕ) (a : Bin k ℝ) (s : 𝓡) :=
  pulse s * ∑ i, fixed (a i) * shape (fixed h) k i s

private theorem key_profile (h k a) : Profile (key h k a) := by
  have hp i := shape_profile (limited_fixed h) k i
  unfold key
  exact {
    reg := pulse_profile.reg.mul (.sum (fun i _ => .mul (.const _) (hp i).reg))
    av := pulse_profile.av.mul (.sum (fun i _ => .mul (.const (limited_fixed _)) (hp i).av))
    period s := by simp only [pulse_profile.period s, (hp _).period s]
    even s := by simp only [pulse_profile.even s, (hp _).even s] }

open RealGram

variable {s : 𝓡} {x : ℕ → ℝ}

private theorem represents_pulse (hx : Represents x s) :
    Represents (fun n => weight (x n)) (pulse s) :=
  Represents.one.sub (((repTwo.mul represents_cpi).mul hx).ccos)

private theorem represents_shape (h k i) (hx : Represents x s) :
    Represents (fun n => row h k i (x n)) (shape (fixed h) k i s) :=
  let hd : Represents (fun n => factor h (x n)) (sway (fixed h) s) :=
    Represents.one.add (((represents_fixed h).pow _).mul (represents_pulse hx))
  ((represents_zonCoeff k i.val).mul (hd.pow _)).div (hd.pow _) (pow_ne_zero _ (sway_ne _ _))

private theorem represents_key (h k a) (hx : Represents x s) :
    Represents (fun n => weight (x n) * combo h k a (x n)) (key h k a s) :=
  (represents_pulse hx).mul
    (Represents.sum (fun i => (represents_fixed (a i)).mul (represents_shape h k i hx)) _)

private theorem key_eval (h k a i) :
    intervalIntegral 0 1 (fun s => key h k a s * shape (fixed h) k i s) = fixed (gram h k a i) := by
  have hr : RepOn (fun _ => test h k a i)
      (fun s => key h k a s * shape (fixed h) k i s) (uIcc 0 1) :=
    fun _ _ _ hx => (represents_key _ _ _ hx).mul (represents_shape _ _ _ hx)
  exact (hr.intervalIntegral Represents.zero Represents.one
    (holds_of_all (fun _ => (test_cont ..).continuousOn))).eq (represents_fixed _)

/-- Dual oscillations bounded in cost by `K`. -/
structure DualBudget (h : 𝓡) (b : ℕ) (K : 𝓡) : Prop where
  one : 1 ≤ K
  at_k : ∀ k : Fin (b + 1), ∃ f : Rows k.val → 𝓡 → 𝓡,
    (∀ j, Profile (f j)) ∧ (∀ j, f j 0 = 0) ∧
    (∀ j i, intervalIntegral 0 1 (fun s => f j s * shape h k.val i s) = if j = i then 1 else 0) ∧
    ∀ s, ∑ j, |f j s| ≤ K

end

open RealGram

private theorem key_bound (h k) (a : Rows k → Bin k ℝ) :
    ∃ K : ℝ, ∀ s, ∑ j, |weight s * combo h k (a j) s| ≤ K := by
  let f s := ∑ j, |weight s * combo h k (a j) s|
  have hw : Function.Periodic weight 1 := fun s => by rw [weight, weight, mul_add, mul_one]; simp
  have hp : Function.Periodic f 1 := fun s => by simp only [f, combo, row, factor, hw s]
  obtain ⟨K, hK⟩ := (hp.compact_of_continuous one_ne_zero (by unfold f; fun_prop)).bddAbove
  exact ⟨K, fun s => hK (mem_range_self s)⟩

theorem dual {h : ℝ} (hh : 0 < h) (b : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ [Scale], DualBudget (fixed h) b (fixed K) := by
  choose a ha using fun (k : Fin (b + 1)) (j : Rows k.val) =>
    gram_surjective hh k.val (fun i => if j = i then 1 else 0)
  choose cost hc using fun k => key_bound h k.val (a k)
  obtain ⟨K, hK⟩ := (finite_range cost).bddAbove
  refine ⟨max 1 K, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro inst
  refine ⟨by rw [← fixed_one, fixed_le]; exact le_max_left .., fun k => ?_⟩
  refine ⟨_, fun j => key_profile h k.val (a k j), by simp [key], fun j i => ?_, fun s => ?_⟩
  · rw [key_eval, ha]
    by_cases e : j = i <;> simp [e]
  · obtain ⟨x, hx⟩ := exists_represents s
    exact (Represents.sum (fun j => (represents_key h k.val (a k j) hx).abs) _).le
      (represents_fixed _)
      (holds_of_all (fun n => le_max_of_le_right ((hc k _).trans (hK (mem_range_self k)))))

/-! ## Guard profile and small excursion -/

/-- Guard profile: mean produced at a weight by a constant unit command. -/
def crest (h : ℝ) (k : ℕ) : Bin k ℝ :=
  fun i => ∫ s in (0 : ℝ)..1, row h k i s

theorem shape_integral [Scale] (h k i) :
    intervalIntegral 0 1 (shape (fixed h) k i) = fixed (crest h k i) := by
  have hr : RepOn _ (shape (fixed h) k i) (uIcc 0 1) :=
    fun _ _ _ hx => represents_shape h k i hx
  exact (hr.intervalIntegral Represents.zero Represents.one
    (holds_of_all (fun _ => (row_cont ..).continuousOn))).eq (represents_fixed _)

@[fun_prop] theorem crest_cont (k) : Continuous (fun h => crest h k) :=
  continuous_pi (fun i => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (row_joint k i) _ _)

theorem crest_flat (k) : crest 0 k = zon ℝ k := by
  funext i
  simp [crest, row, response, factor]

theorem transfer_zon_gap [Scale] (k) (Z : Bin k ℝ) :
    cmag ((fun i => fixed (Z i)) - zon 𝓡 k) = fixed ‖Z - zon ℝ k‖ := by
  have hf : Represents (fun _ => Z) (fun i => fixed (Z i)) := fun i => represents_fixed _
  have hz : Represents (fun _ => zon ℝ k) (zon 𝓡 k) := fun i => represents_zonCoeff ..
  exact (hf.sub hz).cmag.eq (represents_fixed _)

def Margin [Scale] (h : 𝓡) (ε : ℝ) :=
  0 < min ε (1 / 2) ∧ h ^ 2 * 2 < fixed (min ε (1 / 2) / 2)

open scoped Topology in
theorem choose_margin (b) {ε} (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ [Scale], Margin (fixed h) ε ∧
      cmag ((fun i => fixed (crest h b i)) - zon 𝓡 b) < fixed ε := by
  have hm : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  have hs : ∀ᶠ h in 𝓝 (0 : ℝ), h ^ 2 * 2 < min ε (1 / 2) / 2 :=
    (by fun_prop : Continuous (fun h : ℝ => h ^ 2 * 2)).continuousAt.eventually
      (gt_mem_nhds (by simpa using half_pos hm))
  have hz : ∀ᶠ h in 𝓝 (0 : ℝ), ‖crest h b - zon ℝ b‖ < ε :=
    ((crest_cont b).sub continuous_const).norm.continuousAt.eventually
      (gt_mem_nhds (by simpa [crest_flat]))
  have hp : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h, hh, hs', hz'⟩ := (hp.and ((hs.and hz).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨h, hh, fun [_] => ⟨⟨hm, ?_⟩, by rwa [transfer_zon_gap, fixed_lt]⟩⟩
  simpa only [sq, fixed_mul, two_fixed] using fixed_lt.mpr hs'

variable [Scale] {h : 𝓡}

/-! ## Linear weight recipes -/

/-- Periodic primitive of the centered pulse. -/
def undulate (s : 𝓡) := -(τ⁻¹ * csin (τ * s))

theorem undulate_wave : Wave undulate where
  reg := by unfold undulate; fun_prop
  av := by
    have ht : Limited τ⁻¹ := by rw [τ_fixed, ← fixed_inv]; exact limited_fixed _
    unfold undulate
    fun_prop (disch := first | assumption | simp)
  period s := by rw [undulate, undulate, mul_add, mul_one, τ, csin_periodic]

@[simp] theorem undulate_zero : undulate 0 = 0 := by simp [undulate]

theorem undulate_diff (s) : HasDerivAt undulate (pulse s - 1) s := by
  have h : HasRegularDerivAlongAt s 1 undulate (pulse s - 1) := by
    refine ((HasRegularDerivAlongAt.const τ⁻¹).mul
      ((HasRegularDerivAlongAt.const τ).mul HasRegularDerivAlongAt.id).csin).neg.of_eq ?_
    simp [pulse, mul_comm _ τ, τ_ne]
  rw [← h.eqn, dirDerivWithin_univ]
  exact h.reg.diff.hasDerivAt

theorem pulse_integral : intervalIntegral 0 1 pulse = 1 := by
  have hr : NearlyInternalOn (fun s => s + undulate s) (uIcc 0 1) :=
    .add .id (undulate_wave.reg.ni.mono (subset_univ _))
  have he : undulate 1 = undulate 0 := by simpa using undulate_wave.period 0
  rw [intervalIntegral_eq_sub hr, he]
  · ring
  · intro s _
    simpa using ((hasDerivAt_id' s).fun_add (undulate_diff s)).hasDerivWithinAt (s := uIcc 0 1)

theorem Wave.derivative {f} (hf : Wave f) : Wave (deriv f) := by
  have eq : deriv f = dirDerivWithin univ 1 f := funext (fun _ => (dirDerivWithin_univ ..).symm)
  rw [eq]
  exact {
    reg := hf.reg.cd uniqueDiffOn_univ _
    av := fun _ hs => (hf.av hs).cd limited_one
    period s := by rw [dirDerivWithin_univ,
      dirDerivWithin_univ, ← fderiv_comp_add_right, funext hf.period] }

theorem Profile.derivative_zero {f} (hf : Profile f) : deriv f 0 = 0 := by
  have h := deriv_comp_neg f 0
  rw [funext hf.even, neg_zero] at h
  exact eq_zero_of_neg_eq h.symm

theorem Wave.mul {f g} (hf : Wave f) (hg : Wave g) : Wave (fun s => f s * g s) where
  reg := hf.reg.mul hg.reg
  av := hf.av.mul hg.av
  period s := by simp only [hf.period s, hg.period s]

theorem sway_inv (hh : Limited h) : Wave (fun s => (sway h s)⁻¹) where
  reg := (sway_profile hh).reg.inv (fun _ _ => sway_ne _ _)
  av := fun _ hs => ((sway_profile hh).av hs).inv (sway_unit ..)
  period s := by simp only [(sway_profile hh).period s]

theorem shape_one (h) (i : Rows 1) (s) : shape h 1 i s = 1 := by
  simp [shape, response, zon, zonCoeff, sway_ne]

end HarmonicTransfer.Meridian.Avg

end

end OAI.MathematicalPhysics.NavierStokes
