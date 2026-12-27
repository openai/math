module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange.Path
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange.Hyperbola

/-!
# Binary-stack moment integral
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange

open Real MeasureTheory Filter Set
open scoped Topology

/-- Exponential kernel in log coordinates. -/
def ticket (p x : ℝ) := p * (p - 1) * exp (-p * x)

/-- Excess over 1 with numerator scale e^x; equivalently e^x times
the excess at base scale e^(−x). -/
def premium (f : ℝ → ℝ) (x : ℝ) := exp x * f (exp (-x)) - 1

/-- Moment integrand, base scale e^(−x). -/
def payout (p : ℝ) (f : ℝ → ℝ) (x : ℝ) := ticket p x * premium f x

variable {p : ℝ} {f g : ℝ → ℝ}

theorem ticket_pos (hp : 1 < p) (x) : 0 < ticket p x :=
  mul_pos (mul_pos (by linarith) (sub_pos.mpr hp)) (exp_pos _)

theorem premium_eq (f : ℝ → ℝ) (x : ℝ) :
    premium f x = exp x * (f (exp (-x)) - exp (-x)) := by
  rw [premium, mul_sub, ← exp_add, add_neg_cancel, exp_zero]

namespace Profile

theorem continuous_payout (hf : Profile f) (p : ℝ) :
    Continuous (payout p f) := by
  have := hf.continuous
  unfold payout ticket premium
  fun_prop

theorem premium_nonneg (hf : Profile f) (x) : 0 ≤ premium f x := by
  rw [premium_eq]
  exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (hf.bound _))

theorem payout_nonneg (hf : Profile f) (hp : 1 < p) (x) :
    0 ≤ payout p f x :=
  mul_nonneg (ticket_pos hp _).le (hf.premium_nonneg x)

theorem integrate (hf : Profile f) (hp : 1 < p)
    {z : ℝ → ℝ} (hz : Integrable z) (hle : payout p f ≤ z) :
    Integrable (payout p f) :=
  hz.mono' (hf.continuous_payout p).aestronglyMeasurable (.of_forall fun x => by
    rw [norm_of_nonneg (hf.payout_nonneg hp x)]; exact hle x)

theorem expires (hf : Profile f) (hp : 1 < p) (hi : Integrable (payout p f)) :
    Tendsto (fun c => f c - c) atTop (𝓝 0) := by
  refine tendsto_order.mpr
    ⟨fun _ h => .of_forall fun c => h.trans_le (sub_nonneg.mpr (hf.bound _)), ?_⟩
  intro a ha
  suffices ∃ c, f c - c < a by
    obtain ⟨c,hc⟩ := this
    exact (eventually_ge_atTop c).mono fun _ h => (hf.excess h).trans_lt hc
  by_contra! h
  have k := mul_pos (lt_trans zero_lt_one hp) (sub_pos.mpr hp)
  have : IntegrableOn (fun _ : ℝ => p * (p-1) * a) (Iic 0) := by
    refine hi.restrict.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x (hx : x ≤ 0)
    rw [norm_of_nonneg (mul_pos k ha).le, payout, premium_eq, ticket, ← mul_assoc _ (exp x),
      mul_assoc _ (exp (-p*x)) (exp x), ← exp_add]
    exact mul_le_mul (le_mul_of_one_le_right k.le (one_le_exp_iff.mpr (by nlinarith)))
      (h _) ha.le (by positivity)
  rw [integrableOn_const_iff, volume_Iic, enorm_eq_zero] at this
  exact (mul_pos k ha).ne' (this.resolve_right (lt_irrefl _))

end Profile

def moment (p : ℝ) (f : ℝ → ℝ) := ∫ x, payout p f x

theorem payout_mono (hp : 1 < p) (hle : ∀ c, 0 < c → f c ≤ g c) :
    payout p f ≤ payout p g :=
  fun _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_right (mul_le_mul_of_nonneg_left (hle _ (exp_pos _)) (exp_pos _).le) 1)
    (ticket_pos hp _).le

theorem Profile.mono_moment (hf : Profile f) (hp : 1 < p)
    (hg : Integrable (payout p g)) (hle : ∀ c, 0 < c → f c ≤ g c) :
    Integrable (payout p f) ∧ moment p f ≤ moment p g :=
  have h := payout_mono hp hle
  have i := hf.integrate hp hg h
  ⟨i, integral_mono i hg h⟩

private theorem premium_flat (x w : ℝ) : premium (max w) x = max (exp x * w) 1 - 1 := by
  rw [premium, mul_max_of_nonneg _ _ (exp_pos _).le, ← exp_add, add_neg_cancel, exp_zero]

theorem moment_flat (hp : 1 < p) {w : ℝ} (hw : 0 ≤ w) :
    Integrable (payout p (max w)) ∧ moment p (max w) = w ^ p := by
  rcases hw.eq_or_lt with rfl|hw
  · have e : payout p (max 0) = 0 := by ext; simp [payout, premium_flat]
    simp [moment, e, zero_rpow (by linarith)]
  have e : moment p (max w) = w ^ p := by
    rw [moment, ← integral_add_right_eq_self _ (-log w),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioi (0 : ℝ))]
    · calc
        _ = ∫ x in Ioi (0 : ℝ),
            (w ^ p * (p * (p-1))) * (exp ((1-p)*x) - exp (-p*x)) :=
          setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => by
            rw [payout, premium_flat, ticket, exp_add x, exp_neg, exp_log hw,
              inv_mul_cancel_right₀ hw.ne', max_eq_left (one_le_exp hx.le),
              show -p*(x + -log w) = -p*x + log w*p by ring, exp_add,
              ← rpow_def_of_pos hw, show (1-p)*x = x + -p*x by ring, exp_add]
            ring
        _ = _ := by
          have h1 : 1-p < 0 := by linarith
          have h2 : -p < 0 := by linarith
          rw [integral_const_mul,
            integral_sub (integrableOn_exp_mul_Ioi h1 _) (integrableOn_exp_mul_Ioi h2 _),
            integral_exp_mul_Ioi h1, integral_exp_mul_Ioi h2]
          simp; field_simp [h1.ne, (lt_trans zero_lt_one hp).ne']; ring
    · intro x hx
      rw [payout, premium_flat, exp_add, exp_neg, exp_log hw,
        inv_mul_cancel_right₀ hw.ne', max_eq_right (exp_le_one_iff.mpr (le_of_not_gt hx))]
      simp
  refine ⟨?_, e⟩
  by_contra h
  rw [moment, integral_undef h] at e
  exact (rpow_pos_of_pos hw p).ne e

theorem Profile.lower (hf : Profile f) (hp : 1 < p) (hi : Integrable (payout p f)) :
    (f 0) ^ p ≤ moment p f := by
  obtain ⟨h,k⟩ := moment_flat hp (hf.bound 0)
  rw [← k]
  exact integral_mono h hi (payout_mono hp fun c hc => max_le (hf.mono hc.le) (hf.bound c))

/-- Transfer of integrability and value. -/
theorem transfer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → ℝ} (hw : Measurable w) (hn : ∀ᵐ a ∂μ, 0 ≤ w a) (hi : Integrable w μ)
    (hf : ∀ c, f c = ∫ a, max (w a) c ∂μ) (hp : 1 < p) :
    (Integrable (payout p f) ↔ Integrable (fun a => w a ^ p) μ) ∧
    (Integrable (payout p f) → moment p f = ∫ a, w a ^ p ∂μ) := by
  let F x a := payout p (max (w a)) x
  have hm : AEStronglyMeasurable (Function.uncurry F) (volume.prod μ) := by
    unfold Function.uncurry F payout premium ticket; fun_prop
  have he x : payout p f x = ∫ a, F x a ∂μ := by
    unfold F payout premium
    rw [integral_const_mul, integral_sub, integral_const_mul, hf,
      integral_const, probReal_univ, one_smul]
    · exact (hi.sup (integrable_const _)).const_mul _
    · exact integrable_const _
  have he' : (fun a => ∫ x, F x a) =ᵐ[μ] fun a => w a ^ p :=
    hn.mono fun _ h => (moment_flat hp h).2
  have hn' x a : ‖F x a‖ = F x a := by
    unfold F payout; rw [premium_flat]
    exact norm_of_nonneg (mul_nonneg (ticket_pos hp _).le (sub_nonneg.mpr (le_max_right ..)))
  have hl : Integrable (Function.uncurry F) (volume.prod μ) ↔ Integrable (payout p f) := by
    rw [integrable_prod_iff hm]
    simp only [Function.uncurry, hn', ← he]
    exact and_iff_right (.of_forall fun _ =>
      (((hi.sup (integrable_const _)).const_mul _).sub (integrable_const _)).const_mul _)
  have hr : Integrable (Function.uncurry F) (volume.prod μ) ↔
      Integrable (fun a => w a ^ p) μ := by
    rw [integrable_prod_iff' hm]
    simp only [Function.uncurry, hn']
    exact (and_iff_right (hn.mono fun _ h => (moment_flat hp h).1)).trans
      (integrable_congr he')
  refine ⟨hl.symm.trans hr, fun h => ?_⟩
  rw [moment, funext he, integral_integral_swap (hl.mpr h), integral_congr_ae he']

theorem Law.moment_eq {μ} (h : Law f μ) (hp : 1 < p) (hi : Integrable (payout p f)) :
    Integrable (fun w => w ^ p) μ ∧ moment p f = ∫ w, w ^ p ∂μ := by
  have := h.prob
  obtain ⟨a,b⟩ := transfer measurable_id h.nonneg h.mean h.price hp
  exact ⟨a.mp hi,b hi⟩

theorem Profile.sell (hf : Profile f) (hp : 1 < p) (hi : Integrable (payout p f)) :
    ∃ μ, Law f μ :=
  hf.law (hf.expires hp hi)

/-- Submultiplicativity from calibrated slices. -/
theorem Profile.submul {h : ℝ → ℝ} (hf : Profile f) (hg : Profile g) (hh : Profile h)
    (hp : 1 < p) (hi : Integrable (payout p f)) (hj : Integrable (payout p g))
    (slice : ∀ c : ℝ, 0 < c → ∃ H, Slice f g c H ∧ h c = H 0 0) :
    Integrable (payout p h) ∧ moment p h ≤ moment p f * moment p g := by
  obtain ⟨μ,hμ⟩ := hf.sell hp hi
  obtain ⟨ν,hν⟩ := hg.sell hp hj
  have := hμ.prob
  have := hν.prob
  obtain ⟨im,em⟩ := hμ.moment_eq hp hi
  obtain ⟨inu,en⟩ := hν.moment_eq hp hj
  let model c := ∫ z, max (z.1 * z.2) c ∂μ.prod ν
  have hm : ∀ᵐ z ∂μ.prod ν, 0 ≤ z.1 ∧ 0 ≤ z.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hμ.nonneg).and
      (Measure.quasiMeasurePreserving_snd.ae hν.nonneg)
  obtain ⟨ih,eh⟩ := transfer (f:=model) (w := fun z : ℝ × ℝ => z.1 * z.2)
    (measurable_fst.mul measurable_snd)
    (hm.mono fun _ k => mul_nonneg k.1 k.2) (hμ.mean.mul_prod hν.mean) (fun _ => rfl) hp
  have mh : (fun z => (z.1 * z.2) ^ p) =ᵐ[μ.prod ν] fun z => z.1 ^ p * z.2 ^ p :=
    hm.mono fun _ k => mul_rpow k.1 k.2
  have k := ih.mpr ((im.mul_prod inu).congr mh.symm)
  have eq := eh k
  rw [integral_congr_ae mh, integral_prod_mul (· ^ p) (· ^ p), ← em, ← en] at eq
  rw [← eq]
  refine hh.mono_moment hp k fun c hc => ?_
  obtain ⟨H,hs,e⟩ := slice c hc
  rw [e]
  exact hs.compare hc hf hg hμ hν

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange
