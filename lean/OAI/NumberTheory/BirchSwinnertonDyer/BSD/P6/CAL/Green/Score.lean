module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green.Torus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green.Hecke

/-!
The single parametrized torus data and Green sums.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green

open Function Filter Topology Asymptotics
open Lift _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular UpperHalfPlane
open scoped ComplexConjugate Real MatrixGroups
local notation "ii" => Complex.I

open Hecke

/-- The maximum principle we need on the modular quotient. -/
def Barrier : Prop :=
  ∀ r : ℍ → ℝ,
    (∀ γ ∈ grp, ∀ z, r (γ • z) = r z) →
    (∀ z : ℍ, InnerProductSpace.HarmonicAt (r ∘ ofComplex) z) →
    (∀ γ : SL(2,ℤ), ∃ C, ∀ᶠ z : ℍ in atImInfty, C ≤ r (γ • z)) →
    ∀ x y, r x = r y

/-- Data from the torus, parametrization and Hecke calculations used by
the Green function argument. -/
structure Score extends Torus where
  barrier : Barrier
  F : ℍ → ℂ
  f : ℍ → ℂ
  tune (z : ℍ) : HasDerivAt (F ∘ ofComplex) (2 * π * ii * f z) z
  f_ne (z) : f z ≠ 0
  regular (z) : Reg (F z)
  nowhere (z) : toTorus.veil (F z) ≠ 0
  lands_iff (z w) : Lands z w ↔ ¬ Reg (F w - F z)
  label : X (F cm)^2 + X (F cm) + 2 = 0
  noFix {m} [NeZero m] (hm : Key m) (i : Idx m) (z : ℍ) :
    ¬ Lands (nbr i z) z
  hecke {m} [NeZero m] (hm : Key m) (z) :
    ∑ i : Idx m, F (nbr i z) = ((m:ℂ)-7) * F z
  head : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ HasDerivAt g 1 0 ∧
    ∀ᶠ z in atImInfty, F z = g (Periodic.qParam 1 z)
  cap (γ : SL(2,ℤ)) (hγ : γ ∉ grp) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ Reg (g 0) ∧
    ∀ᶠ z in atImInfty, F (γ • z) = g (Periodic.qParam 32 z)

namespace Score

variable (S : Score)

/-- Contribution of a neighbor. -/
def cell (z w : ℍ) := S.lamp (S.F z - S.F w) - S.lamp (S.F w)

/-- Hecke correspondence Green sum. -/
def riff (m : ℕ) [NeZero m] (z w : ℍ) := ∑ i : Idx m, S.cell z (nbr i w)

/-- Error term for proposed diagonal identity. -/
def error (m : ℕ) [NeZero m] (z : ℍ) :=
  S.riff m z z - (15-(m:ℝ)) * S.lamp (S.F z) + 2 * Real.log ‖S.veil (S.F z)‖

/-- The degree-zero slice function sent on to the theta integral argument. -/
def chime (z : ℍ) := 7 * S.riff 5 z cm - 3 * S.riff 13 z cm

variable {m : ℕ} [NeZero m] {z w v : ℍ}

lemma lamp_right (h : Lands z w) : S.lamp (S.F z) = S.lamp (S.F w) := by
  simpa using (S.periodic_lamp ((S.lands_iff _ _).mp h) (S.F z)).symm

lemma cell_left (h : Lands z w) (v) : S.cell z v = S.cell w v := by
  unfold cell
  conv_rhs => rw [show S.F w - S.F v = S.F z - S.F v + (S.F w - S.F z) by ring]
  rw [S.periodic_lamp ((S.lands_iff _ _).mp h)]

lemma cell_right (h : Lands z w) (v) : S.cell v z = S.cell v w := by
  unfold cell
  conv_lhs => rw [show S.F v - S.F z = S.F v - S.F w + (S.F w - S.F z) by ring]
  rw [S.periodic_lamp ((S.lands_iff _ _).mp h), S.lamp_right h]

lemma riff_left (h : Lands z w) (v) : S.riff m z v = S.riff m w v :=
  Finset.sum_congr rfl fun _ _ => S.cell_left h _

lemma chime_lands (h : Lands z w) : S.chime z = S.chime w := by
  unfold chime
  rw [S.riff_left h, S.riff_left h]

lemma error_lands (hm : Key m) (h : Lands z w) : S.error m z = S.error m w := by
  have r : S.riff m z z = S.riff m w w :=
    trace_lands hm h S.cell fun _ _ hv => (S.cell_left h _).trans (S.cell_right hv _)
  have v : S.veil (S.F z) = S.veil (S.F w) := by
    simpa using (S.periodic_veil ((S.lands_iff _ _).mp h) (S.F z)).symm
  rw [error, error, r, v, S.lamp_right h]

lemma cap_nonconstant (γ : SL(2,ℤ)) (b : ℂ) :
    ¬ ∀ᶠ z in atImInfty, S.F (γ • z) = b := by
  intro h
  have hm : Key 5 := .inl rfl
  obtain ⟨A⟩ := exists_fan hm γ
  obtain ⟨z,hz,hj⟩ := (h.and ((A.tendsto none).eventually h)).exists
  apply S.noFix hm (A.matchTo none) (γ • z)
  apply (A.meet none z).symm.trans
  rw [S.lands_iff, hz, hj, sub_self]
  exact S.not_reg_zero

lemma analytic (z : ℍ) : AnalyticAt ℂ (S.F ∘ ofComplex) z := by
  apply DifferentiableOn.analyticAt (s := {z | 0 < z.im})
  · intro w hw
    lift w to ℍ using hw
    exact (S.tune w).differentiableAt.differentiableWithinAt
  · exact (isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.2

end Score

/-- Recording both linear logarithmic growth and constant term. -/
def Ramp (f : ℍ → ℝ) (a b : ℝ) :=
  Tendsto (fun z => f z - a * z.im) atImInfty (𝓝 b)

/-- A decaying complex number with leading modulus. -/
structure Note (f : ℍ → ℂ) (a b : ℝ) : Prop where
  ne : ∀ᶠ z in atImInfty, f z ≠ 0
  log : Ramp (fun z => Real.log ‖f z‖) (-a) b
  van : Tendsto f atImInfty (𝓝 0)

namespace Ramp

variable {f g : ℍ → ℝ} {a b c d : ℝ}

lemma zero_iff : Ramp f 0 b ↔ Tendsto f atImInfty (𝓝 b) := by simp [Ramp]

lemma congr (h : Ramp f a b) (he : f =ᶠ[atImInfty] g) : Ramp g a b := by
  unfold Ramp at *
  exact h.congr' (he.mono fun _ e => by rw [e])

lemma add (hf : Ramp f a b) (hg : Ramp g c d) :
    Ramp (fun z => f z + g z) (a+c) (b+d) :=
  (Tendsto.add hf hg).congr fun _ => by ring

lemma sub (hf : Ramp f a b) (hg : Ramp g c d) :
    Ramp (fun z => f z - g z) (a-c) (b-d) :=
  (Tendsto.sub hf hg).congr fun _ => by ring

lemma mul (x) (hf : Ramp f a b) :
    Ramp (fun z => x * f z) (x*a) (x*b) :=
  (Tendsto.const_mul x hf).congr fun _ => by ring

lemma sum {ι : Type*} [Fintype ι] {p : ι → ℍ → ℝ} {r t : ι → ℝ}
    (h : ∀ i, Ramp (p i) (r i) (t i)) :
    Ramp (fun z => ∑ i, p i z) (∑ i, r i) (∑ i, t i) := by
  unfold Ramp
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact tendsto_finsetSum _ fun i _ => h i

lemma comp {v : ℍ → ℍ} (hf : Ramp f a b) (hc : 0 < c)
    (hv : ∀ z, (v z).im = c * z.im) : Ramp (f ∘ v) (a*c) b := by
  simpa [Ramp, comp_def, mul_assoc, hv] using Tendsto.comp hf (tendsto_speed hc hv)

lemma diverges (hf : Ramp f a b) (ha : 0 < a) : Tendsto f atImInfty atTop := by
  unfold Ramp at hf
  have h : Tendsto (fun z => a * z.im) atImInfty atTop := tendsto_comap.const_mul_atTop ha
  simpa using hf.add_atTop h

lemma bounded (hf : Ramp f a b) (ha : 0 ≤ a) :
    ∃ C, ∀ᶠ z in atImInfty, C ≤ f z := by
  refine ⟨b-1, ?_⟩
  unfold Ramp at hf
  filter_upwards [hf.eventually (le_mem_nhds (by linarith : b-1 < b))] with z hz
  exact le_trans hz (sub_le_self _ (mul_nonneg ha z.2.le))

end Ramp

namespace Note

variable {f g : ℍ → ℂ} {a b c d : ℝ}

lemma punctured (h : Note f a b) : Tendsto f atImInfty (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨h.van, h.ne⟩

lemma of_ratio (h : Note f a b) {x : ℂ} (hx : x ≠ 0)
    (he : Tendsto (fun z => g z / f z) atImInfty (𝓝 x)) :
    Note g a (b + Real.log ‖x‖) := by
  refine ⟨(he.eventually_ne hx).mono fun z hz => (div_ne_zero_iff.mp hz).1, ?_, ?_⟩
  · have hl := he.norm.log (norm_ne_zero_iff.mpr hx)
    have hs := h.log.add (Ramp.zero_iff.mpr hl)
    rw [add_zero] at hs
    refine hs.congr ?_
    filter_upwards [he.eventually_ne hx] with z hz
    obtain ⟨hg,hf⟩ := div_ne_zero_iff.mp hz
    rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hg) (norm_ne_zero_iff.mpr hf)]
    ring
  · have hs := he.mul h.van
    rw [mul_zero] at hs
    exact hs.congr' (h.ne.mono fun _ => div_mul_cancel₀ _)

lemma compose (h : Note f a b) {v : ℍ → ℍ} (hc : 0 < c)
    (hv : ∀ z, (v z).im = c * z.im) : Note (f ∘ v) (a*c) b :=
  ⟨(tendsto_speed hc hv).eventually h.ne,
   by simpa [comp_def, neg_mul] using h.log.comp hc hv, h.van.comp (tendsto_speed hc hv)⟩

lemma slower (hf : Note f a b) (hg : Note g c d) (h : a < c) :
    Tendsto (fun z => g z / f z) atImInfty (𝓝 0) := by
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((hf.log.sub hg.log).diverges (by linarith))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine ht.congr' ?_
  filter_upwards [hf.ne, hg.ne] with z hz hw
  rw [comp_apply, norm_div, neg_sub, Real.exp_sub,
    Real.exp_log (norm_pos_iff.mpr hw), Real.exp_log (norm_pos_iff.mpr hz)]

lemma sub_fast (hf : Note f a b) (hg : Note g c d) (h : a < c) :
    Note (fun z => f z - g z) a b := by
  have hl := (hf.slower hg h).const_sub 1
  rw [sub_zero] at hl
  have ht := hl.congr' (hf.ne.mono fun z hz =>
    show 1 - g z / f z = (f z - g z) / f z by field_simp)
  simpa using hf.of_ratio one_ne_zero ht

lemma sub_slow (hf : Note f a b) (hg : Note g c d) (h : c < a) :
    Note (fun z => f z - g z) c d := by
  have hl := (hg.slower hf h).sub_const 1
  rw [zero_sub] at hl
  have ht := hl.congr' (hg.ne.mono fun z hz =>
    show f z / g z - 1 = (f z - g z) / g z by field_simp)
  simpa using hg.of_ratio (neg_ne_zero.mpr one_ne_zero) ht

lemma q_pow {k : ℕ} {w : ℝ} (hk : 0 < k) (hw : 0 < w) :
    Note (fun z => (Periodic.qParam w z)^k) (k*2*π/w) 0 := by
  have hl (z : ℍ) : Real.log ‖(Periodic.qParam w z)^k‖ = -(k*2*π/w * z.im) := by
    rw [norm_pow, Periodic.norm_qParam, Real.log_pow, Real.log_exp, coe_im]
    ring
  refine ⟨Eventually.of_forall fun _ => pow_ne_zero _ (Periodic.qParam_ne_zero _), ?_, ?_⟩
  · simp only [Ramp, hl, neg_mul, sub_self]
    exact tendsto_const_nhds
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht : Tendsto (fun z => k*2*π/w * z.im) atImInfty atTop :=
      tendsto_comap.const_mul_atTop (by positivity)
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).congr fun z => ?_
    rw [comp_apply, ← hl z, Real.exp_log (norm_pos_iff.mpr
      (pow_ne_zero _ (Periodic.qParam_ne_zero _)))]

lemma q {w : ℝ} (hw : 0 < w) :
    Note (fun z => Periodic.qParam w z) (2*π/w) 0 := by
  simpa using q_pow (k := 1) (by decide) hw

lemma lamp (T : Torus) (hf : Note f a b) : Ramp (fun z => T.lamp (f z)) a (-b) := by
  have hl := (Ramp.zero_iff.mpr (T.tendsto_lamp.comp hf.punctured)).sub hf.log
  simpa [comp_def] using hl

end Note

namespace Score

variable (S : Score)

lemma head_note : Note S.F (2*π) 0 := by
  obtain ⟨g,-,hg,hd,he⟩ := S.head
  have hq := Note.q zero_lt_one
  have ht : Tendsto (fun z => S.F z / Periodic.qParam 1 z) atImInfty (𝓝 1) := by
    refine (hd.tendsto_slope.comp hq.punctured).congr' ?_
    filter_upwards [he] with z hz
    rw [comp_apply, slope_def_field, hg, hz, sub_zero, sub_zero]
  simpa using hq.of_ratio one_ne_zero ht

lemma cap_note (γ : SL(2,ℤ)) (hγ : γ ∉ grp) :
    ∃ C a b, S.Reg C ∧ 0 < a ∧ Note (fun z => S.F (γ • z) - C) a b := by
  obtain ⟨g,hg,hr,he⟩ := S.cap γ hγ
  have hq := Note.q (show (0:ℝ)<32 by norm_num)
  have hn : ¬ ∀ᶠ u in 𝓝 0, g u - g 0 = 0 := by
    intro h
    apply S.cap_nonconstant γ (g 0)
    filter_upwards [he, hq.van.eventually h] with z hz hw
    exact hz.trans (sub_eq_zero.mp hw)
  obtain ⟨k,h,ha,h0,hf⟩ := (hg.sub analyticAt_const).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by
    subst k
    exact h0 (by simpa using hf.self_of_nhds.symm)
  have ht : Tendsto (fun z => (S.F (γ • z) - g 0) / Periodic.qParam 32 z^k)
      atImInfty (𝓝 (h 0)) := by
    refine (ha.continuousAt.tendsto.comp hq.van).congr' ?_
    filter_upwards [he, hq.van.eventually hf] with z hz hw
    simp only [Pi.sub_apply, sub_zero, smul_eq_mul] at hw
    rw [comp_apply, hz, hw, mul_div_cancel_left₀ _ (pow_ne_zero _ (Periodic.qParam_ne_zero _))]
  exact ⟨_, _, _, hr, by positivity, (Note.q_pow hk (by norm_num)).of_ratio h0 ht⟩

end Score

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green
