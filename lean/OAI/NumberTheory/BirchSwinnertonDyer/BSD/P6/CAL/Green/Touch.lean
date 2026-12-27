module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green.Score
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Tilt

/-!
A weight-zero harmonic function with prescribed principal part and shadow.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green

open Function Filter Topology Asymptotics
open Lift _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular UpperHalfPlane
open scoped ComplexConjugate Real MatrixGroups
local notation "ii" => Complex.I


open Hecke

private lemma slow {a b : ℝ} (hab : a ≤ b) :
    (fun z => Real.exp (-b*z.im)) =O[atImInfty] (fun z => Real.exp (-a*z.im)) :=
  isBigO_of_le _ fun z => by
    simp only [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) z.2.le)

private lemma swift_add {f g} (hf : Swift f) (hg : Swift g) :
    Swift (fun z => f z + g z) := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨b,hb,k⟩ := hg
  exact ⟨min a b, lt_min ha hb, (h.trans (slow (min_le_left _ _))).add
    (k.trans (slow (min_le_right _ _)))⟩

private lemma swift_mul (x : ℂ) {f} (hf : Swift f) :
    Swift (fun z => x * f z) := by
  obtain ⟨a,ha,h⟩ := hf
  exact ⟨a,ha,h.const_mul_left x⟩

private lemma swift_congr {f} (hf : Swift f) {g} (h : f =ᶠ[atImInfty] g) : Swift g := by
  obtain ⟨a,ha,hf⟩ := hf
  exact ⟨a,ha,hf.congr' h .rfl⟩

private lemma swift_sum {ι} [Fintype ι] {f : ι → ℍ → ℂ} (h : ∀ i, Swift (f i)) :
    Swift (fun z => ∑ i, f i z) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact ⟨1,zero_lt_one,isBigO_zero ..⟩
  | @insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact swift_add (h i) ih

private lemma swift_comp {f} (hf : Swift f) {c : ℝ} {g : ℍ → ℍ}
    (hc : 0 < c) (hg : ∀ z, (g z).im = c*z.im) : Swift (fun z => f (g z)) := by
  obtain ⟨a,ha,h⟩ := hf
  exact ⟨a*c,mul_pos ha hc, by
    simpa [comp_def, hg, neg_mul, mul_assoc] using h.comp_tendsto (tendsto_speed hc hg)⟩

private lemma swift_q {f : ℂ → ℂ} (hf : DifferentiableAt ℝ f 0) {c : ℝ} (hc : 0 < c) :
    Swift (fun z => f (Periodic.qParam c z) - f 0) := by
  have h : (fun z => f z - f 0) =O[𝓝 0] (fun z => z) := by
    simpa using hf.isBigO_sub
  refine ⟨2*π/c, by positivity, (h.comp_tendsto (Note.q hc).van).trans (isBigO_of_le _ fun z => ?_)⟩
  rw [comp_apply, Periodic.norm_qParam, coe_im, Real.norm_eq_abs, Real.abs_exp]
  exact le_of_eq (congrArg _ (by ring))

private lemma slope_an {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (dslope f 0) 0 := by
  obtain ⟨_,h⟩ := h
  exact ⟨_,h.has_fpower_series_dslope_fslope⟩

namespace Score

variable (S : Score)

/-- Completed log derivative on ℍ. -/
def touch (z) := glint S.a (S.F z)

/-- Trace. -/
def clap (m : ℕ) [NeZero m] (z) := ∑ i : Idx m, S.touch (nbr i z)

def hands (z) := 7 * S.clap 5 z + -3 * S.clap 13 z

variable {m : ℕ} [NeZero m]

lemma touch_lands (z w) (h : Lands z w) : S.touch z = S.touch w := by
  simpa [touch] using
    (glint_periodic S.ne (S.tile_of ((S.lands_iff _ _).mp h)) (S.F z)).symm

lemma clap_lands (hm : Key m) {z w} (h : Lands z w) : S.clap m z = S.clap m w :=
  trace_lands hm h (fun _ => S.touch) S.touch_lands

lemma hands_invariant : Invariant grp 0 S.hands := by
  intro γ hγ
  ext1 z
  have h : Lands (γ • z) z := Lands.symm ⟨γ,hγ,rfl⟩
  rw [ModularForm.SL_slash_apply]
  simpa [hands] using congrArg₂ (fun x y : ℂ => 7*x + -3*y)
    (S.clap_lands (.inl rfl) h) (S.clap_lands (.inr rfl) h)

lemma touch_eq (z) :
    S.touch z = deriv (sigma S.a) (S.F z) / sigma S.a (S.F z)
      - freq S.a * conj (S.F z) := by
  rw [touch, glint, _root_.ite_eq_right (S.sigma_ne.mpr (S.regular z))]

lemma clap_draws (hm : Key m) :
    Draws (S.clap m)
      (fun z => (4 * π * freq S.a * ((m:ℂ)-7)) * conj (S.f z)) := by
  let D (z) := deriv (sigma S.a) (S.F z) / sigma S.a (S.F z)
  have hd (z : ℍ) : AnalyticAt ℂ (D ∘ ofComplex) z := by
    refine (((sigma_analytic _ _).deriv.comp (S.analytic z)).div
      ((sigma_analytic _ _).comp (S.analytic z)) ?_)
    simpa using S.sigma_ne.mpr (S.regular z)
  let B (z) := ∑ i : Idx m, D (nbr i z)
  have hb : Draws B (fun _ => 0) := by
    apply Draws.hol
    intro z
    refine mdifferentiableAt_iff.mpr (DifferentiableAt.fun_sum fun i _ => ?_)
    exact (nbr_analytic i z (hd _)).differentiableAt
  let c : ℂ := -(freq S.a * ((m:ℂ)-7))
  rw [show S.clap m = fun z => B z + c * conj (S.F z) by
    ext1 z
    simp only [clap, S.touch_eq, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← map_sum, S.hecke hm, map_mul, map_sub, map_natCast, map_ofNat, B, D, c]
    ring]
  refine (hb.add ((Drawn.of_hasDeriv S.tune).cnj.draws.const_mul c)).adjust fun z => ?_
  dsimp only [c]
  simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  linear_combination
    -4 * π * freq S.a * ((m:ℂ)-7) * conj (S.f z) * Complex.I_sq

lemma hands_draws :
    Draws S.hands (fun z => (4 * π * freq S.a * (-32:ℂ)) * conj (S.f z)) :=
  (((S.clap_draws (.inl rfl)).const_mul _).add
    ((S.clap_draws (.inr rfl)).const_mul _)).adjust fun z => by push_cast; ring

lemma touch_speed :
    ∃ b : ℂ, Swift (fun z => S.touch z - (Periodic.qParam 1 z)⁻¹ - b) := by
  obtain ⟨g,hg,hg0,hg',h⟩ := S.head
  let s := dslope (sigma S.a ∘ g) 0
  have hs : AnalyticAt ℂ s 0 := slope_an ((sigma_analytic ..).comp hg)
  have hs0 : s 0 = 1 := by
    have d : HasDerivAt (sigma S.a) 1 (g 0) := hg0.symm ▸ sigma_deriv S.ne
    rw [show s 0 = _ from dslope_same _ _, (d.comp _ hg').deriv, one_mul]
  let p (u) := deriv (sigma S.a) (g u) / s u
  have hp : AnalyticAt ℂ p 0 :=
    (((sigma_analytic ..).deriv).comp hg).div hs (hs0.symm ▸ one_ne_zero)
  have hp0 : p 0 = 1 := by simp [p, hg0, hs0, (sigma_deriv S.ne).deriv]
  let b (u) := dslope p 0 u - freq S.a * conj (g u)
  have hb : DifferentiableAt ℝ b 0 :=
    ((slope_an hp).differentiableAt.restrictScalars ℝ).sub
      (differentiableAt_const _ |>.mul (Complex.conjCLE.differentiableAt.comp _
        (hg.differentiableAt.restrictScalars ℝ)))
  refine ⟨b 0, swift_congr (swift_q hb zero_lt_one) ?_⟩
  filter_upwards [h] with z hz
  have hne : sigma S.a (S.F z) ≠ 0 := S.sigma_ne.mpr (S.regular z)
  rw [hz] at hne
  rw [S.touch_eq, hz]
  generalize hu : Periodic.qParam 1 z = u at *
  have hu0 : u ≠ 0 := hu ▸ Periodic.qParam_ne_zero _
  suffices dslope p 0 u = deriv (sigma S.a) (g u) / sigma S.a (g u) - u⁻¹ by
    dsimp only [b]; rw [this]; ring
  rw [dslope_of_ne _ hu0, slope_def_field, hp0]
  dsimp only [p, s]
  rw [dslope_of_ne _ hu0, slope_def_field, comp_apply, comp_apply, hg0, sigma_zero]
  field_simp
  ring

lemma touch_slow (γ : SL(2,ℤ)) (hγ : γ ∉ grp) :
    ∃ b : ℂ, Swift (fun z => S.touch (γ • z) - b) := by
  obtain ⟨g,hg,hr,h⟩ := S.cap γ hγ
  let b (u) := deriv (sigma S.a) (g u) / sigma S.a (g u) - freq S.a * conj (g u)
  have hb : DifferentiableAt ℝ b 0 :=
    ((((sigma_analytic ..).deriv.div (sigma_analytic ..) (S.sigma_ne.mpr hr))
      |>.comp hg).differentiableAt.restrictScalars ℝ).sub
      (differentiableAt_const _ |>.mul (Complex.conjCLE.differentiableAt.comp _
        (hg.differentiableAt.restrictScalars ℝ)))
  refine ⟨b 0, swift_congr (swift_q hb (by norm_num : (0:ℝ)<32)) ?_⟩
  filter_upwards [h] with z hz
  rw [S.touch_eq, hz]

lemma clap_speed (hm : Key m) {b : ℂ}
    (hb : Swift (fun z => S.touch z - (Periodic.qParam 1 z)⁻¹ - b)) :
    Swift (fun z => S.clap m z - echo m z - (m+1:ℂ)*b) := by
  refine swift_congr (swift_sum (fun i : Idx m => swift_comp hb (speed_pos i) (im_nbr i)))
    (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_echo hm, clap, Finset.sum_const,
    Finset.card_univ, card_idx, nsmul_eq_mul]
  push_cast
  rfl

lemma clap_slow (hm : Key m) (γ : SL(2,ℤ)) {b : ℂ}
    (hb : Swift (fun z => S.touch (γ • z) - b)) :
    Swift (fun z => S.clap m (γ • z) - (m+1:ℂ)*b) := by
  obtain ⟨A⟩ := exists_fan hm γ
  refine swift_congr (swift_sum (fun i => swift_comp hb (speed_pos i) (A.im i)))
    (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [Finset.sum_sub_distrib, ← A.trace z _ S.touch_lands, clap, Finset.sum_const,
    Finset.card_univ, card_idx, nsmul_eq_mul]
  push_cast
  rfl

/-- The degree-zero trace combination has the desired shadow and principal part. -/
lemma hands_shadow :
    Shadow (4 * π * freq S.a * (-32:ℂ)) S.f S.hands := by
  refine ⟨S.hands_invariant,S.hands_draws,?_,?_⟩
  · obtain ⟨b,hb⟩ := S.touch_speed
    refine swift_congr (swift_add (swift_mul 7 (S.clap_speed (.inl rfl) hb))
      (swift_mul (-3) (S.clap_speed (.inr rfl) hb))) (Eventually.of_forall fun z => ?_)
    unfold hands Lift.principal
    push_cast
    ring
  · intro γ hγ
    obtain ⟨b,hb⟩ := S.touch_slow γ hγ
    refine swift_congr (swift_add (swift_mul 7 (S.clap_slow (.inl rfl) γ hb))
      (swift_mul (-3) (S.clap_slow (.inr rfl) γ hb))) (Eventually.of_forall fun z => ?_)
    unfold hands
    push_cast
    ring

end Score
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green
