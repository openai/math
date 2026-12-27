module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green.Height
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
Diagonal identity, by harmonicity, fan asymptotics and the maximum principle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green

open Function Filter Topology Asymptotics
open Lift _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular UpperHalfPlane
open scoped ComplexConjugate Real MatrixGroups
local notation "ii" => Complex.I

namespace Score

open InnerProductSpace Hecke

variable (S : Score) {m : ℕ} [NeZero m]

private def cross (z w : ℍ) := freq S.a * (S.F z * conj (S.F w)).re

private lemma cross_diag (z : ℍ) : S.cross z z = 2 * radius S.a (S.F z) := by
  simp [cross, radius, Complex.mul_conj]
  ring

private lemma cross_sum (hm : Key m) (z w) :
    ∑ i : Idx m, S.cross z (nbr i w) = ((m:ℝ)-7) * S.cross z w := by
  unfold cross
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum, ← map_sum, S.hecke hm]
  simp
  ring

private def center (m : ℕ) [NeZero m] (z w) :=
  S.riff m z w - ((m:ℝ)+1)*radius S.a (S.F z) + ((m:ℝ)-7)*S.cross z w

private def hollow (u : ℂ) := S.lamp u - radius S.a u

private lemma harmonic_hollow {f : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (hx : S.Reg (f x)) :
    HarmonicAt (fun z => S.hollow (f z)) x := by
  have h := ((sigma_analytic S.a _).comp hf).harmonicAt_log_norm
    (S.sigma_ne.mpr hx)
  refine (harmonicAt_congr_nhds ?_).mpr h.neg
  filter_upwards [hf.continuousAt.eventually (S.eventually_reg hx)] with z hz
  simp only [hollow, S.lamp_formula hz, Pi.neg_apply, comp_apply]
  ring

private lemma center_sum (hm : Key m) (z w) :
    S.center m z w = ∑ i : Idx m,
      (S.hollow (S.F z - S.F (nbr i w)) - S.hollow (S.F (nbr i w))) := by
  have h : ((m:ℝ)+1)*radius S.a (S.F z) = ∑ _i : Idx m, radius S.a (S.F z) := by
    rw [Finset.sum_const, Finset.card_univ, card_idx, nsmul_eq_mul]
    push_cast; rfl
  rw [center, riff, ← S.cross_sum hm, h, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp [hollow, radius, Complex.normSq_apply, cross, cell]
  ring

private lemma harmonic_sum {ι : Type*} [Fintype ι] {x : ℂ} {f : ι → ℂ → ℝ}
    (h : ∀ i, HarmonicAt (f i) x) : HarmonicAt (fun z => ∑ i, f i z) x := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact harmonicAt_const _
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

private lemma harmonic_center (hm : Key m) (z : ℍ) (v : ℂ → ℍ)
    (hf : ∀ i : Idx m, AnalyticAt ℂ (fun x => S.F (nbr i (v x))) z)
    (hd : ∀ i : Idx m, ¬ Lands (nbr i (v z)) z) :
    HarmonicAt (fun x => S.center m (ofComplex x) (v x)) z := by
  simp_rw [S.center_sum hm]
  refine harmonic_sum fun i => ?_
  have h₁ : AnalyticAt ℂ (fun x => S.F (ofComplex x) - S.F (nbr i (v x))) z :=
    (S.analytic z).sub (hf i)
  have hx : S.Reg (S.F (ofComplex z) - S.F (nbr i (v z))) := by
    simpa [S.lands_iff] using hd i
  exact (S.harmonic_hollow h₁ hx).sub (S.harmonic_hollow (hf i) (S.regular _))

lemma chime_harmonic (z : ℍ) (hz : Clear z) :
    HarmonicAt (S.chime ∘ ofComplex) z := by
  have hh (m : ℕ) [NeZero m] (hm : Key m) :=
    S.harmonic_center hm z (fun _ => cm) (fun i => analyticAt_const)
      ((mass_zero_iff m).mp (hz.mass_zero hm))
  have he : HarmonicAt (fun x => S.cross (ofComplex x) cm) z :=
    ((S.analytic z).mul (analyticAt_const (v := conj (S.F cm)))).harmonicAt_re.const_smul
  have h₅ := (hh 5 (.inl rfl)).const_smul (c := 7)
  have h₁₃ := (hh 13 (.inr rfl)).const_smul (c := 3)
  refine (harmonicAt_congr_nhds ?_).mpr
    ((h₅.sub h₁₃).add (he.const_smul (c := 32)))
  refine Eventually.of_forall fun x => ?_
  simp only [comp_apply, chime, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, center]
  push_cast
  ring

lemma error_harmonic (hm : Key m) (z : ℍ) :
    HarmonicAt (S.error m ∘ ofComplex) z := by
  have hc := S.harmonic_center hm z ofComplex
    (fun i => nbr_analytic _ _ (S.analytic _)) (by simpa using fun i => S.noFix hm i z)
  have hr : S.Reg ((S.F ∘ ofComplex) z) := S.regular _
  have hh := S.harmonic_hollow (S.analytic z) hr
  have hv := ((S.veil_analytic hr).comp (S.analytic z)).harmonicAt_log_norm (S.nowhere _)
  refine (harmonicAt_congr_nhds ?_).mpr
    ((hc.sub (hh.const_smul (c := 15-m))).add (hv.const_smul (c := 2)))
  refine Eventually.of_forall fun x => ?_
  simp only [comp_apply, error, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    center, hollow, S.cross_diag]
  ring

/-- If F tends to C with leading deviation of rate a, and
lamp(F) has ramp dk, the diagonal riff ramp follows by fanning:
first neighbor faster, the rest slower. -/
private lemma ramp_riff {γ : SL(2,ℤ)} (hm : Key m)
    {C : ℂ} {a b d k : ℝ} (ha : 0 < a)
    (hf : Note (fun z => S.F (γ • z) - C) a b)
    (hl : Ramp (fun z => S.lamp (S.F (γ • z))) d k) :
    Ramp (fun z => S.riff m (γ • z) (γ • z))
      (2*a - d*(m+1)) (((m:ℝ)+1) * (-b-k)) := by
  obtain ⟨A⟩ := exists_fan hm γ
  let lead : Idx m → ℝ := fun
    | none => a
    | some _ => a*(m:ℝ)⁻¹
  have hm' : 1 < (m:ℝ) := by exact_mod_cast hm.prime.one_lt
  have hm0 : 0 < (m:ℝ) := zero_lt_one.trans hm'
  have hnote (i : Idx m) : Note (fun z => S.F (γ • z) - S.F (γ • A.send i z)) (lead i) b := by
    have hn := hf.compose (speed_pos i) (A.im i)
    cases i with
    | none =>
      simpa [comp_def] using hf.sub_fast hn (lt_mul_of_one_lt_right ha hm')
    | some j =>
      simpa [comp_def, lead, speed] using hf.sub_slow hn
        (mul_lt_of_lt_one_right ha (inv_lt_one_of_one_lt₀ hm'))

  have hc (i) : Ramp (fun z => S.cell (γ • z) (γ • A.send i z))
      (lead i - d * speed i) (-b-k) :=
    ((hnote i).lamp S.toTorus).sub (hl.comp (speed_pos i) (A.im i))
  have hs := Ramp.sum hc
  have e : ∑ i, (lead i - d * speed i) = 2*a - d*(m+1) := by
    rw [Fintype.sum_option]
    simp only [lead, speed, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
    ring
  rw [e, Finset.sum_const, Finset.card_univ, card_idx, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hs
  exact hs.congr (Eventually.of_forall fun z =>
    (A.trace z (S.cell (γ • z)) (fun _ _ hv => S.cell_right hv _)).symm)

private lemma ramp_veil_head :
    Ramp (fun z => Real.log ‖S.veil (S.F z)‖) (7 * (2*π)) 0 := by
  have h := S.head_note
  have hv := (S.pole_veil.comp h.punctured).norm.log (by simp)
  rw [norm_one, Real.log_one] at hv
  have hl := (Ramp.zero_iff.mpr hv).sub (h.log.mul 7)
  rw [mul_zero, sub_zero, mul_neg, zero_sub, neg_neg] at hl
  refine hl.congr ?_
  filter_upwards [h.ne] with z hz
  rw [comp_apply, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (pow_ne_zero _ hz)) (norm_ne_zero_iff.mpr (S.nowhere _)),
    norm_pow, Real.log_pow]
  push_cast
  ring

lemma error_head (hm : Key m) : Tendsto (S.error m) atImInfty (𝓝 0) := by
  have hr : Ramp (fun z => S.riff m z z) (2*(2*π) - 2*π*(m+1)) 0 := by
    simpa using S.ramp_riff (γ := 1) hm (a := 2*π) (b := 0) (C := 0) (d := 2*π) (k := 0)
      (by positivity) (by simpa using S.head_note)
      (by simpa using S.head_note.lamp S.toTorus)
  have he := (hr.sub ((S.head_note.lamp S.toTorus).mul (15-m))).add (S.ramp_veil_head.mul 2)
  rw [show 2*(2*π) - 2*π*(m+1) - (15-m)*(2*π) + 2*(7*(2*π)) = 0 by ring] at he
  simp only [neg_zero, mul_zero, sub_zero, add_zero] at he
  exact Ramp.zero_iff.mp he

private lemma error_cap {γ : SL(2,ℤ)} (hm : Key m) {C : ℂ} {a b : ℝ}
    (hr : S.Reg C) (ha : 0 < a)
    (hf : Note (fun z => S.F (γ • z) - C) a b) :
    ∃ r c, Ramp (fun z => S.error m (γ • z)) r c ∧ 0 ≤ r ∧ (r = 0 → S.veil C = 0) := by
  have ht := tendsto_sub_nhds_zero_iff.mp hf.van
  have hl : Ramp (fun z => S.lamp (S.F (γ • z))) 0 (S.lamp C) :=
    Ramp.zero_iff.mpr ((S.continuous_lamp hr).tendsto.comp ht)
  have hs := (S.ramp_riff hm ha hf hl).sub (hl.mul (15-m))
  rw [zero_mul, mul_zero, sub_zero, sub_zero] at hs
  by_cases hv : S.veil C = 0
  · have hd : Tendsto (fun z => S.veil (S.F (γ • z)) / (S.F (γ • z) - C))
        atImInfty (𝓝 (deriv S.veil C)) := by
      have ht' : Tendsto (fun z => S.F (γ • z)) atImInfty (𝓝[≠] C) :=
        tendsto_nhdsWithin_iff.mpr ⟨ht,hf.ne.mono fun _ h => sub_ne_zero.mp h⟩
      simpa only [comp_def, slope_def_field, hv, sub_zero] using
        (S.veil_analytic hr).differentiableAt.hasDerivAt.tendsto_slope.comp ht'
    have he := hs.add ((hf.of_ratio (S.veil_simple hr hv) hd).log.mul 2)
    rw [mul_neg, add_neg_cancel] at he
    exact ⟨_, _, he, le_rfl, fun _ => hv⟩
  · have h₀ := Ramp.zero_iff.mpr
      (((S.veil_analytic hr).continuousAt.tendsto.comp ht).norm.log (norm_ne_zero_iff.mpr hv))
    have he := hs.add (h₀.mul 2)
    rw [mul_zero, add_zero] at he
    have h : 0 < 2*a := by positivity
    exact ⟨_, _, he, h.le, fun e => False.elim (h.ne' e)⟩

lemma error_zero (hm : Key m) (z : ℍ) : S.error m z = 0 := by
  have hc (γ : SL(2,ℤ)) : ∃ C, ∀ᶠ z in atImInfty, C ≤ S.error m (γ • z) := by
    by_cases hγ : γ ∈ grp
    · refine ⟨-1, ?_⟩
      filter_upwards [(S.error_head hm).eventually
        (le_mem_nhds (show (-1:ℝ)<0 by norm_num))] with z hz
      rwa [← S.error_lands hm (show Lands z (γ • z) from ⟨γ,hγ,rfl⟩)]
    obtain ⟨_,_,_,hr,ha,hf⟩ := S.cap_note γ hγ
    obtain ⟨_,_,he,hle,-⟩ := S.error_cap hm hr ha hf
    exact he.bounded hle
  have hb := S.barrier (S.error m)
    (fun _ hγ _ => (S.error_lands hm ⟨_,hγ,rfl⟩).symm)
    (S.error_harmonic hm) hc
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr (fun w => hb z w)) (S.error_head hm)

/-- Other cusps have limiting parameters distinct from all interior ones. -/
lemma cap_distinct (γ : SL(2,ℤ)) (hγ : γ ∉ grp) :
    ∃ C, Tendsto (fun z => S.F (γ • z)) atImInfty (𝓝 C) ∧
      ∀ z, S.Reg (C - S.F z) := by
  obtain ⟨C,a,b,hC,ha,hf⟩ := S.cap_note γ hγ
  refine ⟨C,tendsto_sub_nhds_zero_iff.mp hf.van, fun z => ?_⟩
  have hm : Key 5 := .inl rfl
  obtain ⟨r,c,he,hr,hv⟩ := S.error_cap hm hC ha hf
  have hv0 : S.veil C = 0 := by
    rcases hr.eq_or_lt with hr|hr
    · exact hv hr.symm
    obtain ⟨w,hw⟩ := ((he.diverges hr).eventually (eventually_gt_atTop 0)).exists
    exact False.elim (hw.ne' (S.error_zero hm _))
  by_contra hn
  apply S.nowhere z
  simpa [hv0] using (S.periodic_veil hn (S.F z)).symm

lemma diagonal (hm : Key m) (z : ℍ) :
    S.riff m z z = (15-m) * S.lamp (S.F z) - 2 * Real.log ‖S.veil (S.F z)‖ := by
  have h := S.error_zero hm z
  rw [error] at h
  linarith

lemma riff_limit (w : ℍ) : Tendsto (fun z => S.riff m z w) atImInfty (𝓝 0) := by
  have h (v : ℍ) : Tendsto (fun z => S.cell z v) atImInfty (𝓝 0) := by
    have hn : S.Reg (-S.F v) := by
      rw [← S.shade_ne', shade_neg, S.shade_ne', eq_true (S.regular v)]
      trivial
    have hf := S.head_note.van.sub_const (S.F v)
    rw [zero_sub] at hf
    have ht := ((S.continuous_lamp hn).tendsto.comp hf).sub_const (S.lamp (S.F v))
    rwa [S.lamp_neg, sub_self] at ht
  simpa [riff] using tendsto_finsetSum Finset.univ (fun (i : Idx m) _ => h (nbr i w))

lemma riff_cap (γ : SL(2,ℤ)) (w : ℍ) :
    ∃ c, Tendsto (fun z => S.riff m (γ • z) w) atImInfty (𝓝 c) := by
  by_cases hγ : γ ∈ grp
  · exact ⟨0,(S.riff_limit w).congr (fun z => S.riff_left ⟨γ,hγ,rfl⟩ w)⟩
  obtain ⟨C,hf,hr⟩ := S.cap_distinct γ hγ
  have h (v) : Tendsto (fun z => S.cell (γ • z) v) atImInfty
      (𝓝 (S.lamp (C - S.F v) - S.lamp (S.F v))) :=
    ((S.continuous_lamp (hr v)).tendsto.comp (hf.sub_const _)).sub_const _
  exact ⟨_,tendsto_finsetSum Finset.univ (fun (i : Idx m) _ => h (nbr i w))⟩

open Classical in
private lemma cell_sings (v w : ℍ) :
    ∃ c, Tendsto (fun z => S.cell z w +
      if Lands w v then Real.log ‖(z:ℂ)-v‖ else 0) (𝓝[≠] v) (𝓝 c) := by
  have hv : Tendsto (fun z : ℍ => (z:ℂ)) (𝓝[≠] v) (𝓝[≠] (v:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨continuous_coe.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz h
    exact hz (isEmbedding_coe.injective h)
  have hf : Tendsto S.F (𝓝[≠] v) (𝓝 (S.F v)) := by
    simpa [comp_def] using (S.tune v).continuousAt.tendsto.comp
      (hv.mono_right nhdsWithin_le_nhds)
  by_cases h : Lands w v
  case neg =>
    simp only [_root_.ite_eq_right h, add_zero]
    have hr := not_not.mp ((S.lands_iff w v).not.mp h)
    exact ⟨_,((S.continuous_lamp hr).tendsto.comp (hf.sub_const _)).sub_const _⟩
  simp_rw [_root_.ite_eq_left h, S.cell_right h]
  let d := 2 * π * ii * S.f v
  have hd : d ≠ 0 := by simp [d, S.f_ne, Real.pi_ne_zero]
  have hp : Tendsto (fun z : ℍ => (S.F z - S.F v) / ((z:ℂ)-v)) (𝓝[≠] v) (𝓝 d) := by
    simpa [comp_def, slope_def_field] using (S.tune v).tendsto_slope.comp hv
  have hin : Tendsto (fun z => S.F z - S.F v) (𝓝[≠] v) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_sub_nhds_zero_iff.mpr hf, (hp.eventually_ne hd).mono
        (fun _ h => (div_ne_zero_iff.mp h).1)⟩
  have ht := ((S.tendsto_lamp.comp hin).sub
    (hp.norm.log (norm_ne_zero_iff.mpr hd))).sub_const (S.lamp (S.F v))
  refine ⟨_,ht.congr' ?_⟩
  filter_upwards [hp.eventually_ne hd] with z hz
  obtain ⟨hz₁,hz₂⟩ := div_ne_zero_iff.mp hz
  simp only [comp_apply, cell]
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hz₁) (norm_ne_zero_iff.mpr hz₂)]
  ring

lemma riff_sings (v) :
    ∃ c, Tendsto (fun z => S.riff m z cm + mass m v * Real.log ‖(z:ℂ)-v‖)
      (𝓝[≠] v) (𝓝 c) := by
  classical
  choose c hc using fun i : Idx m => S.cell_sings v (nbr i cm)
  have hs := tendsto_finsetSum Finset.univ fun i _ => hc i
  refine ⟨_,hs.congr fun z => ?_⟩
  rw [Finset.sum_add_distrib, riff, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mass, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem chime_peals : Peals S.chime where
  invariant _ hγ _ _ := (S.chime_lands ⟨_,hγ,rfl⟩).symm
  harmonic := S.chime_harmonic
  limit := by
    have h := ((S.riff_limit (m := 5) cm).const_mul 7).sub
      ((S.riff_limit (m := 13) cm).const_mul 3)
    rwa [mul_zero, mul_zero, sub_zero] at h
  cap γ := by
    obtain ⟨_,h₁⟩ := S.riff_cap (m := 5) γ cm
    obtain ⟨_,h₂⟩ := S.riff_cap (m := 13) γ cm
    exact ((h₁.const_mul 7).sub (h₂.const_mul 3)).isBigO_one ℝ
  sings v := by
    obtain ⟨_,h₁⟩ := S.riff_sings (m := 5) v
    obtain ⟨_,h₂⟩ := S.riff_sings (m := 13) v
    refine (((h₁.const_mul 7).sub (h₂.const_mul 3)).congr ?_).isBigO_one ℝ
    intro z
    rw [chime, charge]
    ring

theorem chime_cm {H} (h : AtHeight H) : S.chime cm = 4 * H := by
  have hv := congrArg Real.log (S.veil_cm (S.regular cm) S.label)
  rw [show (128:ℝ) = 2^7 by norm_num, Real.log_pow, Real.log_pow] at hv
  rw [chime, S.diagonal (.inl rfl), S.diagonal (.inr rfl)]
  push_cast at *
  linarith [S.lamp_cm (S.regular cm) S.label h]

end Score
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green
