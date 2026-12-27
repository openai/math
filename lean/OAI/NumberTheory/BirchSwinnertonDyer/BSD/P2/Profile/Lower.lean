module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.EnergyLower

/-!
# On compact support, the packet detects any BV profile up to a.e. equality
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile

open MeasureTheory P1

variable {p q : Profile} {F : Level}

private lemma integrable_bal_pow_two (p : Profile) : Integrable (fun z ↦ p.bal z ^ 2) := by
  obtain ⟨C,hC⟩ := p.bounded_bal
  exact (p.integrable_bal.abs.const_mul C).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun z ↦ by
      simpa [pow_two] using mul_le_mul_of_nonneg_right (hC z) (abs_nonneg (p.bal z)))

lemma AtLevel.l2Sq_eq (hp : p.AtLevel F) :
    l2Sq (p.signalDown F) = ∫ z, p.bal z ^ 2 := by
  have hr : MeasurePreserving F.resTime volume volume :=
    TimeType.measurePreserving_map _ F.continuous_res F.surjective_res
  have hi : Integrable (fun z ↦ p.balDown F z ^ 2) := by
    rw [← hr.integrable_comp (by fun_prop)]
    simpa [Function.comp_def,hp.balDown_resTime] using integrable_bal_pow_two p
  let := Fintype.ofFinite F.G
  have he := (integral_res F hi.aestronglyMeasurable).trans (TimeType.integral_eq_sum hi)
  simp only [hp.balDown_resTime] at he
  rw [he, l2Sq_def_real, Nat.card_eq_fintype_card]
  rfl

theorem energy_lower {L : ℝ} (hL : 0 < L) :
    ∃ c > 0, ∀ p : Profile, p.BV → ∀ a,
      (∀ z, p z ≠ 0 → z.t ∈ Set.Icc a (a+L)) →
      c * (∫ z, p.bal z ^ 2) ≤ p.energy := by
  obtain ⟨c,hc,h⟩ := spectralEnergy_lower hL
  refine ⟨c,hc,fun p hp a hs ↦ ?_⟩
  obtain ⟨F,hF⟩ := p.level
  have hs' : p.Compact := ⟨max |a| |a+L|, fun z hz ↦
    abs_le_max_abs_abs (hs z hz).1 (hs z hz).2⟩
  rw [hF.energy_eq_spectral, ← hF.l2Sq_eq]
  refine h F _ (hp.test_balDown hs' F) a (fun g t ht ↦ ?_)
  exact hs (F.liftTime ⟨t,g⟩) (fun e ↦ ht (by simp [signalDown,down,e]))

lemma BV.ae_zero_of_energy_eq_zero (hp : p.BV) (hc : p.Compact) (he : p.energy = 0) :
    p.toFun =ᵐ[volume] 0 := by
  obtain ⟨R,hR⟩ := hc
  obtain ⟨c,hc,h⟩ := energy_lower (L := 2*|R|+1) (by positivity)
  have h' := h p hp (-|R|) (fun z hz ↦ by
    have := abs_le.mp ((hR z hz).trans (le_abs_self R))
    exact ⟨this.1, by linarith [this.2]⟩)
  rw [he, ← mul_zero c] at h'
  have h0 := le_antisymm ((mul_le_mul_iff_right₀ hc).mp h')
    (integral_nonneg fun _ ↦ sq_nonneg _)
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (integrable_bal_pow_two p)).mp h0
  filter_upwards [ha] with z hz
  simpa [bal] using hz

theorem BV.isNull_sub_iff_ae (hp : p.BV) (hq : q.BV)
    (hcp : p.Compact) (hcq : q.Compact) :
    (p-q).IsNull ↔ p.toFun =ᵐ[volume] q.toFun := by
  refine ⟨fun he ↦ ?_, isNull_sub_of_ae⟩
  filter_upwards [(hp.sub hq).ae_zero_of_energy_eq_zero (hcp.sub hcq) he.energy_eq_zero]
    with z hz using sub_eq_zero.mp hz

lemma BV.energy_pos (hp : p.BV) (hc : p.Compact) (hm : 0 < p.mu) :
    0 < p.energy := by
  refine p.energy_nonneg.lt_of_ne (fun e ↦ hm.ne' ?_)
  rw [mu, integral_congr_ae (hp.ae_zero_of_energy_eq_zero hc e.symm)]
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile
