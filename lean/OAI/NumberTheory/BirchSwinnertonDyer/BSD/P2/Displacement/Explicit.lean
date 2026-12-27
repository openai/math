module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Displacement.AtPrimes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Contact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.ArchTime.ArchTime
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr.Law
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Arch

/-!
# Archimedean part; conclusion

Use the digamma integral: after averaging the log-derivative against
the cross spectrum, the digamma kernel is absolutely integrable
jointly in frequency and (positive) time. Thus after integrating
in frequency we can apply finite-group Fourier inversion as for the
prime series; the singularity at time zero causes no residual term
on disjoint seams.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Displacement

open P1 Common _root_.MeasureTheory MeasureTheory Set
open scoped Real

variable {F : Level} {p q : Profile}

lemma mass_infinite (w : IPlace F) :
    F.mass (.infinite w) = (Nat.card (IPlace F) : ℝ)⁻¹ := by
  let v := w.below ℚ
  let V := {w : IPlace F // w.below ℚ = v}
  let := Fintype.ofFinite V
  have he (w' : V) : w'.val.relDegree ℚ = w.localDegree := by
    obtain ⟨σ,e⟩ := IPlace.exists_smul_eq (show w.below ℚ = w'.val.below ℚ from Subsingleton.elim ..)
    rw [← e, IPlace.relDegree_smul, IPlace.relDegree_rat]
  have eq : V ≃ IPlace F := Equiv.subtypeUnivEquiv (fun _ ↦ Subsingleton.elim ..)
  change (w.localDegree : ℝ) / Module.finrank ℚ F = _
  rw [← Nat.card_congr eq, Nat.card_eq_fintype_card, ← v.sum_relDegree F,
    Finset.sum_congr rfl (fun w _ ↦ he w), Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.cast_mul]
  have hw : 0 < (w.localDegree : ℝ) := by exact_mod_cast w.localDegree_pos
  field_simp

namespace Off
variable (h : Off F p q)

/-! ## Infinite part as a positive-time integral -/

private def radial (F : Level) (p q : Profile) (t : ℝ) :=
  idDensity t * wave F p q ⟨t,1⟩ +
    conjDensity t * (archLaw F).expect (fun g ↦ wave F p q ⟨t,g⟩)

include h

private lemma infinite_eq :
    infinitePart F p q = ∫ t in Ioi (0 : ℝ), radial F p q t := by
  let := Fintype.ofFinite (IPlace F)
  have hi (w : IPlace F) := (integrable_gamma_infinite_iff w _).mp
    (h.integrable_front_local (.infinite w))
  rw [infinitePart, tsum_fintype]
  simp only [mass_infinite, integral_gamma_infinite _ (h.integrable_front_local (.infinite _))]
  simp_rw [← Finset.mul_sum]
  have he (w : IPlace F) := integral_add (hi w).1 (hi w).2
  simp_rw [← he]
  rw [← integral_finsetSum, ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
  swap
  · exact fun w _ ↦ (hi w).1.add (hi w).2
  let := nonempty_iPlace F
  have hc : (Fintype.card (IPlace F) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 from by simp [ae_iff]] with t ht
  simp only [front, selector, indicator, mem_Ioi, ht, _root_.ite_false]
  split
  · rw [radial, expect_archLaw]
    simp only [one_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Nat.card_eq_fintype_card, nsmul_eq_mul, ← Finset.mul_sum, smul_eq_mul]
    rw [mul_add, inv_mul_cancel_left₀ hc, mul_left_comm (conjDensity t)]
  · simp

private lemma integrable_log (r : Irr F.G) :
    Integrable (fun y ↦ ‖sheet F p q r y‖ * Real.log (2 + |y|)) := by
  obtain ⟨C,hC,hl⟩ := archLogDeriv_lower
  have hi : Integrable (fun y ↦ sheet F p q r y * archLogDeriv r (P1.center y)) := by
    simp only [sheet, div_mul_eq_mul_div]
    exact ((test h.hq).integrable_arch (test h.hp) r).div_const _
  apply (((hi.norm.div_const (r.d : ℝ)).add
    ((h.integrable_sheet r).norm.mul_const C)).mul_const 2).mono'
  · exact (h.integrable_sheet r).norm.aestronglyMeasurable.mul
      (show Measurable (fun y : ℝ ↦ Real.log (2 + |y|)) from by fun_prop).aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.log_nonneg
      (show 1 ≤ 2 + |y| by linarith [abs_nonneg y]))), Pi.add_apply, norm_mul,
      mul_div_assoc, ← mul_add, mul_assoc]
    have hd : 0 < (r.d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hm := (le_div_iff₀' hd).mpr ((hl F r y).trans (Complex.re_le_norm _))
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

open ArchTime

private lemma spectral_slot (r : Irr F.G) :
    (∫ y, sheet F p q r y * archLogDeriv r (P1.center y)) =
      pulse F p q r 0 * tail r + ∫ t in Ioi (0 : ℝ), beat r (sheet F p q r) t := by
  rw [pulse_zero]; exact pairing (h.integrable_sheet r) (h.integrable_log r) r

private lemma spectral :
    yPair F (p.signalDown F) (q.signalDown F) =
      conductorPair F p q + (∫ t in Ioi (0 : ℝ), ∑ r, beat r (sheet F p q r) t).re := by
  trans (∑ r, ∫ y, sheet F p q r y * archLogDeriv r (P1.center y)).re
  · rw [yPair, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [sheet, div_mul_eq_mul_div, integral_div]
    rw [← Complex.div_ofReal_re]
    push_cast
    rfl
  simp only [h.spectral_slot, Finset.sum_add_distrib, Complex.add_re]
  rw [integral_finsetSum]
  swap
  · exact fun r _ ↦ integrable_beat (h.integrable_sheet r) (h.integrable_log r) r
  congr 1
  simp only [tail, mul_add, ← mul_assoc, Finset.sum_add_distrib]
  simp only [mul_comm (pulse _ _ _ _ 0), ← Finset.sum_mul, h.pulse_cancel, zero_mul, add_zero,
    Complex.re_sum]
  unfold conductorPair
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [div_mul_eq_mul_div]
  simp [mul_div_assoc]

omit h
/-! ## Time slices -/

private def multiplier (F : Level) (r : Irr F.G) (t : ℝ) : ℂ :=
  idDensity t * r.d + conjDensity t * (archLaw F).expect r.char

private lemma multiplier_eq (r : Irr F.G) {t : ℝ} (ht : 0 < t) :
    multiplier F r t = multt r t := by
  unfold multt
  have h₁ : (1 : ℂ) - Complex.exp (-t) ≠ 0 := by
    exact_mod_cast show (1 : ℝ) - Real.exp (-t) ≠ 0 from
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))).ne'
  have h₂ : (1 : ℂ) + Complex.exp (-t) ≠ 0 := by
    exact_mod_cast show (1 : ℝ) + Real.exp (-t) ≠ 0 by positivity
  rw [multiplier, idDensity_of_pos ht, conjDensity, Irr.expect_archLaw, dim]
  push_cast
  rw [show 1 - Complex.exp (-2*t) = (1 - Complex.exp (-t)) * (1 + Complex.exp (-t)) by
    rw [show -2*(t:ℂ) = -t + -t by ring, Complex.exp_add]; ring]
  field_simp
  ring

include h

private lemma beat_eq (r : Irr F.G) {t : ℝ} (ht : 0 < t) :
    beat r (sheet F p q r) t =
      spike t * (r.d * pulse F p q r 0) - multiplier F r t * pulse F p q r t := by
  rw [multiplier_eq r ht, pulse_zero]
  exact ArchTime.beat_eq (h.integrable_sheet r) r ht

private lemma sum_beat {t : ℝ} (ht : 0 < t) :
    (∑ r, beat r (sheet F p q r) t) = -↑(radial F p q t) := by
  simp only [h.beat_eq _ ht, Finset.sum_sub_distrib, ← Finset.mul_sum, h.pulse_cancel, mul_zero,
    zero_sub]
  simp only [radial, multiplier, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h.pulse_dim, h.central (isCentral_archLaw F), Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_mul]

private lemma completion :
    yPair F (p.signalDown F) (q.signalDown F) =
      conductorPair F p q - infinitePart F p q := by
  rw [h.spectral, h.infinite_eq, ← Complex.ofReal_re (∫ t in Ioi (0 : ℝ), radial F p q t),
    ← integral_complex_ofReal, sub_eq_add_neg, ← Complex.neg_re, ← integral_neg]
  congr 2
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ ht ↦ h.sum_beat ht)

private lemma half_final :
    half F p q = pSum F univ (p.signalDown F) (q.signalDown F)
      - yPair F (p.signalDown F) (q.signalDown F) := by
  rw [h.half_eq, h.completion]
  ring

end Off

lemma off_diagonal (hp : p.Phase F) (hq : q.Phase F) (hd : ∀ᵐ x, p x * q x = 0) :
    Integrable (kernel F p q) (volume.prod (gammaTotal F)) ∧
    p.contact q = ∫ z, kernel F p q z ∂volume.prod (gammaTotal F) := by
  have h : Off F p q := ⟨hp,hq,hd⟩
  refine ⟨h.integrable_kernel, ?_⟩
  rw [h.integral_kernel, h.half_final, h.flip.half_final, Profile.contact, cross_eq hp hq]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Displacement
