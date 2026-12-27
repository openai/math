module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Mixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PrimeAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Phase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Correlation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LawAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.BV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Difference

/-!
# Weil formula at level F

Relate kernel and prime bands to mixed terms in the explicit formula.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Displacement

open P1 Common MeasureTheory Set

variable {F : Level} {p q : Profile}

lemma test (hp : p.Phase F) : BVTest (p.signalDown F) :=
  hp.bv.test_balDown hp.compact F

lemma mass_mu (hp : p.AtLevel F) : mass (p.signalDown F) (-1/2) = p.mu := by
  let := Fintype.ofFinite F.G
  rw [mass_def, Nat.card_eq_fintype_card, hp.mu_eq,
    TimeType.integral_eq_sum (p.integrable_down F)]
  have e (x : ℝ) : -1/2*x + x/2 = 0 := by ring
  simp only [Profile.signalDown, ← mul_assoc, ← Real.exp_add, e, Real.exp_zero, one_mul, smul_eq_mul]

lemma mass_nu (hp : p.AtLevel F) : mass (p.signalDown F) (1/2) = p.nu := by
  let := Fintype.ofFinite F.G
  rw [mass_def, Nat.card_eq_fintype_card, hp.nu_eq,
    TimeType.integral_eq_sum (p.integrable_R_down F)]
  have e (x : ℝ) : 1/2*x + x/2 = x := by ring
  simp only [Profile.signalDown, ← mul_assoc, ← Real.exp_add, e, TimeType.R, smul_eq_mul]

lemma cross_eq (hp : p.Phase F) (hq : q.Phase F) :
    p.cross q = p.mu * q.nu + q.mu * p.nu
      + yPair F (p.signalDown F) (q.signalDown F)
      + yPair F (q.signalDown F) (p.signalDown F)
      - pSum F univ (p.signalDown F) (q.signalDown F)
      - pSum F univ (q.signalDown F) (p.signalDown F) := by
  rw [Profile.cross, (hp.level.add hq.level).energy_eq_spectral,
    hp.level.energy_eq_spectral, hq.level.energy_eq_spectral,
    Profile.signalDown_add, spectralEnergy_eq_weil, spectralEnergy_eq_weil, spectralEnergy_eq_weil,
    (test hp).mixed_formula (test hq), mass_nu hp.level, mass_nu hq.level,
    mass_mu hp.level, mass_mu hq.level]
  ring

section
variable (F) (p q : Profile)

lemma corr_wave {L : Law F.G} (hL : L.IsCentral) (t : ℝ) :
    Real.exp (-t/2) * corr L (p.signalDown F) (q.signalDown F) t =
      L.expect (fun g ↦ wave F p q ⟨t,g⟩) := by
  let := Fintype.ofFinite F.G
  rw [corr_eq_right hL]
  simp only [wave, Law.uniform_apply, Nat.card_eq_fintype_card,
    TimeType.integral_eq_sum (wave_integrable F p q _), Law.expect_eq,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm]
  congr 1
  rw [mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have he : (⟨x,i⟩ : F.Time).R = Real.exp (-t/2) * Real.exp (x/2) * Real.exp ((x+t)/2) := by
    rw [← Real.exp_add, ← Real.exp_add, show -t/2 + x/2 + (x+t)/2 = x by ring]
    rfl
  dsimp only
  rw [Profile.signalDown, Profile.signalDown, he,
    show (⟨x,i⟩ : F.Time) * ⟨t,g⟩ = ⟨x+t,i*g⟩ from rfl]
  ring

lemma pCorr_wave (j : PrimeIndex) :
    pCorr F j (p.signalDown F) (q.signalDown F) =
      Real.log j.1 * (frobLaw F j.1 j.2).expect (fun g ↦ wave F p q ⟨primeTime j,g⟩) := by
  rw [pCorr, primeWeight, mul_assoc, corr_wave F p q (isCentral_frobLaw _ _ _)]

lemma pCorr_band (j : PrimeIndex) :
    pCorr F j (p.signalDown F) (q.signalDown F) = primeBand F j.1 j.2 p q := by
  rw [pCorr_wave]; rfl

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Displacement
