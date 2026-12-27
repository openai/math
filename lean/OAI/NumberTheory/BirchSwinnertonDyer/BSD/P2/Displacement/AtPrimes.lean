module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Displacement.Half
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Places
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.ArtinConductor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr.Law

/-!
# Front integrals at finite places

Compute the oriented part at finite places. Positive exponents
give the prime series; exponent zero gives precisely the (negative)
conductor term since the wave at the origin vanishes, so the local
codimension acts as minus the corresponding ramification average.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Displacement

open P1 Common _root_.MeasureTheory MeasureTheory Set

variable {F : Level} {p q : Profile}

lemma mass_finite {l : Nat.Primes} (w : AbovePrime F l) :
    F.mass (.finite w.val) = (Nat.card (AbovePrime F l) : ℝ)⁻¹ :=
  degWeight_above w

variable (F p q)

def conductorPair :=
  ∑ r : Irr F.G, r.artin.logConductor * ((pulse F p q r 0).re / 2)

def finitePart (l : Nat.Primes) :=
  ∑ v : AbovePrime F l, F.mass (.finite v.val) *
    ∫ y, front F p q y ∂gamma F (.finite v.val)

namespace Off

variable {F p q} (h : Off F p q)

private def band (F : Level) (p q : Profile) (v : FPlace F) (j : ℤ) :=
  ∫ y, front F p q y ∂atomBand v j

include h

private lemma hasSum_band (v : FPlace F) :
    HasSum (band F p q v) (∫ y, front F p q y ∂gamma F (.finite v)) :=
  hasSum_integral_measure (μ := atomBand v) (h.integrable_front_local (.finite v))

private lemma band_eq [Fintype F.G] (v : FPlace F) (j) :
    band F p q v j =
      ∑ g, weight v j g *
        (selector (j * Real.log v.p) * wave F p q ⟨j * Real.log v.p, g⟩) := by
  have hi : Integrable (front F p q) (atomBand v j) :=
    (h.integrable_front_local (.finite v)).mono_measure (Measure.le_sum (atomBand v) j)
  rw [band, atomBand]
  unfold atomBand at hi
  rw [← (hasSum_integral_measure hi).tsum_eq, tsum_fintype]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (weight_nonneg ..),
    front, smul_eq_mul]
  rfl

private lemma band_neg (v : FPlace F) {j : ℤ} (hj : j < 0) : band F p q v j = 0 := by
  let := Fintype.ofFinite F.G
  have ht : j * Real.log v.p < 0 :=
    mul_neg_of_neg_of_pos (by exact_mod_cast hj) (log_prime_pos _)
  simp [h.band_eq, selector, ht.ne, not_lt_of_ge ht.le]

private lemma band_pos (v : FPlace F) {j : ℤ} (hj : 0 < j) :
    band F p q v j = Real.log v.p *
      (v.frobDist ℚ j).expect (fun g ↦ wave F p q ⟨j * Real.log v.p, g⟩) := by
  let := Fintype.ofFinite F.G
  have ht : 0 < j * Real.log v.p :=
    mul_pos (by exact_mod_cast hj) (log_prime_pos _)
  rw [h.band_eq, Law.expect_eq]
  simp only [selector, _root_.ite_eq_right ht.ne', _root_.ite_eq_left ht, one_mul, weight, _root_.ite_eq_right hj.ne',
    min_eq_left (Real.one_le_exp_iff.mpr ht.le), mul_one, mul_assoc, smul_eq_mul, Finset.mul_sum]

private lemma band_zero (v : FPlace F) :
    IntegrableOn
      (fun u ↦ (v.ramDist ℚ u).expect (fun g ↦ wave F p q ⟨0,g⟩))
      (Ioi (-1 : ℝ)) ∧
    band F p q v 0 = Real.log v.p / 2 *
      ∫ u in Ioi (-1 : ℝ), (v.ramDist ℚ u).expect (fun g ↦ wave F p q ⟨0,g⟩) := by
  let := Fintype.ofFinite F.G
  simp only [h.band_eq, Int.cast_zero, zero_mul, Law.expect_eq, smul_eq_mul]
  have hz : wave F p q ⟨0,1⟩ = 0 := h.wave_one
  have hi (g) (_ : g ∈ Finset.univ) :
      Integrable (fun u ↦ v.ramDist ℚ u g * wave F p q ⟨0,g⟩)
        (volume.restrict (Ioi (-1 : ℝ))) := by
    by_cases hg : g = 1
    · simp [hg,hz]
    exact (integrableOn_ramDist v hg).integrable.mul_const _
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [integral_mul_const, weight, selector, _root_.ite_eq_left rfl, _root_.ite_eq_left rfl]
  split
  · subst g; simp [hz]
  · ring

private lemma ram (l : Nat.Primes) (u : ℝ) :
    (ramLaw F l u).expect (fun g ↦ wave F p q ⟨0,g⟩) =
      -∑ r : Irr F.G, r.artin.codim (ratPlace l) u * (pulse F p q r 0).re := by
  have he := h.central (isCentral_ramLaw F l u) 0
  simp_rw [Irr.expect_ramLaw, sub_mul] at he
  rw [Finset.sum_sub_distrib, h.pulse_cancel, zero_sub] at he
  rw [← Complex.ofReal_re ((ramLaw F l u).expect _), ← he]
  simp only [Complex.neg_re, Complex.re_sum, Complex.re_ofReal_mul]

private def batch (F : Level) (p q : Profile) (l : Nat.Primes) (j : ℤ) :=
  ∑ v : AbovePrime F l, F.mass (.finite v.val) * band F p q v.val j

private lemma batch_pos (l : Nat.Primes) (j : ℕ+) :
    batch F p q l j = pCorr F (l,j) (p.signalDown F) (q.signalDown F) := by
  rw [batch, pCorr_wave, expect_frobLaw, smul_eq_mul]
  have hj : 0 < (j : ℤ) := by exact_mod_cast j.pos
  simp only [h.band_pos _ hj, mass_finite, place_above, primeTime, Int.cast_natCast, Finset.mul_sum,
    mul_left_comm (Real.log _)]

private lemma batch_zero (l : Nat.Primes) :
    batch F p q l 0 =
      -∑ r : Irr F.G, Real.log l * r.artin.conductorExp (ratPlace l) *
        ((pulse F p q r 0).re / 2) := by
  trans Real.log l / 2 * ∫ u in Ioi (-1 : ℝ),
    (ramLaw F l u).expect (fun g ↦ wave F p q ⟨0,g⟩)
  · unfold batch
    simp only [(h.band_zero _).2, expect_ramLaw, mass_finite, place_above, smul_eq_mul]
    rw [integral_const_mul, integral_finsetSum]
    · simp only [Finset.mul_sum, mul_left_comm (Real.log l / 2)]
    · exact fun v _ ↦ (h.band_zero _).1
  simp_rw [h.ram]
  rw [integral_neg, integral_finsetSum, mul_neg, Finset.mul_sum]
  · congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_mul_const, ArtinRep.conductorExp]
    ring
  · exact fun r _ ↦ (r.artin.integrableOn_codim _).integrable.mul_const _

private lemma hasSum_batch_zero :
    HasSum (fun l ↦ batch F p q l 0) (-conductorPair F p q) := by
  have hc (r : Irr F.G) : HasSum (fun l : Nat.Primes ↦ Real.log l * r.artin.conductorExp (ratPlace l))
      r.artin.logConductor := r.artin.hasSum_logConductor
  exact HasSum.congr_fun (hasSum_sum (fun r (_ : r ∈ Finset.univ) ↦
    (hc r).mul_right ((pulse F p q r 0).re / 2))).neg h.batch_zero

private lemma finitePart_eq (l) :
    finitePart F p q l =
      (∑' j, pCorr F (l,j) (p.signalDown F) (q.signalDown F)) + batch F p q l 0 := by
  have hs : HasSum (batch F p q l) (finitePart F p q l) :=
    hasSum_sum fun v _ ↦ (h.hasSum_band _).mul_left _
  have hi : Function.Injective (fun j : ℕ+ ↦ (j : ℤ)) := fun _ _ hj ↦
    Subtype.ext (Int.ofNat_inj.mp hj)
  rw [← hs.tsum_eq, hs.summable.tsum_eq_add_tsum_ite 0, add_comm, ← hi.tsum_eq]
  · congr 1
    refine tsum_congr fun j ↦ ?_
    rw [_root_.ite_eq_right (by exact_mod_cast j.pos.ne'), h.batch_pos]
  · intro j hj
    have hj' : 0 < j := by
      by_contra! he
      rcases he.eq_or_lt with rfl | hneg
      · exact hj (by simp)
      · exact hj (by simp [batch, h.band_neg _ hneg])
    exact ⟨⟨j.toNat, by omega⟩, Int.toNat_of_nonneg hj'.le⟩

lemma tsum_finitePart :
    (∑' l, finitePart F p q l) =
      pSum F univ (p.signalDown F) (q.signalDown F) - conductorPair F p q := by
  have hs := (test h.hp).summable_pCorr (test h.hq)
  rw [pSum_univ, hs.tsum_prod, sub_eq_add_neg]
  exact (HasSum.congr_fun (hs.prod.hasSum.add h.hasSum_batch_zero) h.finitePart_eq).tsum_eq

end Off

def infinitePart :=
  ∑' v : IPlace F, F.mass (.infinite v) * ∫ y, front F p q y ∂gamma F (.infinite v)

private lemma split_places {f : Place F → ℝ} (hf : Summable f) :
    (∑' w, f w) =
      (∑' l, ∑ v : AbovePrime F l, f (.finite v)) + ∑' w, f (.infinite w) := by
  let e : FPlace F ⊕ IPlace F ≃ Place F :=
    ⟨Sum.elim Place.finite Place.infinite, fun
      | .finite v => .inl v
      | .infinite v => .inr v, by rintro (_|_) <;> rfl, by rintro (_|_) <;> rfl⟩
  have hs := e.summable_iff.mpr hf
  have hl := hs.comp_injective Sum.inl_injective
  rw [← e.tsum_eq f]
  refine (hl.tsum_sum (hs.comp_injective Sum.inr_injective)).trans ?_
  exact congrArg (· + ∑' w, f (.infinite w)) (tsum_places hl)

variable {F p q}

lemma Off.half_split (h : Off F p q) :
    half F p q = (∑' l, finitePart F p q l) + infinitePart F p q := by
  have hs := hasSum_integral_gammaTotal F h.integrable_front
  rw [half, ← hs.tsum_eq, split_places F hs.summable]
  rfl

lemma Off.half_eq (h : Off F p q) :
    half F p q =
      pSum F univ (p.signalDown F) (q.signalDown F) - conductorPair F p q + infinitePart F p q := by
  rw [h.half_split, h.tsum_finitePart]

/-! ## Forward contributions -/

structure Forward (F : Level) (p q : Profile) : Prop extends Off F p q where
  forward : ∀ y : F.Time, y.t ≤ 0 → wave F p q y = 0

namespace Forward

variable (h : Forward F p q)
include h

lemma front_eq : front F p q = wave F p q := by
  funext y
  rcases le_or_gt y.t 0 with hy|hy
  · rw [front, h.forward y hy, mul_zero]
  simp [front, selector, hy, hy.ne']

lemma band_rev (l : Nat.Primes) (j : ℕ) : primeBand F l j q p = 0 := by
  apply primeBand_wave_zero
  intro g
  rw [← inv_inv (⟨_,g⟩ : F.Time), Off.wave_inv, h.forward, mul_zero]
  rw [TimeType.inv_t, neg_nonpos]
  exact mul_nonneg (by positivity) (log_prime_pos _).le

lemma finitePart_eq (l : Nat.Primes) :
    finitePart F p q l = primeSum F l univ p q := by
  rw [h.toOff.finitePart_eq, primeSum_univ]
  have hz (g) : wave F p q ⟨0,g⟩ = 0 := h.forward _ le_rfl
  have hb : Off.batch F p q l 0 = 0 := by
    simp [Off.batch, (h.toOff.band_zero _).2, hz]
  simp only [pCorr_band, hb, add_zero, h.band_rev]

end Forward

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Displacement
