module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.WeightFrame
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.VerticalGrowth
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Comparison

/-!
# CurvePeriods metric at fixed base
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open OAI.NumberTheory.Transcendence.MumfordTate.Spec Filter GeneralLinearGroup

lemma Reads.det {P : Pairing n} {F D} (d : Reads P F D) (f : P.Positive F) :
    ‖(D⁻¹.val).det‖ ^ 2 = ‖P.Q.det‖ := by
  have e : P.H F = (D⁻¹.val)ᴴ * D⁻¹.val :=
    calc
      _ = (D⁻¹.val)ᴴ * (D.valᴴ * P.H F * D.val) * D⁻¹.val := by
        rw [← mul_assoc,← mul_assoc,← conjTranspose_mul,Units.mul_inv,
          conjTranspose_one,one_mul,mul_assoc,Units.mul_inv,mul_one]
      _ = _ := by rw [d,mul_one]
  rw [← f.H_det,e,det_mul,det_conjTranspose,norm_mul,norm_star,sq]

private lemma compact_inverse (c d : ℝ) (hd : 0 < d) :
    ∃ L : ℝ, ∀ M : GL n ℂ, ‖M.val‖ ≤ c → ‖M.val.det‖^2 = d → both M ≤ L := by
  have k : IsCompact (Metric.closedBall (0:Mat n) c ∩ {M | ‖M.det‖^2 = d}) :=
    (isCompact_closedBall ..).inter_right (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨L,h⟩ := k.exists_bound_of_continuousOn (f := fun M => M⁻¹) (fun M hM =>
    (continuousAt_matrix_inv M (by
      rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv by funext; simp]
      apply continuousAt_inv₀
      intro z
      have := hM.2
      change ‖M.det‖^2 = d at this
      rw [z,norm_zero,sq,zero_mul] at this
      exact hd.ne this)).continuousWithinAt)
  refine ⟨max c L, fun M hm hd => max_le_max hm ?_⟩
  simpa using h M.val ⟨by simpa,hd⟩

omit [DecidableEq n] in
private lemma qbound (x : n → ℂ) (Q : Mat n) (d : ℝ) :
    quad ((d:ℂ) • x) Q ≤ d^2 * ‖star x ⬝ᵥ Q *ᵥ x‖ := by
  change Complex.re _ ≤ _
  refine (Complex.re_le_norm _).trans ?_
  rw [star_smul, mulVec_smul, smul_dotProduct,dotProduct_smul,
    norm_smul,norm_smul,norm_star,Complex.norm_real,Real.norm_eq_abs,
    ← mul_assoc,← sq,sq_abs]

variable [Tangent.Current] {b : NearbyMark B} {V : PeriodVariation B n} {c : BoundaryVariation b V}
variable {h : n → ℤ} {R : GL n ℚ}

lemma WeightBasis.delta (l : WeightBasis c h R) {t : ℝ} (tpos : 0 < t) :
    ∃ Δ : GL n ℝ,
      Δ.val = diagonal (fun i => t ^ (((V.w : ℝ) - h i)/2)) ∧
      (complexify Δ).val.det = 1 := by
  have d : (diagonal (fun i => t ^ (((V.w : ℝ) - h i)/2))).det = 1 := by
    rw [det_diagonal, ← Real.rpow_sum_of_pos tpos, ← Finset.sum_div]
    rw [show ∑ i, ((V.w : ℝ) - h i) = 0 by exact_mod_cast l.sum, zero_div,Real.rpow_zero]
  obtain ⟨Δ,e⟩ := (isUnit_iff_isUnit_det _).mpr (d.symm ▸ isUnit_one)
  refine ⟨Δ,e,?_⟩
  change ((algebraMap ℝ ℂ).mapMatrix Δ.val).det = 1
  rw [← RingHom.map_det,e,d,map_one]

lemma WeightBasis.facet (l : WeightBasis c h R) (hv : V.Good) {Z : Set B.D.Mark} (z : Z.Finite) :
    ∃ L : ℝ, ∀ᶠ t in atTop, ∃ Δ : GL n ℝ,
      Δ.val = diagonal (fun i => t ^ (((V.w : ℝ) - h i)/2)) ∧
      ∀ y ∈ Z, both (complexify
        ((gauge b V y t)⁻¹ * (map (algebraMap ℚ ℝ) R * Δ))) ≤ L := by
  let S := map (algebraMap ℚ ℂ) R
  have s : complexify (map (algebraMap ℚ ℝ) R) = S := by
    ext; simp [complexify,GeneralLinearGroup.map,S]
  have := z.to_subtype
  choose K bound using fun j : Z × n => c.carat hv j.1 (l.col j.2)
  obtain ⟨u,hu⟩ := (Set.finite_range K).bddAbove
  have d (M : Mat n) (e : IsUnit M) : 0 < ‖M.det‖ :=
    norm_pos_iff.mpr ((isUnit_iff_isUnit_det _).mp e).ne_zero
  obtain ⟨L,hl⟩ := compact_inverse (n := n) (Real.sqrt u) _
    (mul_pos (d _ V.vine.pair.isUnit) (pow_pos (d _ S.isUnit) 2))
  refine ⟨L, ?_⟩
  filter_upwards [eventually_all.mpr bound, eventually_gt_atTop 0] with t ht tp
  obtain ⟨Δ,delta,det⟩ := l.delta tp
  refine ⟨Δ,delta,fun y hy => ?_⟩
  rw [map_mul,map_inv,map_mul,s]
  have r := gauge_reads b hv y t
  refine hl _ (r.columns (Real.sqrt_nonneg _) ?_) ?_

  · intro i
    let v := t ^ (((V.w : ℝ) - h i)/2)
    have col : (S * complexify Δ).val.col i = (v:ℂ) • S.val.col i := by
      change (S.val * Δ.val.map (algebraMap ℝ ℂ)).col i = _
      rw [delta, diagonal_map (map_zero (algebraMap ℝ ℂ))]
      ext j; simp [Matrix.col,mul_comm,v]
    rw [col]
    refine (qbound ..).trans <| (mul_le_mul_of_nonneg_left (ht (⟨y,hy⟩,i)) (sq_nonneg _)).trans ?_
    change v^2 * (_ * t^(h i - V.w)) ≤ _
    rw [mul_left_comm, ← Real.rpow_intCast, ← Real.rpow_mul_natCast tp.le,
      ← Real.rpow_add tp]
    push_cast
    rw [show ((V.w : ℝ) - h i)/2*2 + (h i - (V.w:ℝ)) = 0 by ring,Real.rpow_zero,mul_one]
    exact (hu (Set.mem_range_self _)).trans (by
      rcases le_total u 0 with e|e
      · exact e.trans (sq_nonneg _)
      · exact (Real.sq_sqrt e).ge)
  · rw [Units.val_mul, Units.val_mul, det_mul, det_mul, det,mul_one,norm_mul,mul_pow,
      r.det (hv.vine_anti _).1]

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
