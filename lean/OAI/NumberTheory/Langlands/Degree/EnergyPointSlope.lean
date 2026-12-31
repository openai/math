module

public import OAI.NumberTheory.Langlands.Degree.GradingFacts
public import OAI.NumberTheory.Langlands.FlagChain.FuelTangent
public import OAI.NumberTheory.Langlands.Concave.MoreauSlope

/-!
# Slope at a grid point
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped ENNReal NNReal
open _root_.MeasureTheory Set

namespace Degree

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (D : Degree L)

variable (hD : D.hn.L2)

include hD

theorem minus_constant (t : ℝ) {Y} (hy : Y ∈ D.potential.dom) :
    D.potential Y - t * D.total ≤ dist D.hn2 0 * dist (Score2.constant t) Y := by
  let X : Score2 L := .constant t
  have e : pairing X D.hn2 = t * D.total := by
    rw [X.pairing_eq, D.hn2_eq hD, show X.toScore = .constant t from rfl,
      Score.constant_pair, D.mean_hn]
  rw [← e, dist_comm _ Y,mul_comm]
  exact (sub_le_sub_right ((D.potential_le_pairing hD hy).trans_eq (pairing_comm ..)) _).trans
    (le_of_abs_le (abs_pairing_sub_le ..))

variable {n : ℕ} (C : FlagChain L n) {s : Fin n → ℝ} {b : ℝ}

/-- Grading plus the HN majorant on each cell and Cauchy–Schwarz. -/
theorem slope_of_grid (hs : Antitone s) (hb : 0 ≤ b)
    (hg : D.gridEnergy C ≤ ENNReal.ofReal (b ^ 2)) :
    D.potential.SlopeLe (C.point s) b := by
  have r := (D.grid_lt_iff C).mp (hg.trans_lt ENNReal.ofReal_lt_top)
  have f k := (r k).finite
  let a i := dist (D.slice' (C.le i)).hn2 0
  have la : ∑ i, a i ^ 2 ≤ b ^ 2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg
    rw [D.gridEnergy_eq C f, ENNReal.toReal_sum (fun i _ =>
      (energy_ne_top _).mpr (D.chain_l2 C r i)),ENNReal.toReal_ofReal (sq_nonneg _)] at h
    exact (Finset.sum_congr rfl fun i _ =>
      (energy_toReal_dist _ (D.chain_l2 C r i)).symm).le.trans h
  have g := D.gradingFacts C hD
  refine ⟨g.point_mem f hs,hb,fun Y hy => ?_⟩
  refine (sub_le_sub_right (g.grade_le r hy) _).trans ?_
  rw [g.point_val f hs, ← Finset.sum_sub_distrib]
  let d i := dist ((C.point s).slice2 (C.le i)) (Y.slice2 (C.le i))
  have cell i :
      (D.slice' (C.le i)).potential (Y.slice2 (C.le i)) - s i * (D.slice' (C.le i)).total ≤
        a i * d i := by
    unfold d
    rw [C.slice2_point hs]
    exact minus_constant _ (D.chain_l2 C r i) _ (g.grade_mem r hy i)
  refine (Finset.sum_le_sum fun i _ => cell i).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,C.dist_sq_sum_slice _ _ (C.aligned_point s)]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ a d).trans
    (mul_le_mul_of_nonneg_right la (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem slope_dilate {X} (h : D.potential.SlopeLe X b) {a : ℝ} (ha : 0 < a) :
    D.potential.SlopeLe (X.scale a) b := by
  refine ⟨(D.potential_dilate_dom hD X ha).mpr h.mem, h.nonneg,fun Y hy => ?_⟩
  let Z := Y.scale a⁻¹
  have hz := (D.potential_dilate_dom hD Y (inv_pos.mpr ha)).mpr hy
  have e : Z.scale a = Y := by
    unfold Z
    rw [← Score2.dilate_eq, ← Score2.dilate_eq,dilate_dilate _ ha.le (by positivity),
      mul_inv_cancel₀ ha.ne', one_dilate]
  rw [← e,D.potential_dilate hD Z ha.le,D.potential_dilate hD X ha.le,
    ← Score2.dilate_eq,← Score2.dilate_eq,dist_dilate _ _ ha.le,
    mul_left_comm, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (h.le hz) ha.le

theorem energy_tilt_bound {X} (h : D.potential.SlopeLe X b) :
    (D + X.degree).energy.toReal - (2 * D.potential X + dist X 0 ^ 2) ≤ b ^ 2 := by
  have e := (D.potentialFacts hD).moreau (t := 1) zero_lt_one X
  rw [NNReal.coe_one,mul_one,one_smul] at e
  linarith [h.M_le zero_lt_one]

omit hD in
private theorem fuel_bonus (hs : Antitone s) {a : ℝ} (ha : 0 ≤ a) :
    fuel D.rawP (fun x => D.rawD x + a * C.bonus s x) =
      (D + ((C.point s).scale a).degree).energy := by
  let Z := (C.point s).scale a
  have p : (D + Z.degree).rawP = D.rawP :=
    funext fun x => propext (D.tilt_finite Z x)
  rw [energy_eq_fuel,p]
  refine fuel_congr D.top_ne_bot fun x hx => ?_
  unfold rawD
  rw [add_apply, ← D.coe_of_ne_bot hx,Score.degree_apply Z.l2.l1,← EReal.coe_add,
    EReal.toReal_coe,EReal.toReal_coe]
  unfold Z
  rw [Score2.toScore_scale,Score.scale_pair _ _ ha,C.pair_point_ind hs]

open _root_.Filter

/-- Sharpness: grid energy is a large-gap tilt limit, bounded using
a unit Moreau step at the dilated score. -/
theorem grid_of_slope (hs : StrictAnti s) (h : D.potential.SlopeLe (C.point s) b) :
    D.gridEnergy C ≤ ENNReal.ofReal (b ^ 2) := by
  have f := ((D.gradingFacts C hD).mem_point hs).mp h.mem
  rw [D.gridEnergy_fuel C f,← EReal.coe_ennreal_le_coe_ennreal_iff,
    EReal.coe_ennreal_ofReal,max_eq_left (sq_nonneg b)]
  refine le_of_tendsto (C.fuel_tangent D.goodRaw f hs) ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  let Z := (C.point s).scale a
  let E := D + Z.degree
  have n : dist (C.point s) 0 ^ 2 = C.normSq s := by
    rw [← pairing_self, Score2.pairing_eq,C.pair_point_self hs.antitone]
  have r : 2*a * C.readout D.rawD s + a^2 * C.normSq s =
      2 * D.potential Z + dist Z 0 ^ 2 := by
    unfold Z
    rw [D.potential_dilate hD _ ha.le,(D.chain_point C hD f hs.antitone).2,
      ← Score2.dilate_eq,dist_dilate_zero _ ha.le,mul_pow,n]
    ring
  rw [D.fuel_bonus C hs.antitone ha.le, r]
  have l : E.energy ≠ ⊤ := E.energy_ne_top.mpr (D.tilt_l2 hD Z)
  change (E.energy : EReal) - _ ≤ _
  have q : (E.energy : EReal) = ↑E.energy.toReal := by
    conv_lhs => rw [← ENNReal.ofReal_toReal l,
      EReal.coe_ennreal_ofReal,max_eq_left ENNReal.toReal_nonneg]
  rw [q,← EReal.coe_sub,EReal.coe_le_coe_iff]
  exact D.energy_tilt_bound hD (D.slope_dilate hD h ha)

end Degree

end OAI.NumberTheory.Langlands
