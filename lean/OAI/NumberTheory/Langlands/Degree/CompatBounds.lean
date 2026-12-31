module

public import OAI.NumberTheory.Langlands.Degree.CompatDefs
public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.ConeDefs
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.LovaszMajorant

/-!
Characterization and energy bounds for `Degree.prox`, by homogeneous
Lovász majorants. Here write `pairing` for the metric cone pairing,
equal to `Score.pair`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

open scoped ENNReal NNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable (D : Degree L) (h : D.hn.L2) (X Y : Score2 L)

theorem lovasz_pairing : X.degree.lovasz Y = ↑(pairing X Y) := by
  rw [Score2.pairing_eq, Score.lovasz_degree X.l2.l1 (X.l2.pairable Y.l2)]

theorem pairing_degree_l2 : X.degree.hn.L2 := by
  rw [Score.hn_degree X.l2.l1]; exact X.l2

section

include h

theorem hn_l2_add {E : Degree L} (h' : E.hn.L2) :
    (D + E).hn.L2 := (D.l2_hn_add_bound h h').1

theorem lovasz_add_l2 {E : Degree L} (h' : E.hn.L2) (X : Score2 L) :
    (D + E).lovasz X = D.lovasz X + E.lovasz X :=
  lovasz_add (D.admissible_of_l2 h X.l2) (E.admissible_of_l2 h' X.l2)

theorem lovasz_le_pairing : D.lovasz X ≤ ↑(pairing D.hn2 X) := by
  rw [Score2.pairing_eq, D.hn2_eq h]
  exact D.lovasz_le_pair h X.l2

theorem lovasz_hn2 :
    D.lovasz D.hn2 = ↑(dist D.hn2 0 ^ 2 : ℝ) := by
  rw [← pairing_self, Score2.pairing_eq, D.hn2_eq h, D.lovasz_hn h]

theorem energy_toReal_dist :
    D.energy.toReal = dist D.hn2 0 ^ 2 := by
  rw [← pairing_self, Score2.pairing_eq, D.hn2_eq h, energy_real,
    Score.pair_self_eq_integral]

theorem lovasz_quadratic_gap :
    D.lovasz X ≤
      ↑((D.energy.toReal + dist X 0 ^ 2 - dist D.hn2 X ^ 2) / 2 : ℝ) := by
  rw [D.energy_toReal_dist h]
  exact D.lovasz_le_pairing h X

theorem tilt_l2 : (D + X.degree).hn.L2 :=
  D.hn_l2_add h (pairing_degree_l2 X)

end

private theorem tilted_ineq (htilt : (D + X.degree).hn.L2)
    (hy : D.Admissible Y) :
    D.lovasz Y + ↑(pairing X Y) ≤ ↑(pairing (D.prox X) Y) := by
  rw [← lovasz_pairing, ← lovasz_add hy (X.degree.admissible_of_l2 (pairing_degree_l2 X) Y.l2)]
  exact (D + X.degree).lovasz_le_pairing htilt Y

theorem linear_of_tilt (htilt : (D + X.degree).hn.L2) :
    D.hn.L2 ∧ D.hn.d2 0 ≤ dist (D.prox X) X := by
  rw [← D.linear_iff dist_nonneg]
  intro F hF
  let Y : Score2 L := ⟨F, hF.l2⟩
  have h := D.tilted_ineq X Y htilt (D.admissible_of_bounded hF)
  change D.lovasz Y ≤ ↑(dist (D.prox X) X * dist Y 0 : ℝ)
  apply (EReal.addLECancellable_coe (pairing X Y)).add_le_add_iff_right.mp
  refine h.trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, ← sub_le_iff_le_add]
  exact (abs_le.mp (abs_pairing_sub_le ..)).2

theorem hn_l2_of_tilt (htilt : (D + X.degree).hn.L2) :
    D.hn.L2 := (D.linear_of_tilt X htilt).1

include h

theorem energy_le_dist_sq_prox :
    D.energy ≤ ENNReal.ofReal (dist (D.prox X) X ^ 2) := by
  rw [← ENNReal.ofReal_toReal (D.energy_ne_top.mpr h), D.energy_toReal_dist h]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg ?_ _)
  rw [Score2.dist_eq, D.hn2_eq h]
  exact (D.linear_of_tilt X (D.tilt_l2 h X)).2

theorem prox_ineq :
    D.lovasz Y + ↑(pairing X Y) ≤ ↑(pairing (D.prox X) Y) :=
  D.tilted_ineq X Y (D.tilt_l2 h X) (D.admissible_of_l2 h Y.l2)

theorem prox_eq :
    D.lovasz (D.prox X) + ↑(pairing X (D.prox X)) = ↑(dist (D.prox X) 0 ^ 2 : ℝ) := by
  rw [← lovasz_pairing, ← D.lovasz_add_l2 h (pairing_degree_l2 X)]
  exact (D + X.degree).lovasz_hn2 (D.tilt_l2 h X)

theorem lovasz_prox :
    D.lovasz (D.prox X) =
      ↑(dist (D.prox X) 0 ^ 2 - pairing X (D.prox X) : ℝ) := by
  rw [EReal.coe_sub, ← D.prox_eq h X, EReal.add_sub_cancel_right]

private theorem prox_pair_le :
    dist (D.prox Y) 0 ^ 2 - pairing Y (D.prox Y) + pairing X (D.prox Y) ≤
      pairing (D.prox X) (D.prox Y) := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, ← D.lovasz_prox h Y]
  exact D.prox_ineq h X _

theorem dist_prox_le : dist (D.prox X) (D.prox Y) ≤ dist X Y := by
  have bound :
      dist (D.prox X) (D.prox Y) ^ 2 ≤ dist X Y * dist (D.prox X) (D.prox Y) := by
    refine le_trans ?_ (abs_le.mp (pairing_quadrilateral X Y (D.prox X) (D.prox Y))).2
    have h' := D.prox_pair_le h Y X
    rw [pairing_comm (D.prox Y)] at h'
    rw [dist_sq_eq]
    linarith [D.prox_pair_le h X Y]
  by_contra! h'
  exact bound.not_gt (by rw [pow_two]; exact mul_lt_mul_of_pos_right h' (dist_nonneg.trans_lt h'))

theorem continuous_prox : Continuous D.prox :=
  (LipschitzWith.of_dist_le_mul (K := 1) (by simpa using D.dist_prox_le h)).continuous

end OAI.NumberTheory.Langlands.Degree
