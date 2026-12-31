module

public import OAI.NumberTheory.Langlands.Degree.CompatBounds
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Lovasz

/-!
Algebra and energy consequences of compatibility (before symmetry).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

open scoped NNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

theorem prox_zero (D : Degree L) : D.prox 0 = D.hn2 := by
  rw [prox, Score2.toScore_zero, Score.degree_zero, add_zero]

theorem zero_prox (X : Score2 L) : (0 : Degree L).prox X = X := by
  apply Score2.toScore_injective
  rw [prox, zero_add, hn2_eq _ (pairing_degree_l2 X), Score.hn_degree X.l2.l1]

theorem compat_zero_right (D : Degree L) : D.Compat 0 0 := fun _ => by simp

theorem compat_zero_left (D : Degree L) : (0 : Degree L).Compat D 0 :=
  fun _ => by rw [zero_prox, EReal.coe_zero, add_zero]

theorem hn_l2_smul (D : Degree L) (hd : D.hn.L2) (t : ℝ≥0) :
    (t • D).hn.L2 := by
  rw [hn_smul]; exact hd.scale _

theorem prox_smul (D : Degree L) (hd : D.hn.L2) (t : ℝ≥0) (X : Score2 L) :
    (t • D).prox (X.scale t) = (D.prox X).scale t := by
  apply Score2.toScore_injective
  rw [prox, prox, hn2_eq _ ((t • D).tilt_l2 (D.hn_l2_smul hd t) _),
    Score2.toScore_scale, Score.degree_scale X.l2.l1, ← smul_add,
    hn_smul, Score2.toScore_scale, hn2_eq _ (D.tilt_l2 hd X)]

theorem compat_pairing (D : Degree L) (hd : D.hn.L2) (Y : Score2 L)
    {c : ℝ} (hc : ↑c ≤ D.lovasz Y) :
    D.Compat Y.degree c := by
  intro X
  rw [lovasz_pairing, lovasz_pairing, pairing_comm Y X, pairing_comm Y, add_comm]
  exact (add_le_add hc le_rfl).trans (D.prox_ineq hd X Y)

namespace Compat

variable {D E F : Degree L} {c c' : ℝ} (h : D.Compat E c)
include h

theorem mono (hle : c' ≤ c) : D.Compat E c' :=
  fun X => (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hle)).trans (h X)

theorem add_right (h' : D.Compat F c') (he : E.hn.L2) (hf : F.hn.L2) :
    D.Compat (E + F) (c + c') := by
  intro X
  rw [lovasz_add_l2 _ he hf, lovasz_add_l2 _ he hf, EReal.coe_add, add_add_add_comm]
  exact add_le_add (h X) (h' X)

theorem smul_right (t : ℝ≥0) : D.Compat (t • E) (t * c) := by
  intro X
  have ht := EReal.coe_nonneg.mpr t.coe_nonneg
  rw [lovasz_smul, lovasz_smul, EReal.coe_mul,
    ← EReal.left_distrib_of_nonneg_of_ne_top ht (EReal.coe_ne_top _)]
  exact mul_le_mul_of_nonneg_left (h X) ht

theorem smul_left (hd : D.hn.L2) (t : ℝ≥0) :
    (t • D).Compat E (t * c) := by
  by_cases ht : (t : ℝ) = 0
  · have : t = 0 := by exact_mod_cast ht
    rw [this, zero_smul, NNReal.coe_zero, zero_mul]
    exact compat_zero_left E
  intro X
  let Y := X.scale ((t:ℝ)⁻¹)
  have eq : Y.scale t = X := by
    apply Score2.toScore_injective
    change (X.toScore.scale _).scale _ = _
    rw [Score.scale_scale _ (inv_nonneg.mpr t.coe_nonneg) t.coe_nonneg,
      mul_inv_cancel₀ ht, Score.scale_one]
  rw [← eq, prox_smul _ hd, Score2.toScore_scale,
    Score2.toScore_scale (D.prox Y), lovasz_scale _ _ t.coe_nonneg,
    lovasz_scale _ _ t.coe_nonneg, EReal.coe_mul]
  have h0 := EReal.coe_nonneg.mpr t.coe_nonneg
  rw [← EReal.left_distrib_of_nonneg_of_ne_top h0 (EReal.coe_ne_top _)]
  exact mul_le_mul_of_nonneg_left (h Y) h0

theorem le_lovasz_hn2 : ↑c ≤ E.lovasz D.hn2 := by
  simpa [prox_zero] using h 0

theorem le_pairing (he : E.hn.L2) : c ≤ pairing E.hn2 D.hn2 :=
  EReal.coe_le_coe_iff.mp (h.le_lovasz_hn2.trans (E.lovasz_le_pairing he _))

theorem two_mul_le_energy (hd : D.hn.L2) (he : E.hn.L2) :
    2 * c ≤ D.energy.toReal + E.energy.toReal := by
  rw [D.energy_toReal_dist hd, E.energy_toReal_dist he]
  have hn := sq_nonneg (dist E.hn2 D.hn2)
  rw [dist_sq_eq] at hn
  linarith [h.le_pairing he]

theorem energy_add (hd : D.hn.L2) (he : E.hn.L2) :
    D.energy.toReal + E.energy.toReal + 2 * c ≤ (D + E).energy.toReal := by
  let X := E.hn2
  let Y := D.prox X
  have h₁ : ↑(E.energy.toReal + c : ℝ) ≤ E.lovasz Y := by
    rw [EReal.coe_add, E.energy_toReal_dist he, ← E.lovasz_hn2 he]
    exact h X
  have h₂ :
      dist Y 0 ^ 2 - pairing X Y + (E.energy.toReal + c) ≤
      ((D+E).energy.toReal + dist Y 0 ^ 2 - dist (D+E).hn2 Y ^ 2) / 2 := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, ← D.lovasz_prox hd X]
    refine (add_le_add le_rfl h₁).trans ?_
    rw [← D.lovasz_add_l2 hd he Y]
    exact (D+E).lovasz_quadratic_gap (D.hn_l2_add hd he) Y
  have h₃ : D.energy.toReal ≤ dist X Y ^ 2 := by
    rw [dist_comm]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (D.energy_le_dist_sq_prox hd X)
    rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at this
  rw [dist_sq_eq] at h₃
  have h₄ : E.energy.toReal = dist X 0 ^ 2 := E.energy_toReal_dist he
  linarith [sq_nonneg (dist (D+E).hn2 Y)]

end OAI.NumberTheory.Langlands.Degree.Compat
