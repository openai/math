module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Variance
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Shadow
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Product

-- The variance controls calls on each grade.
public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR

variable {L : Type*} [RankLat L] {d : Deg L ℝ}

private theorem cut_bound (h : d.EBase) {s} (pos : 0 < s) (t) (U) (hu : d.Reg U) :
    ((2*s * (d.score t U - total L * |t - d.avg|) - s^2 * total L : ℝ) : EReal)
      ≤ d.variance := by
  have sh := h.shift (-d.avg)
  have en := ((sh.finReg_indic hu).dil s).obj_le_energy
  rw [obj, sh.fd_dil pos.le, smul_eq_mul, sh.fd_indic, deg_shift,
    size_dil pos.le, mul_pow, size_sq_indic] at en
  rw [h.variance_eq_energy, show (2 : EReal) = ((2:ℝ) : EReal) by norm_cast]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left en (by norm_num))
  rw [← EReal.coe_mul]
  apply EReal.coe_le_coe
  have score : d.score t U - total L * |t - d.avg| ≤ d.deg U + -d.avg * len U := by
    have e : len U * (-(t - d.avg)) ≤ total L * |t - d.avg| :=
      (mul_le_mul_of_nonneg_left (neg_le_abs _) (len_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (len_le_total _) (abs_nonneg _))
    unfold Deg.score
    linarith
  linarith only [mul_le_mul_of_nonneg_left score pos.le,
    mul_le_mul_of_nonneg_left (len_le_total U) (sq_nonneg s)]

theorem EBase.call_bound (h : d.EBase) {s} (pos : 0 < s) (t) :
    ((2*s * (d.H t - total L * |t - d.avg|) - s^2 * total L : ℝ) : EReal)
      ≤ d.variance := by
  by_contra! bad
  obtain ⟨b, lo, hi⟩ := EReal.exists_between_coe_real bad
  let c := (b + s^2 * total L) / (2*s) + total L * |t - d.avg|
  have eq (z : ℝ) :
      2*s * (z - total L * |t - d.avg|) - s^2 * total L ≤ b ↔ z ≤ c := by
    rw [sub_le_iff_le_add, ← le_div_iff₀' (by positivity), sub_le_iff_le_add]
  refine hi.not_ge (EReal.coe_le_coe ((eq _).mpr ?_))
  apply csSup_le
  · exact ⟨_,⊥,h.bot,rfl⟩
  rintro _ ⟨U,hu,rfl⟩
  apply (eq _).mp
  exact_mod_cast (cut_bound h pos t U hu).trans lo.le

theorem EBase.sum_call_bound (h : d.EBase) {c : FChain L} (hc : d.ChainReg c)
    {s} (pos : 0 < s) (t : c.ι → ℝ) :
    ((2*s * ((∑ i, (d.layerD c i).H (t i)) -
             (∑ i, c.mass i * |t i - d.means c i|)) - s^2 * total L : ℝ) : EReal)
      ≤ d.withinV c := by
  rw [h.withinV_eq hc, ← c.sum_mass, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ereal_coe_sum]
  exact Finset.sum_le_sum fun i _ => (h.eBase_layerD hc i).call_bound pos (t i)

end OAI.NumberTheory.BSD.RADCOM.Deg
