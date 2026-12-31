module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Crest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PairAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Pieces.PiecesExtend
import OAI.NumberTheory.Langlands.Score.ConstLaw
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-! # Extending slots -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open ProbabilityTheory MeasureTheory
open scoped NNRat RealInnerProductSpace

universe u

variable {I : Type} {c : Clock I} {D : Ac.{u}} [Tensor D] [Abel D] [Measured D]
  [LengthComplete D] [TensorMeasured D] {F : Frame c D} (h : F.Valid)

include h in
public theorem Frame.Valid.empty_gaussian : (0 : Assignment F).Gaussian 0 where
  toCharge := (Assignment.regular_zero F).charge h
  nonneg := le_rfl
  law X := by
    rw [Assignment.flag_zero, Score2.toScore_zero, Score.law_zero, Sb.rk_top,
      h.len_obj, mul_zero, Real.toNNReal_zero, gaussianReal_zero_var]
    rfl

public theorem Assignment.Gaussian.zero_of_rate {x : Assignment F} (hx : x.Gaussian 0) :
    x = 0 :=
  Assignment.ext fun X => by
    rw [← dist_eq_zero, ← sq_eq_zero_iff, Assignment.flag_zero, Score2.dist_eq,
      Score2.toScore_zero, Score.d2_zero_sq, hx.pair_diag, mul_zero]

namespace SlotPieces

variable [PairAPI.{u}] {E : Type*} [NormedAddCommGroup E] (p : SlotPieces F E)

omit [PairAPI] in
private theorem normalize (y : E) (hy : 0 < ‖y‖) :
    ∃ q : Pieces F, ∀ t, q.x t = (p.x y t).scale ‖y‖⁻¹ := by
  refine ⟨⟨fun t => (p.x y t).scale ‖y‖⁻¹, fun t => ?_, ?_⟩, fun _ => rfl⟩
  · rw [Score2.toScore_scale,
      ((p.x y t).realizes.scale (inv_nonneg.mpr hy.le)).law, Score.law_grid,
      p.law, gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.eq
    have hp := (c.binary t).duration_nonneg
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (mul_nonneg hp (sq_nonneg _)),
      Real.coe_toNNReal _ hp]
    field_simp
  · intro s t r hr e
    rw [Frame.pack_scale, carry_scale, p.tensor y hr]

include h

private theorem extends_one (y : E) :
    ∃ a : Assignment F, a.Gaussian (‖y‖^2) ∧ ∀ t, a.flag (c.binary t) = p.x y t := by
  rcases (norm_nonneg y).eq_or_lt with e|hy
  · rw [← e, sq, zero_mul]
    refine ⟨_, h.empty_gaussian, fun t => Eq.symm ?_⟩
    rw [← dist_eq_zero, ← sq_eq_zero_iff, Assignment.flag_zero, Score2.dist_eq,
      Score2.toScore_zero, Score.d2_zero_sq,
      gaussian_pair _ zero_le_one (le_refl (0:ℝ)), mul_zero]
    simp [p.law, ← e]
  obtain ⟨q, eq⟩ := p.normalize y hy
  obtain ⟨a, ha, -, ea⟩ := q.extend h
  refine ⟨a.scale ‖y‖, by simpa using (PairAPI.pair h ha ha).scale_left _ hy.le, fun t => ?_⟩
  rw [Assignment.flag_scale, ea, eq]
  apply Score2.toScore_injective
  rw [Score2.toScore_scale, Score2.toScore_scale, Score.scale_scale _ (inv_nonneg.mpr hy.le) hy.le,
    mul_inv_cancel₀ hy.ne', Score.scale_one]

variable [InnerProductSpace ℝ E] (g : E → Assignment F)
  (hg : ∀ y, (g y).Gaussian (‖y‖^2))
  (add : ∀ y z, g (y+z) = g y + g z)

include hg add in
private theorem ip (y z : E) : (g y).ip (g z) = ⟪y,z⟫ := by
  have d := hg (y+z)
  rw [add, norm_add_sq_real] at d
  linarith [d.unique h (PairAPI.pair h (hg y) (hg z)).add]

include hg add in
private theorem scale {a : ℝ} (ha : 0 ≤ a) (y : E) : g (a • y) = (g y).scale a := by
  have u := hg (a • y)
  have v := (PairAPI.pair h (hg y) (hg y)).scale_left _ ha
  apply u.ext_of_d v h
  rw [← sq_eq_zero_iff, Assignment.d_sq_ip, u.ip_diag, v.ip_diag, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg ha]
  have e : (g (a • y)).ip ((g y).scale a) = a * (g (a • y)).ip (g y) := by
    rw [Assignment.ip, Assignment.ip, Assignment.flag_scale, Score2.toScore_scale,
      Score.pair_scale _ _ ha, mul_div_assoc]
  rw [e, ip h g hg add, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

public theorem extend :
    ∃ cr : Crest F E, ∀ y t, (cr.put y).flag (c.binary t) = p.x y t := by
  choose g hg e using p.extends_one h
  have add (y z : E) : g (y+z) = g y + g z := by
    apply (hg _).ext_of_d (PairAPI.pair h (hg y) (hg z)).add h
    have ef : (g (y+z)).flag c.bit = (g y + g z).flag c.bit := by
      rw [← c.binary_one, Assignment.flag_add, e, e, e, p.add]
    rw [Assignment.d, ef, dist_self, zero_div]
  exact ⟨⟨g, hg, Assignment.Gaussian.zero_of_rate (by simpa using hg 0), add,
    scale h g hg add⟩, e⟩

end SlotPieces

variable [PairAPI.{u}] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (p : Crest F E)

include h

public theorem Crest.ip_put (y z : E) : (p.put y).ip (p.put z) = ⟪y,z⟫ :=
  SlotPieces.ip h p.put p.gaussian p.add y z

public theorem Crest.d_put (y z : E) : (p.put y).d (p.put z) = dist y z := by
  rw [← sq_eq_sq₀ (Assignment.d_nonneg ..) dist_nonneg, Assignment.d_sq_ip,
    (p.gaussian y).ip_diag, (p.gaussian z).ip_diag, p.ip_put h, dist_eq_norm,
    norm_sub_sq_real]
  ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
