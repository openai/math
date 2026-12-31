module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Base
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Span estimate

Proof of `SpanTheory`: estimate F(t) F(s)⁻¹ using strain and
horizontal conditioning. Take reciprocal normal N (normal,
pairing to one against the third row of F⁻¹). Its preimage
is a label vector with vertical component one. This gauge
may have arbitrarily large horizontal components, but we
can estimate their rates of change.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Geo

open Analysis.AsymptoticField Set Filter Matrix
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise Topology

variable [Scale]

attribute [local trop_rule] norm_dotProduct_le norm_dotProduct_self norm_asymptoticUnitVec
  norm_crossProduct_le norm_mulVec_le

namespace Tang

variable {F : AsymptoticMatrix3} {d P : ℝ}

/-! ## Area element -/

lemma row (det : F.det = 1) :
    F⁻¹ 2 = crossProduct (F *ᵥ asymptoticUnitVec 0) (F *ᵥ asymptoticUnitVec 1) := by
  rw [← upright_col det, mulVec_asymptoticUnitVec]
  rfl

lemma row_lo (h : Tang F d P) (det : F.det = 1) (hP : 0 < P) :
    0 < ‖F⁻¹ 2‖ ∧ ‖F⁻¹ 2‖⁻¹ ≤ P * d ^ 2 := by
  rw [row det]
  constructor <;> trop [h.pos, hP, h.cross]

lemma row_hi (h : Tang F d P) (det : F.det = 1) :
    ‖F⁻¹ 2‖ ≤ (P / d) ^ 2 := by
  rw [row det]
  trop [h.col 0 (by decide), h.col 1 (by decide)]

/-! ## Reciprocal normal and change of frame

`gauge F` is the label vector pushed to the reciprocal normal.
It has vertical component one; we estimate how fast it changes.
-/

def reciprocal (n : AsymptoticVector3) := (n ⬝ᵥ n)⁻¹ • n
def gauge (F : AsymptoticMatrix3) := F⁻¹ *ᵥ reciprocal (F⁻¹ 2)

lemma norm_recip (n) : ‖reciprocal n‖ = ‖n‖⁻¹ := by
  rw [reciprocal, norm_smul, norm_inv, norm_dotProduct_self, ← inv_pow, sq, mul_right_comm]
  simpa only [inv_inv] using mul_inv_mul_cancel ‖n‖⁻¹

lemma nz {n : AsymptoticVector3} (hn : 0 < ‖n‖) : n ⬝ᵥ n ≠ 0 :=
  (asymptoticVector_dot_self_pos (norm_pos_iff.mp hn)).ne'

lemma gauge_z (hn : 0 < ‖F⁻¹ 2‖) : gauge F 2 = 1 := by
  rw [gauge, mulVec, reciprocal, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (nz hn)]

lemma gauge_normal (det : F.det = 1) :
    ‖F *ᵥ gauge F‖ = ‖F⁻¹ 2‖⁻¹ := by
  rw [gauge, mulVec_inv _ (by simp [det]), norm_recip]

lemma dirDerivWithin_recip {n : 𝓡 → AsymptoticVector3} {t}
    (hr : RegularAt n t) (hp : 0 < ‖n t‖) (hP : 0 < P)
    (hb : ‖dirDerivWithin univ 1 n t‖ ≤ ‖n t‖ * P) :
    RegularAt (fun u => reciprocal (n u)) t ∧
    ‖dirDerivWithin univ 1 (fun u => reciprocal (n u)) t‖ ≤ P * ‖n t‖⁻¹ := by
  have hd := hr.dot hr
  have hi := hd.inv (nz hp)
  refine ⟨hi.smul hr, ?_⟩
  unfold reciprocal
  rw [hi.cdr.dirDerivWithin_smul hr.cdr, hd.cdr.dirDerivWithin_inv
    (nz hp), hr.cdr.dirDerivWithin_dot hr.cdr]
  trop [hp, hb, hP]

/-- Gauge drift: bound the output of F on the derivative, then use
horizontal lower bound; the derivative has zero vertical component. -/
lemma drift {F : 𝓡 → AsymptoticMatrix3} {t} (hr : RegularAt F t)
    (h : Tang (F t) d P) (det : (F t).det = 1) (hP : 0 < P)
    (hb : ‖dirDerivWithin univ 1 F t * (F t)⁻¹‖ ≤ P) :
    RegularAt (gauge ∘ F) t ∧ ‖dirDerivWithin univ 1 (gauge ∘ F) t‖ ≤ P ^ 4 * d ^ 3 := by
  have ne : (F t).det ≠ 0 := by simp [det]
  obtain ⟨hp, hw⟩ := h.row_lo det hP
  have hi := hr.matInv ne
  have hn := hi.rowApply 2
  -- Relative rate bound on the normal n = (F t)⁻¹ 2 and hence the reciprocal normal
  obtain ⟨hwR, hwd⟩ := dirDerivWithin_recip hn hp hP (by
    rw [hi.cdr.dirDerivWithin_rowApply, hr.cdr.dirDerivWithin_matInv ne,
      show ∀ M : AsymptoticMatrix3, (-M) 2 = -(M 2) from fun _ => rfl, norm_neg, mul_assoc]
    exact (norm_vecMul_le ..).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))
  have hg : RegularAt (gauge ∘ F) t := hi.mulVec hwR
  have hz : dirDerivWithin univ 1 (gauge ∘ F) t 2 = 0 := by
    have e : (fun s => (gauge ∘ F) s 2) =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [hn.diff.continuousAt.norm.eventually (lt_mem_nhds hp)] with s hs
      exact gauge_z hs
    rw [← hg.cdr.dirDerivWithin_apply, dirDerivWithin_congr_near e, dirDerivWithin_const]
  refine ⟨hg, (h.lower hP hz).trans ?_⟩
  -- F times derivative of gauge = (derivative - strain) on reciprocal normal
  unfold Function.comp gauge
  have hu := isUnit_iff_ne_zero.mpr ne
  rw [hi.cdr.dirDerivWithin_mulVec hwR.cdr,
    hr.cdr.dirDerivWithin_matInv ne, mulVec_add, mulVec_inv _ hu,
    mulVec_mulVec, mul_neg, mul_assoc (F t)⁻¹, mul_nonsing_inv_cancel_left _ _ hu, neg_mulVec]
  trop [h.pos, hP, hp, hb, hw, hwd, norm_recip ((F t)⁻¹ 2)]

end Tang

/-! ## Propagation between endpoints -/

namespace Span

open Tang

variable {F : 𝓡 → AsymptoticMatrix3} {d : 𝓡 → ℝ} {P : ℝ} {U : Set 𝓡} {s t : 𝓡}
variable (h : Span F d P U s t)

include h

lemma diff : ‖gauge (F t) - gauge (F s)‖ ≤ P ^ 7 * d s ^ 3 := by
  have hP := zero_lt_one.trans_le h.one
  have hi := (h.reg.mono h.sub).matInv (fun u hu => by simp [h.det u hu])
  have hn := hi.rowApply 2
  have hz := (hn.dot hn).inv (fun u hu => nz ((h.tangent u hu).row_lo (h.det u hu) hP).1)
  have hg : RegularOn (gauge ∘ F) (uIcc s t) := hi.mulVec (hz.smul hn)
  have hs := (h.tangent _ left_mem_uIcc).pos
  have dr u (hu : u ∈ uIcc s t) := drift (h.reg.regAt (h.openU.mem_nhds (h.sub hu)))
    (h.tangent _ hu) (h.det _ hu) hP (h.strain _ hu)
  refine (hg.ni.norm_sub_le'
    (fun u hu => (hasDerivAt_dirDerivWithin (dr u hu).1.diff).hasDerivWithinAt) ?_).trans
    (mul_le_of_le_one_left (by positivity) h.length)
  intro u hu
  trop [(dr u hu).2, (h.tangent u hu).pos, h.depth _ hu, hP, hs]

/-!
Start with preimage v of a unit vector. Correcting v along the gauge
at the start yields a horizontal label vector bounded by depth
there (up to prices).
We can instead use the gauge at the end, again getting a horizontal
label vector, at similar cost by the drift estimate. This lets us
bound the frame applied to v at the end.
-/

lemma forward : ‖F t * (F s)⁻¹‖ ≤ P ^ 20 * (d s / d t) := by
  have start := h.tangent s left_mem_uIcc
  have stop := h.tangent t right_mem_uIcc
  have detS := h.det s left_mem_uIcc
  have detT := h.det t right_mem_uIcc
  have hp := zero_lt_one.trans_le h.one
  have cs := start.row_lo detS hp
  have ct := stop.row_lo detT hp
  refine norm_matrix_le_iff_asymptoticUnitVec.mpr fun j => ?_
  let v := (F s)⁻¹ *ᵥ asymptoticUnitVec j
  let r := v 2
  have ev : F s *ᵥ v = asymptoticUnitVec j := mulVec_inv _ (by simp [detS]) _
  have rv : ‖r‖ ≤ ‖(F s)⁻¹ 2‖ := by
    simp only [r, v, mulVec_asymptoticUnitVec, transpose_apply]
    exact norm_le_pi_norm _ _
  have rr := rv.trans (start.row_hi detS)

  -- Correct to horizontal; transport using the small gauge drift
  let w u := v - r • gauge (F u)
  have zw u (hu : 0 < ‖(F u)⁻¹ 2‖) : w u 2 = 0 := by simp [w, gauge_z hu, r]
  have ws : ‖w s‖ ≤ P ^ 2 * d s := by
    refine (start.lower hp (zw s cs.1)).trans ?_
    unfold w
    rw [mulVec_sub, mulVec_smul, ev]
    trop [hp, start.pos, gauge_normal detS, rv, cs.1]
  have wt : ‖w t‖ ≤ P ^ 9 * d s := by
    rw [show w t = w s - r • (gauge (F t) - gauge (F s)) by unfold w; rw [smul_sub]; abel]
    trop [ws, rr, h.diff, h.one, start.pos]

  rw [← mulVec_mulVec]
  change ‖F t *ᵥ v‖ ≤ _
  rw [show v = w t + r • gauge (F t) from (sub_add_cancel ..).symm, mulVec_add, mulVec_smul]
  trop [upper' stop.col (zw _ ct.1), wt, gauge_normal detT, ct, rr,
    h.one, start.pos, stop.pos, h.depth _ right_mem_uIcc]

lemma backward : ‖F s * (F t)⁻¹‖ ≤ P ^ 40 * (d s / d t) ^ 2 := by
  rw [show P ^ 40 = (P ^ 20) ^ 2 by rw [← pow_mul], ← mul_pow]
  exact norm_ratio_bound (h.det _ right_mem_uIcc) (h.det _ left_mem_uIcc) h.forward

end Span

omit [Scale] in
public theorem span_theory : SpanTheory where
  forward := Span.forward
  backward := Span.backward

end PressureFeedback.Geo

end

end OAI.MathematicalPhysics.NavierStokes
