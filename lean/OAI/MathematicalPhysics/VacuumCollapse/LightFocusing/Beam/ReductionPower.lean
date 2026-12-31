module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.ReductionEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Algebra and regularity of the prescribed power spectrum
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave Reduction SmoothBranching.Stat.Rf SmoothBranching.Micro

namespace Reduction

def polIndex : (Fin 3 × Fin 3) ≃ Idx Pol where
  toFun ij := (ij.1, ij.2, ())
  invFun ij := (ij.1, ij.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma unitV_polIndex (ij) : unitV (polIndex ij) = polUnit ij := by
  classical
  funext i j
  change coords (unitV _) (polIndex (i,j)) = _
  simp [coords_unitV, Pi.single_apply, polUnit]

end Reduction

namespace Auxiliary
open SmoothBranching SmoothBranching.Extensions

variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y)
variable (σ : Bool) (t : ℝ) {z : PS 3} {N : ℝ}

lemma flux_ne (hz : z.2 ≠ 0) : a.flux σ t z 0 ≠ 0 :=
  mul_ne_zero (a.e_pos _).ne'
    (Stat.Rf.F.raised_ne (a.adapt _).toTimeFrame hz)

lemma flux_scale {s : ℝ} (hs : 0 ≤ s) (z : PS 3) :
    a.flux σ t (z.1, s • z.2) = s • a.flux σ t z := by
  simp only [flux, Stat.Rf.F.raised_scale _ _ _ hs]
  rw [smul_comm]

lemma flux_reverse (z : PS 3) :
    a.flux (!σ) t (z.1, -z.2) = -a.flux σ t z := by
  simp only [flux, Stat.Rf.F.raised_reverse, smul_neg]

lemma price_ne_support (h : a.price σ t z ≠ 0) : a.f (tx t z.1) (phaseSign σ • z.2) ≠ 0 :=
  fun he => h (by rw [price, he, mul_zero, zero_div])

lemma band_price :
    ∃ b B : ℝ, 0 < b ∧ ∀ σ t z, a.price σ t z ≠ 0 → ‖z.2‖ ∈ Set.Icc b B := by
  obtain ⟨b, B, hb, h⟩ := a.band
  refine ⟨b, B, hb, fun σ t z hz => ?_⟩
  have hne := a.price_ne_support σ t hz
  cases σ <;> simpa [phaseSign] using h _ _ hne

lemma ticket_eq (hN : 0 < N) (z : PS 3) :
    a.ticket N σ t z = N⁻¹ * (N⁻¹ * a.price σ t (z.1, N⁻¹ • z.2)) := by
  simp only [ticket, price, a.flux_scale σ t (inv_nonneg.mpr hN.le), Pi.smul_apply,
    smul_eq_mul, div_eq_mul_inv, smul_smul, mul_inv_rev, inv_inv]
  field_simp

private lemma cd_tx :
    ContDiff ℝ ∞ (fun u : ℝ × PS 3 => tx u.1 u.2.1) :=
  contDiff_fst.tx contDiff_snd.fst

lemma phase_cd (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (a.phase σ)) (t,z) :=
  Stat.Rf.F.cd_phi σ (a.e_cd.comp cd_tx).contDiffAt contDiffAt_snd.snd
    (a.adapt _).toTimeFrame hz

lemma flux_cd (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (a.flux σ)) (t,z) :=
  let he := (a.e_cd.comp cd_tx).contDiffAt (x := (t,z))
  he.matrix_det.smul
    (Stat.Rf.F.cd_raised σ he contDiffAt_snd.snd (a.adapt _).toTimeFrame hz)

lemma ticket_cd (N : ℝ) (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (a.ticket N σ)) (t,z) :=
  ((contDiffAt_const (c := (-(phaseSign σ / N) * (2 * Real.pi)^3))).mul (a.f_cd.comp (cd_tx.prodMk
    ((contDiff_const (c := phaseSign σ / N)).smul contDiff_snd.snd))).contDiffAt).div
    (contDiffAt_pi.mp (a.flux_cd σ t hz) _) (a.flux_ne σ t hz)

variable [PrimitivesAPI]

lemma gauge (hz : z.2 ≠ 0) :
    GaugeIdentities (a.m (tx t z.1)) (a.ξ z.1 z.2) :=
  PrimitivesAPI.gauge (a.m_adapt _) (a.ξ_ne _ hz)

omit [PrimitivesAPI] in
lemma eval_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Mat 4 4 → V 3 → E}
    (hg : ContDiffAt ℝ ∞ (Function.uncurry g) (a.m (tx t z.1), a.ξ z.1 z.2)) :
    ContDiffAt ℝ ∞ (Function.uncurry (a.eval g)) (t,z) :=
  hg.comp (f := fun u : ℝ × PS 3 => (a.m (tx u.1 u.2.1), a.ξ u.2.1 u.2.2))
    (t,z) ((a.m_cd.comp cd_tx).prodMk (a.ξ_cd.comp contDiff_snd)).contDiffAt

lemma lift_cd (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (a.lift σ)) (t,z) := by
  apply a.eval_cd
  exact cd_cols (a.gauge t hz |>.cd_song σ)

lemma listen_cd (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (a.listen σ)) (t,z) :=
  a.eval_cd t ((a.gauge t hz).cd_listen σ)

lemma lift_scale {s : ℝ} (hs : 0 < s) (hz : z.2 ≠ 0) :
    a.lift σ t (z.1, s • z.2) = s • a.lift σ t z := by
  simp only [lift, eval, ξ_smul]
  exact Matrix.ext fun i j => congrFun ((a.gauge t hz).song_scale σ hs _) _

lemma lift_reverse (hz : z.2 ≠ 0) :
    a.lift (!σ) t (z.1, -z.2) = (a.lift σ t z).map (starRingEnd ℂ) := by
  simp only [lift, eval, ξ_neg]
  exact Matrix.ext fun i j => congrFun ((a.gauge t hz).song_reverse σ _) _

omit [PrimitivesAPI] in
lemma price_reverse (z : PS 3) :
    a.price (!σ) t (z.1, -z.2) = a.price σ t z := by
  have : phaseSign (!σ) = -phaseSign σ := by cases σ <;> simp [phaseSign]
  simp only [price, this, neg_smul_neg, flux_reverse, Pi.neg_apply, neg_neg]
  rw [div_neg, ← neg_div, neg_mul, neg_mul]

lemma q_ticket (hN : 0 < N) (hz : z.2 ≠ 0) :
    a.q N σ t z = a.ticket N σ t z • (a.lift σ t z * (a.lift σ t z)ᴴ) := by
  rw [a.ticket_eq σ t hN, q, scaledPower, shade, a.lift_scale σ t (inv_pos.mpr hN) hz,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, star_trivial]
  simp only [smul_smul]
  rw [mul_comm (a.price ..), mul_assoc]

end Auxiliary

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
