module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scene.Mass

/-!
# Radiality
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]

namespace Scene
variable {A : Chart P} {w : Widths} {l : Script P} (S : Scene A w l)
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]

omit [IsOrderedAddMonoid P] [PosSMulMono ℝ P] in
private theorem scale (I : Band) (s d : Cost P) (a : ℝ) (ha : 0 < a) :
    (I.scale a ha).integral (A.density w s (a • d)) = I.integral (A.density w s d) := by
  rw [Band.integral_scale, ← Band.integral_const_mul]
  refine Band.integral_congr fun r _ => ?_
  rw [Chart.density, Chart.density, smul_smul, mul_inv, mul_comm _ (r⁻¹),
    mul_assoc, inv_mul_cancel₀ ha.ne', mul_one,
    mul_comm a, mul_assoc, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

theorem calibrated : S.B.layer.Calibrated S.E := by
  intro I hi d k hk
  change S.E.size (S.B.wire _ _) = S.E.size (S.B.wire _ _)
  rw [S.wire, S.wire, S.ribbon_size (hi.stretch ..), S.ribbon_size hi,
    ← Nat.cast_smul_eq_nsmul ℝ, Band.stretch, scale]

theorem radial : S.B.Radial S.E where
  closed := S.closed
  calibrated := S.calibrated
  shrink {I} hi d := by
    obtain ⟨m, hm⟩ := exists_supported d
    have hc := S.K.continuousOn_rate hi m 0 d 0
    obtain ⟨x, _, hx⟩ := (show IsCompact I.range from isCompact_Icc).exists_isMaxOn
      ⟨_,I.lo_mem⟩ hc
    let C := max 1 (S.K.rate m 0 d 0 x)
    refine ⟨C, one_pos.trans_le (le_max_left ..), fun J hj => ?_⟩
    rw [S.wire, S.mass (hi.mono hj), ← S.K.integral_zero supported_zero hm (hi.mono hj),
      mul_comm, Band.span, ← Band.integral_const]
    exact Band.integral_mono (hc.mono (Band.range_mono hj)) continuousOn_const
      (fun _ hr => (hx (Band.range_mono hj hr)).trans (le_max_right ..))

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
