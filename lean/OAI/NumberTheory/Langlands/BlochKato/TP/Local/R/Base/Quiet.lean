module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Action

/-!
# Deep elements act by zero
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

namespace Base

open ArithmeticGeometry.Langlands

variable (B : Base K p)

variable (a : Angle) {e f : Seam K} {n m : ℕ} {s t : ℝ} {d d' : Paint K}


lemma x_deep (he : Fray e) (n d) (ht : 0 ≤ t) (I J : Gap p)
    (c : TiltO p) {u : ℝ} (hc : Deep p c u) (hu : t ≤ I.slow * u) :
    B.act a he n d ht (Duet.gap I J * Duet.x p (WittVector.teichmuller p c)) = 0 := by
  by_cases hz : c = 0
  · simp [hz]
  change B.act a he n d ht
    (Duet.L I.zone.ind * Duet.R J.zone.ind * Duet.L (Light.teich c)) = 0
  rw [mul_right_comm, ← map_mul, map_mul, act_L]
  have quiet := ((B.g.clock n).speed a.x).sat_send {a.cut e} d I.zone c hz ht (fun x hx =>
    hu.trans ((mul_le_mul_of_nonneg_left (hc.le (depth_tv hz).shallow) I.slow_pos.le).trans
      (mul_le_mul_of_nonneg_right (Near.Cell.speed_mem hx).1.le (tv_nonneg c))))
  exact mul_eq_zero_of_left quiet _

lemma x_nil (he : Fray e) (n d) (ht : 0 ≤ t) :
    IsNilpotent (B.op a he n d ht (Duet.x p (BKF.z p))) := by
  let I : Gap p := Near.Cell.full Ray.logFact.out
  obtain ⟨k,hk⟩ := exists_nat_gt (t/I.slow)
  refine ⟨k, ?_⟩
  rw [← map_pow, op_def, ← map_pow, BKF.z, ← map_pow]
  have h := B.x_deep a he n d ht I I ((Tilt.pFlat p)^k) ?_
    ((div_lt_iff₀' I.slow_pos).mp hk).le
  · simp [Duet.gap,Duet.box,I,-map_pow] at h
    rw [h]; rfl
  · have h : Deep p (Tilt.pFlat p) 1 := by
      change Deep p (Tilt.scale p 1) 1
      simpa only [Rat.cast_one] using (Tilt.depth_scale p 1).deep
    simpa using h.pow k

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
