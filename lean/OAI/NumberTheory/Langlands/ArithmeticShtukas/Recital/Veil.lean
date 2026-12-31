module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RayLamps
import OAI.NumberTheory.Langlands.Score2.ScoreGeneration
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.IsSolarOps
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Extracting threshold chips from rays

On families with common displacement law, approximate a fixed-width chip
of the generic cut by clipping the ray at fixed (longer) duration. In Cell
units of the realization, not the relative units of the mixer.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

variable [GenericKit.{0}] [VelocityKit.{0}] {C : Ac.{0}}
  [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {A : FB C}

abbrev Treble (A : FB C) := Score2 (Sb (gen C A))
abbrev Hall (A : FB C) := (LForm.base A).Cell

namespace Treble

open Geometry.Langlands

def stand (x : Sb (gen C A)) (t : ℝ) : Hall A :=
  shine ((Score2.ind x).scale t)

def sing (x : Treble A) (t : ℝ) : Hall A :=
  shine (x.scale t)

def band (x : Treble A) (t d T : ℝ) : Hall A :=
  shift (shade 0 (sing x T) (T*t-d) (T*t)) (-(T*t-d))

private theorem bracket (x : Treble A) (t s : ℝ) {d T : ℝ} (hd : 0 ≤ d)
    (hT : 0 < T) (eqn : T*t-d = T*s) :
    stand (x.ge t) d ≤ band x t d T ∧ band x t d T ≤ stand (x.ge s) d := by
  have h := stripe (x.scale T) (sub_le_self (T*t) hd)
  have cut (z : ℝ) : (x.scale T).ge (T*z) = x.ge z := by
    rw [Score2.toScore_scale, Score.ge_scale _ hT, mul_div_cancel_left₀ _ hT.ne']
  rw [sub_sub_cancel, cut, eqn, cut, ← shine_ind _ hd, ← shine_ind _ hd] at h
  rw [band, eqn]
  exact ⟨(shift_le_iff ..).mp h.1, (le_shift_iff ..).mp h.2⟩

open _root_.Filter Topology

/-- Uniform approximation including after arbitrary homothety of the horizons. -/
theorem approximates (x : Treble A) (t : ℝ) {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    ∃ T > 0, ∀ y : Treble A, (∀ u, rk (y.ge u) = rk (x.ge u)) →
      ∀ r : ℝ, 0 < r →
        dist (stand (y.ge t) (d*r)) (band y t (d*r) (T*r)) ≤ ε*r := by
  obtain ⟨s,hgap,hs⟩ : ∃ s, rk (x.ge s) - rk (x.ge t) ≤ (ε/d)^2 ∧ s < t := by
    have hl := ((continuous_rk.tendsto _).comp (x.tendsto_ge_left t)).sub_const (rk (x.ge t))
    rw [sub_self] at hl
    exact ((hl.eventually_le_const (by positivity : 0 < (ε/d)^2)).and self_mem_nhdsWithin).exists
  refine ⟨d/(t-s), by positivity, fun y e r hr => ?_⟩
  have hw : 0 ≤ d*r := by positivity
  obtain ⟨h,g⟩ := bracket y t s hw (by positivity : 0 < d/(t-s)*r) (by field_simp [(sub_pos.mpr hs).ne']; ring)
  have a := BTMetric.dist_inf_right_le (stand (y.ge t) (d*r)) (stand (y.ge s) (d*r))
    (band y t (d*r) (d/(t-s)*r))
  rw [inf_eq_left.mpr h, inf_eq_right.mpr g] at a
  apply a.trans
  unfold stand
  apply (LipschitzWith.dist_le_mul solar_shine.lipschitz ..).trans
  rw [NNReal.coe_one, one_mul, ← Score2.dilate_eq, ← Score2.dilate_eq, dist_dilate _ _ hw]
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ hr.le
  rw [← le_div_iff₀' hd, ← sq_le_sq₀ dist_nonneg (by positivity), Score2.sq_dist_ind,
    rdist_of_le (y.ge_antitone hs.le), e, e]
  exact hgap

theorem stand_sq (x : Sb (gen C A)) {d : ℝ} (hd : 0 ≤ d) :
    dist 0 (stand x d)^2 = d^2 * rk x := by
  rw [dist_comm, stand, dist_eq_d₂, solar_shine.norm, ← dist_eq_d₂, ← Score2.dilate_eq,
    dist_dilate_zero _ hd, mul_pow]
  have : (0 : Score2 (Sb (gen C A))) = Score2.ind ⊥ := by
    ext t
    simp [Score.ge_ind, Score.zero_def]
  rw [this, Score2.sq_dist_ind, rdist_comm, rdist_of_le bot_le, rk_bot, sub_zero]

theorem cut_rank {x y : Treble A} (e : displacement 0 (sing y 1) = displacement 0 (sing x 1)) (u : ℝ) :
    rk (y.ge u) = rk (x.ge u) := by
  rw [sing, sing, ← ray_scale, ← ray_scale, LForm.velocity_displacement_one,
    LForm.velocity_displacement_one] at e
  rw [← Score.law_real_Ici, ← Score.law_real_Ici, e]

omit [VelocityKit] in
theorem cap_rank {x y : Hall A} (e : displacement 0 x = displacement 0 y) (l : ℝ) :
    rk (shift 0 l ⊔ x) = rk (shift 0 l ⊔ y) := by
  rw [sup_comm, sup_comm _ y, ← sub_left_inj (a:=rk (shift (0:Hall A) l)),
    ← gap_eq, ← gap_eq, ← callPayoff_displacement, ← callPayoff_displacement, e]

omit [VelocityKit] in
theorem shade_rank {x y : Hall A} (e : displacement 0 x = displacement 0 y)
    {l a : ℝ} (h : l ≤ a) :
    rk (shade 0 x l a) = rk (shade 0 y l a) := by
  have cap (z : Hall A) : rk (shade 0 z l a) =
      rk (shift 0 l ⊔ z) - gap (shift 0 l ⊔ z) (shift 0 a) :=
    (sub_sub_cancel ..).symm
  have j (z : Hall A) : (shift 0 l ⊔ z) ⊔ shift 0 a = shift 0 a ⊔ z := by
    rw [sup_comm, ← sup_assoc, sup_eq_left.mpr (shift_mono_right _ h)]
  rw [cap, cap, gap_eq, gap_eq, j, j, cap_rank e, cap_rank e]


theorem hear_gate (x : Treble A) (t : ℝ) {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    ∃ T > 0, ∀ y z : Treble A,
      displacement 0 (sing y 1) = displacement 0 (sing x 1) →
      displacement 0 (sing z 1) = displacement 0 (sing x 1) →
      ∀ r : ℝ, 0 < r → sing y (T*r) = sing z (T*r) →
        rdist (stand (y.ge t) (d*r)) (stand (z.ge t) (d*r)) ≤ ε*r := by
  let b := √(BT.mass (Hall A))
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  let c := ε / ((b+1)*2)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨T,hT,k⟩ := approximates x t hd hc
  refine ⟨_,hT,fun y z hy hz r hr eqn => ?_⟩
  apply (BTMetric.rdist_le_dist ..).trans
  have u := k y (cut_rank hy) r hr
  have v := k z (cut_rank hz) r hr
  rw [band, eqn, ← band] at u
  rw [dist_comm] at v
  apply (mul_le_mul_of_nonneg_left ((dist_triangle ..).trans (add_le_add u v)) hb).trans
  calc
    b * _ ≤ (b+1) * (c*r+c*r) := by gcongr; simp
    _ = _ := by unfold c; field_simp; ring

end Treble
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
