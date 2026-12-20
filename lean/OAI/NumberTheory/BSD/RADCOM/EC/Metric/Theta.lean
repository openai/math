module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Square
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.GeoBound
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.BandAPI
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Extend

/-!
# Green metric is the canonical metric on theta

We check the definition via the Kummer pair, the diagonal of the
biquadratic formula, and duplication for the Green function.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open CategoryTheory AG AG.Space

variable (E : Curve) {r : RP} (v : Abs r)

lemma geoSlack_clip (r) : E.geoSlack r = E.clip r (max 2 E.geo.Cgeo) := by
  cases r <;> rfl

/-- Log weights given by the Green function. -/
private def greenGauge : Gauge (E.X KB) :=
  fun _ w P => Real.log (E.greenV w ((E.project KB).symm P))

private lemma greenGauge_weight (P : E.Point KB) :
    E.greenGauge.weight v P.toProj = E.greenV v P := by
  change Real.exp (Real.log (E.greenV v ((E.project KB).symm (E.project KB P)))) = _
  rw [AddEquiv.symm_apply_apply, Real.exp_log (E.greenV_pos ..)]

private lemma greenPencil :
    Gauge.Pencil (E.theta KB) E.greenGauge (E.sk KB false) (E.sk KB true) where
  left := E.sk_mem ..
  right := E.sk_mem ..
  gen {_} P := by
    obtain ⟨_|_,h⟩ := P.kum_prim
    · exact .inl h
    · exact .inr h
  bound := by
    obtain ⟨N,hN,h⟩ := E.clip_le_kCost (max 2 E.geo.Cgeo)
    refine ⟨N,hN,fun {r} v P => ?_⟩
    obtain ⟨P,rfl⟩ := (E.project KB).surjective P
    rw [project_apply, greenGauge_weight, mul_comm]
    change E.greenV v P ^ 2 * max (v.abs P.toProj.x) (v.abs (P.toProj.z ^ 2)) ∈ _
    rw [map_pow]
    obtain ⟨hu,hl⟩ := E.greenV_xz v P
    have hh : E.geoSlack r ≤ kCost r N := E.geoSlack_clip r ▸ h r
    rw [Set.mem_Icc, inv_le_iff_one_le_mul₀' (kCost_pos _ hN)]
    exact ⟨hl.trans (mul_le_mul_of_nonneg_right hh (by positivity)), hu.trans hh⟩

open Lattes

/-- The scalar in the explicit Kummer duplication formula. -/
def dupScalar (P : E.Point KB) : KB := P.toProj.sqFactor P.toProj

lemma num_toProj (P : E.Point KB) :
    num E P.toProj.x (P.toProj.z ^ 2) = E.dupScalar P * ((2:ℕ) • P).toProj.x := by
  rw [two_nsmul, Point.toProj_add, dupScalar, Proj.dup_x, num]
  ring

lemma den_toProj (P : E.Point KB) :
    den E P.toProj.x (P.toProj.z ^ 2) = E.dupScalar P * ((2:ℕ) • P).toProj.z ^ 2 := by
  rw [two_nsmul, Point.toProj_add, dupScalar, Proj.dup_u, den]
  linear_combination -(4 * P.toProj.z ^ 2) * P.toProj.eqn

lemma dupScalar_ne (P : E.Point KB) : E.dupScalar P ≠ 0 :=
  Units.ne_zero _

lemma greenV_dupScalar (P : E.Point KB) :
    E.greenV v ((2:ℕ) • P) ^ 2 = v.abs (E.dupScalar P) * E.greenV v P ^ 8 :=
  E.greenV_dup v P _ (E.num_toProj P).symm (E.den_toProj P).symm

private theorem canonicalGreen :
    Gauge.IsCanonical (E.theta KB) E.greenGauge where
  tame := .pencil E.greenPencil
  double := by
    refine ⟨sqFactor (𝟙 _) (𝟙 _), ?_, sqFactor_isUnit _ _, ?_, fun {_} v P => ?_⟩
    · rw [two_nsmul (𝟙 _), Line.pull_nsmul]
      exact dupFactor_mem (𝟙 _)
    · change ((0 : E.Proj KB).sqFactor 0 : KB) = 1
      simp
    · obtain ⟨P,rfl⟩ := (E.project KB).surjective P
      change v.abs (E.dupScalar P) * _ =
        E.greenGauge.weight v ((2:ℕ) • E.project KB P) ^ 2
      rw [← map_nsmul, project_apply, project_apply, greenGauge_weight, greenGauge_weight,
        greenV_dupScalar]

theorem theta_canonical : (E.theta KB).Canonical :=
  ⟨_, E.canonicalGreen⟩

variable [(E.X KB).ProperConnected]

theorem gauge_theta (P : E.Point KB) :
    (E.theta KB).gauge v P.toProj = E.greenV v P := by
  rw [Line.gauge_eq E.canonicalGreen, greenGauge_weight]

theorem size_sz (P : E.Point KB) :
    (E.theta KB).size v (E.sz KB) P.toProj = E.deltaV v P := by
  rw [Line.size, gauge_theta, deltaV_proj, sz_apply, mul_comm]

theorem size_nsmul_theta (n : ℕ) (s : (E.X KB).Fn) (P : E.Point KB) :
    (n • E.theta KB).size v s P.toProj =
      v.abs (@s (LR.self KB) P.toProj) * E.greenV v P ^ n := by
  rw [Line.size, Line.gauge_nsmul, gauge_theta]

end OAI.NumberTheory.BSD.RADCOM.Curve
