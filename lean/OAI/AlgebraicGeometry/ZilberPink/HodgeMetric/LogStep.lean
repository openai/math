module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Punctures
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Semialgebraic
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SliceStep
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.RayEstimate
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SliceLift

/-!
# A log step
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

namespace Trail

open Metric Set

variable {V : PeriodVariation B n} (hv : V.Good)
include hv

lemma log_step (b : NearbyMark B) {y u} {L : ℝ} (hL : 1 ≤ L)
    {a : ℂ} {τ : ℂ} {s c}
    (k : Away s c a) (punct : holes B (center B y) u (Puiseux.q τ) ⊆ s)
    (hy : ‖Puiseux.q τ‖ ≤ 2*b.rad y)
    (reach : ∀ (v : ℝ), v ∈ Icc 0 1 → corridor B y u (v*a) ∧
      ‖Puiseux.q τ‖ ≤ 2*b.rad (leg B y u (v*a))) {N} (cnt : s.card ≤ N) :
    Step V (b.seat (leg B y u ((Real.exp (-L) : ℝ)*a)) τ)
      (b.seat (leg B y u a) τ)
      (64 * cap V.vine.pair * (((N:ℝ)+1) * ((c+1) * (2*Real.log (2*L+1))))) := by
  obtain ⟨p,pay,toll⟩ := k.toll cnt hL
  let path (v : ℝ) := (Real.exp v : ℂ)*a
  have f (v : ℝ) (h : v ∈ Icc (-L) 0) : Real.exp v ∈ Icc 0 1 :=
    ⟨(Real.exp_pos v).le,Real.exp_le_one_iff.mpr h.2⟩
  let yy v := leg B y u (path v)
  have yc : ContinuousOn yy (Icc (-L) 0) :=
    continuousOn_iff_continuous_domRestrict.mpr <|
      (leg_family B continuous_const continuous_const (y := fun _ => y)
        (a := fun _ => u) (s := fun v : Icc (-L) 0 => path v.val)
        (by unfold path; fun_prop)
        (fun v => (reach _ (f v.val v.prop)).1)).1
  let β v := b.seat (yy v) τ
  have bc : ContinuousOn β (Icc (-L) 0) :=
    b.cont.comp (yc.prodMk (continuousOn_const (c := τ))) (fun v hv => (reach _ (f _ hv)).2)
  rw [← show β 0 = b.seat (leg B y u a) τ by simp [β,yy,path]]
  apply (step_path hv (by linarith) β p _).mono
    (mul_le_mul_of_nonneg_left pay
      (mul_nonneg (by norm_num) (zero_le_one.trans cap_ge_one)))
  intro x hx
  obtain ⟨d,dp,diff,av⟩ := toll x hx
  let g z := splice (center B y + (Complex.exp z * a) • u) (Puiseux.q τ)
  have ga (z : ℂ) (i : Option ι) : AnalyticAt ℂ (fun w => g w i) z :=
    match i with
    | none => analyticAt_const
    | some _ => analyticAt_const.add
        ((analyticAt_id.cexp.mul analyticAt_const).mul analyticAt_const)
  have ok z (hz : z ∈ ball (x:ℂ) d⁻¹) : g z ∈ B.open.good :=
    (B.good_open _).mpr ⟨good_of_not (b.small _ _ hy).1
      (fun h => av z hz (punct h)), Puiseux.q_ne τ⟩
  have eq v (hv : v ∈ Icc (-L) 0) : xy B.open (β v) = g v :=
    (b.coord (yy v) τ (reach _ (f _ hv)).2).trans (by
      unfold yy path g
      rw [center_leg B _ _ _ (reach _ (f _ hv)).1, Complex.ofReal_exp])
  obtain ⟨j,jh,r⟩ := extend_slice _ (by positivity) hx (bc _ hx) g ga ok eq
  exact ⟨_,j,d,by positivity,jh,r,diff,(inv_inv d).le⟩

end Trail
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
