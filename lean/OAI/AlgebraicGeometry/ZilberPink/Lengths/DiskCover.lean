module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.DiskClipping
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.BoundedCost
import all OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.TailBound
import all OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ClippingEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Center

/-!
# Uniform disk shade

Adapts OAI.NumberTheory.Transcendence Tail.Enclose, Current.Frost.

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence

open PeriodBounds HodgeBounds DiagramBounds OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Nonstandard

def span (D T J ε : ℝ) :=
  let B := 40 * (T+J) * √D
  max (B / (ε/8) * B) 1

@[fun_prop] lemma span_budgeted :
    Budgeted fun x : ℝ × ℝ × ℝ × ℝ =>
      span x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold span
  fun_prop (disch := positivity)

lemma span_one (D T J ε : ℝ) : 1 ≤ span D T J ε := le_max_right ..

theorem shade [Digit] [OriginalSpaceLaws] [PeriodBounds.Arena.Facts]
    {D T J ε : ℝ} (d : 0 ≤ D) (hT : 0 ≤ T) (J0 : 0 ≤ J) (e : 0 < ε)
    {k : ℝ} {c : GateScale k} [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    (I : c.fuel.SynchronizedShift c.fuel.A)
    {Y : Type} [Alphabet Y] [AddCommGroup Y] (w : width Y ≤ D * Real.log k)
    {S : ℝ} {y : ℂ → c.fuel.A Y} (hy : DiskAt T S y) :
    Shade I J S (span D T J ε) ε y := by
  have large := one_lt_two.trans_le c.large
  have protect : Visor.Limit I (T+J) ε (span D T J ε) Y := by
    let B := 40 * (T+J) * √D
    let t := B / (ε/8)
    have ht : 0 ≤ t := by unfold t B; positivity
    have tiny : B / (1 + t) ≤ ε/8 := by
      rw [div_le_iff₀ (by positivity), mul_add, show ε/8*t = B by
        exact mul_div_cancel₀ _ (by positivity)]
      linarith

    exact Visor.withRecord I (Visor.receipt I
      (fun _ => Visor.calculus (uMac_pos large _)) d (add_nonneg hT J0) e large w
      rfl ht (le_max_left ..) tiny)
  let ρ : ℝ := Real.exp (-4*S/5)
  have rp : 0 < ρ := Real.exp_pos _
  let disk := Metric.closedBall (0:ℂ) 1
  have cir (z : Circle) : (z:ℂ) ∈ disk := by simp [disk]
  have into : Set.MapsTo ((ρ:ℂ) * ·) disk (specDom S) := by
    intro z hz
    rw [specDom, Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos rp]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show ‖z‖ ≤ 1 from by simpa [disk] using hz) rp.le
  have out : Set.MapsTo (· / (ρ:ℂ)) (specDom S) disk := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos rp, div_le_one rp]
    simpa [specDom, ρ] using hz
  let g (z : ℂ) := c.fuel.A.shift (y (ρ * z)) J
  have wh : WHolo g disk :=
    (hy.holo.comp (by fun_prop) (by fun_prop) into).map (c.fuel.A.wMap_shift _)
  let f : C(Circle, c.fuel.A Y) :=
    ⟨fun z => g z, wh.continuousOn.comp_continuous (by fun_prop) cir⟩
  obtain ⟨-,h⟩ := protect.record f (fun z => thaw_input J0 (hy.caps _ (into (cir z))))
  filter_upwards [h] with b hb
  obtain ⟨w,safe,near⟩ := hb
  refine ⟨fun z => fill w (z / ρ), (wholo_fill w).comp (by fun_prop) (by fun_prop) out,
    ⟨_, fun _ hz => safe _ (out hz)⟩, fun z hz => ?_⟩
  rw [dist_comm]
  apply (div_le_iff₀ (uMac_pos large _)).mpr
  have p := near _ (out hz)
  rw [← wh.eq_fill f (fun _ => rfl) (out hz)] at p
  dsimp only [g] at p
  rw [mul_div_cancel₀ _ (by exact_mod_cast rp.ne')] at p
  exact p

end OAI.AlgebraicGeometry.ZilberPink.Lengths
