module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Scale.Cutoff
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements
import OAI.AlgebraicGeometry.ZilberPink.Grid.Theta.Estimate
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SlowClass
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SlowClassProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.RowHeatProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.RowHeatResults

/-!
Quantitative heat-to-row estimate, cf. PeriodBounds.SweepEstimates.SlowClass and CruiseProof.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Tuning
open OAI.NumberTheory.Transcendence.PeriodBounds

open SweepEstimates Vec
open scoped UpperHalfPlane Kinetic Compass Season Stoker Aura
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Aura.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.CurtainClaim.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.HeatingClaim.holds

abbrev rho (e : Engine) := Real.log e.k
def localShift (e : Engine) := rho e ^ (3 / 5 : ℝ)
abbrev Pod' (e : Engine) := Pod e.arena
abbrev Ready (e : Engine) := Clamped (A := e.arena) e.k cutoff
def flight (e : Engine) (x y : Pod' e) := e.k * gauge.H x y

private lemma square (e : Engine) (z : ℍ) :
    disk (beacon e false) (beacon e true) z = CuspComparison.constellation Bool (Theta.activation e) z := by
  conv_lhs => rw [← z.toSL2R_smul_I]
  rw [Mission.facts.disk_smul (beacon_maxwell _ _) (beacon_maxwell _ _),
      Mission.facts.disk_I]
  unfold beacon
  rw [cayley_square (Theta.activation_maxwell e), scene_cfamily]
  rfl

def sumSq (e : Engine) (x : Row e.arena) :=
  dist x.1 (beacon e false)^2 + dist x.2 (beacon e true)^2

lemma sumSq_nonneg (e : Engine) (x) : 0 ≤ sumSq e x := by unfold sumSq; positivity

lemma sq_tri {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    dist x z ^ 2 ≤ 2 * (dist x y ^ 2 + dist y z ^ 2) :=
  (pow_le_pow_left₀ dist_nonneg (dist_triangle _ _ _) _).trans add_sq_le

lemma sq_chain {X : Type*} [PseudoMetricSpace X] (x y z w : X) :
    dist x w ^ 2 ≤ 4 * (dist x y ^ 2 + dist y z ^ 2 + dist z w ^ 2) := by
  linarith [sq_tri x z w, sq_tri x y z, sq_nonneg (dist z w)]

lemma scud_ineq {e : Engine} (hr : 1 ≤ rho e) :
    1 ≤ localShift e ∧ √(rho e) ≤ localShift e ∧ localShift e ≤ rho e ∧ rho e ≤ localShift e * localShift e := by
  have hs : √(rho e) ≤ localShift e := by
    rw [Real.sqrt_eq_rpow]; apply Real.rpow_le_rpow_of_exponent_le hr; norm_num
  exact ⟨((Real.one_le_sqrt.mpr hr).trans hs),hs,
    Real.rpow_le_self_of_one_le hr (by norm_num),
    (Real.mul_self_sqrt (zero_le_one.trans hr)).symm.trans_le
      (mul_self_le_mul_self (Real.sqrt_nonneg _) hs)⟩

theorem reactor : ∃ P : ℕ, ∀ e : Engine, ↑P ≤ e.k → 1 ≤ rho e →
    ∀ x : Row e.arena, SetRow e.k cutoff x →
      let y := step e.k cutoff x
      sumSq e y ≤ P * (localShift e + sumSq e x) ∧
      flight e y.1 y.2 * localShift e ≤ P * (localShift e + sumSq e x) := by
  obtain ⟨R⟩ := SurfaceMetric.Triad.reef
  obtain ⟨M,t⟩ := Theta.estimate R Bool
  obtain ⟨N,hN⟩ := beacon_clamp
  let a := R.g.area.real Set.univ
  have ha : 0 < a := area_pos R
  obtain ⟨P,hP⟩ := exists_nat_ge
    (max (max (M : ℝ) (N : ℝ))
     (max (4*(M*3 + 1) + 4*N) (4*(M*3)/a + error/2)))
  simp only [max_le_iff] at hP
  refine ⟨P, ?_⟩
  intro e hk hr x hx
  have k0 := zero_lt_one.trans_le e.fuel.k_one
  obtain ⟨hs,hroot,_⟩ := scud_ineq hr
  let w := localShift e + sumSq e x
  have hs' : localShift e ≤ w := le_add_of_nonneg_right (sumSq_nonneg ..)
  have hx' : sumSq e x ≤ w := le_add_of_nonneg_left (zero_le_one.trans hs)
  have hw := hs.trans hs'
  have w0 := zero_le_one.trans hw
  have hmk := hP.1.1.trans hk
  have curtains : Curtains e.arena gauge e.k cutoff :=
    CurtainClaim.curtains Meter.canonical e.fuel.k_one _
  have hd (z) : dist (disk x.1 x.2 z) (CuspComparison.constellation Bool (Theta.activation e) z) ≤
      √(sumSq e x) := by
    apply Real.le_sqrt_of_sq_le
    rw [← square, Mission.facts.disk_dist, Laws.domains.dist_pair]
    exact le_rfl
  have before := t e hmk _ (disk_heat (curtains.inputs hx.1 hx.2).2 R) _
    (CuspComparison.shallow e.k) hd (hmk.trans (le_mul_of_one_le_right k0.le hs))
  have warmth : Warmth e.arena gauge e.k cutoff :=
    HeatingClaim.warmth Meter.canonical e.fuel.k_one _
  obtain ⟨arc,sim,_⟩ := warmth.identifies hx
  rw [sim,StepProfileLaws.fee R Meter.canonical arc] at before
  have hc :
      ↑M * Theta.costScale e.k √(sumSq e x) (CuspComparison.shallow e.k) ≤ M*3*w := by
    rw [Theta.costScale, Real.sq_sqrt (sumSq_nonneg ..),
      CuspComparison.shallow, mul_div_cancel_left₀ _ k0.ne', mul_assoc _ 3]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    change localShift e + sumSq e x + (√(rho e) + 1) ≤ _
    unfold w
    linarith only [hroot,hs,sumSq_nonneg e x]
  let y := heated e.k x
  constructor
  · have move := (before.1 UpperHalfPlane.I).trans hc
    rw [Mission.facts.disk_dist, Laws.domains.dist_pair] at move
    have m : sumSq e y ≤ 2 * ((M*3 + 1)*w) := by
      unfold sumSq y
      unfold sumSq at hx'
      linarith only [sq_tri (heated e.k x).1 x.1 (beacon e false),
        sq_tri (heated e.k x).2 x.2 (beacon e true),move,hx']
    have post (z : Pod' e) (i) :
        dist (clamp e.k cutoff z) (beacon e i) ^ 2 ≤
          2 * (dist z (beacon e i) ^ 2 + N * w) := by
      refine (sq_tri _ (clamp e.k cutoff (beacon e i)) _).trans ?_
      have b := (hN e (hP.1.2.trans hk) i).trans
        (le_mul_of_one_le_right (Nat.cast_nonneg _) hw)
      gcongr
      exact dist_clamp ..
    refine (add_le_add (post y.1 false) (post y.2 true)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hP.2.1 w0)
    unfold sumSq at m
    linarith only [m]
  · refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (curtains.expense arc) k0.le) (zero_le_one.trans hs)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hP.2.2 w0)
    rw [mul_add, add_mul, add_mul]
    refine add_le_add ?_ ?_
    · rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      have bill := before.2.trans hc
      change e.k * localShift e * (a * _ / 4) ≤ _ at bill
      linear_combination 4 * bill
    · rw [← div_div, mul_div_cancel₀ _ k0.ne']
      exact mul_le_mul_of_nonneg_left hs' (by unfold error; positivity)

end OAI.AlgebraicGeometry.ZilberPink.Grid.Tuning
