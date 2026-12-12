module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.FixedBase
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.GaugeSize

/-!
# CurvePeriods metric estimate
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

open Filter Real FlagGeneration.GrowthBounds

private lemma buffer (A D : ℝ) : ∀ᶠ K : ℕ in atTop,
    ∀ x : ℝ, 2 ≤ x → Real.exp (A * log x) * D ≤ x^K := by
  obtain ⟨a,ha⟩ := exists_nat_gt A
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt D (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop (a+d)] with K k x hx
  have xp : 1 ≤ x := by linarith
  refine le_trans ?_ (pow_le_pow_right₀ xp k)
  rw [pow_add]
  apply mul_le_mul_of_nonneg
  · rw [← exp_log (show 0 < x^a by positivity),log_pow]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha.le (log_nonneg xp))
  · exact hd.le.trans (pow_le_pow_left₀ (by norm_num) hx _)
  all_goals positivity

theorem BoundaryVariation.sharp [Tangent.Current] {b : NearbyMark B} {V : PeriodVariation B n} (c : BoundaryVariation b V)
    (hv : V.Good) {S : Set B.D.Mark} (w : Window S) :
    ∃ K, Precise S c K := by
  obtain ⟨Z,T,k,z,_,tr⟩ := Trail.travel b w
  obtain ⟨h,R,l⟩ := c.lot
  obtain ⟨L,f⟩ := l.facet hv z
  obtain ⟨u,f⟩ := eventually_atTop.1 f

  obtain ⟨p,hp⟩ := HeightBound.exists_height (h,R)
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop p,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop u),
    buffer (k * cap V.vine.pair) (Fintype.card n * L)] with K two pk tk uk buf
  refine ⟨two,h,R,HeightBound.extend hp le_rfl pk,l.frame,?_⟩
  intro y hy d t hd bulk ht
  obtain ⟨x,hx,r⟩ := tr y hy d t hd bulk ((mul_le_mul_of_nonneg_right tk (by positivity)).trans ht)
  have v := (r hv).control (gauge_reads b hv y t) (gauge_reads b hv x t)
  rw [← map_inv, ← map_mul,both_complexify] at v
  obtain ⟨Δ,diag,est⟩ := f t (uk.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) hd).trans ht))
  specialize est x hx
  rw [both_complexify] at est
  refine ⟨Δ,diag,le_trans ?_ (buf (2*d) (by linarith))⟩
  have z' := mul_le_mul v est ((norm_nonneg _).trans (le_max_left ..)) (exp_pos _).le
  rw [mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left z' (Nat.cast_nonneg _))
  refine le_trans ?_ (both_mul _ _)
  rw [mul_assoc,mul_inv_cancel_left]

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
