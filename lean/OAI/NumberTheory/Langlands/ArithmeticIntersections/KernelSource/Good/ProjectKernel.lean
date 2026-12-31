module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Sb.SbPair
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Late-width packets see rational cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good

open CategoryTheory.Langlands

open scoped Ac

open ArithmeticIntersections

open Filter Arith

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  {R : Arith} [Ambient R] {P : PrimePlaces R}
  {k : KernelSource R G} {s : Sample P G} {m w : ℝ} {A : R.Bundle} {X : A.Cut}

private lemma capacity_deficit (hr : A.Rational X) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ w in atTop, ∀ v : ℝ, 0 ≤ v →
      (w - max (w-v) 0) * rk X -
      (A.degree.capacity X w - A.degree.capacity X (w-v)) ≤ v * δ := by
  let d := R.deg (A.sat X).obj
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ((A.degree.capacity X 0 - d) / δ)]
    with w hw hw' v hv
  have h : w * (rk X - δ) ≤ A.degree.capacity X w - A.degree.capacity X 0 := by
    have hd : ↑d ≤ A.degree X := by rw [Bundle.degree_apply, hr.d_eq]
    linarith only [(A.degree.le_capacity w le_rfl hd), (div_le_iff₀ hδ).mp hw']
  rcases le_total w v with hwv|hvw
  · rw [max_eq_right (by linarith), sub_zero]
    have hc : A.degree.capacity X (w-v) ≤ A.degree.capacity X 0 :=
      A.degree.capacity_monotone X (by linarith)
    linarith only [hc, h, mul_le_mul_of_nonneg_right hwv hδ.le]
  · rw [max_eq_left (by linarith), sub_sub_cancel]
    let t := v / w
    have ht : 0 ≤ t := div_nonneg hv hw.le
    have htw : t * w = v := div_mul_cancel₀ _ hw.ne'
    have hc := A.degree.capacity_convex X 0 w ht
      (sub_nonneg.mpr ((div_le_one hw).mpr hvw)) (add_sub_cancel ..)
    change A.degree.capacity X (t * 0 + (1 - t) * w) ≤
      t * _ + (1 - t) * _ at hc
    rw [mul_zero, zero_add, sub_mul, one_mul, htw] at hc
    have hh := mul_le_mul_of_nonneg_left h ht
    rw [← mul_assoc, htw] at hh
    linarith only [hh, hc]

private lemma dist_eq {L : Type} [Lattice L] [Ranked L] (x y c : L) :
    rdist (x ⊔ c) (y ⊔ c) =
    2 * gap x (y ⊔ c) + (gap y c - gap x c) := by
  unfold rdist
  simp only [gap_eq, show (x ⊔ c) ⊔ (y ⊔ c) = x ⊔ (y ⊔ c) by ac_rfl,
    sup_comm (y ⊔ c) (x ⊔ c)]
  ring

variable [KernelAPI]

private lemma prior_zero (hk : k.Good s m) (hw : 0 ≤ w) (hx : s.Core A X) :
    k.prior s w A X 0 = k.sections s w A X := by
  refine eq_of_le_of_rk_ge inf_le_left ?_
  rw [hk.sectionLaws.rk_sections hw hx, hk.sectionLaws.rk_prior hw hx]
  simp

private lemma credit (hk : k.Good s m) (hw : 0 ≤ w) (hx : s.Core A X)
    (f : Profile G) (z : TimeGroup G) :
    let c := (tLeft A.gen).sub (k.ker w (f.right z))
    gap ((tRight (k.T w).gen).sub (s.act A z X)) c - gap (k.sections s w A X) c =
    k.mult * ((w - max (w-f.mass) 0) * rk X -
      (A.degree.capacity X w - A.degree.capacity X (w-f.mass))) := by
  dsimp only
  have h1 : rk ((tRight (k.T w).gen).sub (s.act A z X)) = k.mult * w * rk X := by
    rw [← hk.source.rank hw, ← hk.sample.action.rk_act hx z]
    exact (tRight_scales _).sb_mul _
  rw [gap, gap, h1, Sb.rk_cyl_inf, hk.rk_ker hw, hk.sample.action.rk_act hx z,
    hk.sectionLaws.rk_sections hw hx, ← KernelSource.prior,
    hk.sectionLaws.rk_prior hw hx, Profile.mass_right]
  ring

/-- Recovery of a rational core cut (and its translates) from the image of
sections in a thin packet at large width. Error uniform also in late width. -/
theorem project_uniform (hk : k.Good s m) (hx : s.Core A X) (hr : A.Rational X)
    {ε : ℝ} (he : 0 < ε) :
    ∃ w₀ : ℝ, ∀ᶠ f in Profile.thin G, ∀ w : ℝ, w₀ ≤ w → ∀ z : TimeGroup G,
      dist (k.sections s w A X ⊔ (tLeft A.gen).sub (k.ker w (f.right z)))
        (k.test s w A X f z) ≤ k.mult * f.mass * ε := by
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨w₀,hdef⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 0).and (capacity_deficit hr hδ))
  refine ⟨w₀, ?_⟩
  filter_upwards [KernelAPI.jet m hx hδ] with f hf w hw' z
  obtain ⟨hw, hd⟩ := hdef w hw'
  have hg : gap (k.sections s w A X) (k.test s w A X f z) ≤ k.mult * f.mass * (ε/3) := by
    simpa only [prior_zero hk hw hx, zero_add, test] using hf hk hw 0 z
  rw [dist_eq_rdist, test, Sb.boxPlus, dist_eq, credit hk hw hx]
  refine (add_le_add (mul_le_mul_of_nonneg_left hg (by norm_num))
    (mul_le_mul_of_nonneg_left (hd _ f.mass_nonneg) hk.source.mult_pos.le)).trans ?_
  exact le_of_eq (by ring)

theorem project (hk : k.Good s m) (hx : s.Core A X) (hr : A.Rational X)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w in atTop, ∀ᶠ f in Profile.thin G,
      dist (k.sections s w A X ⊔ (tLeft A.gen).sub (k.ker w f))
        (X.boxPlus (k.ker w f)) ≤ k.mult * f.mass * ε := by
  obtain ⟨w₀, h⟩ := hk.project_uniform hx hr he
  filter_upwards [eventually_ge_atTop w₀] with w hw
  filter_upwards [h] with f hf
  simpa [test, hx.act_one] using hf w hw 1

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good
