module

public import OAI.NumberTheory.Langlands.ContactAPI
import OAI.NumberTheory.Langlands.LambdaLemmas
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealBasic
import OAI.NumberTheory.Langlands.IdealExtend

/-! Weighted inversion for all positive cone representatives. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

open _root_.MeasureTheory TimeGroup Multiplicative Profile Arith

variable {B : Base} {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
  {m : PrimeMotion B.P G} (i : m.wave.Ω.map (MeasurableEquiv.inv _) = m.wave.Ω)

omit [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] in
private theorem relation (b : TimeGroup G → ℝ) (z : TimeGroup G) :
    Real.exp (z.1.toAdd / 2) • (scale z⁻¹ * b z⁻¹) =
    Real.exp (z⁻¹.1.toAdd / 2) • b z⁻¹ := by
  rw [smul_eq_mul, scale, ← mul_assoc, ← Real.exp_add, Prod.fst_inv, toAdd_inv,
    show z.1.toAdd / 2 + -z.1.toAdd = -z.1.toAdd / 2 by ring, smul_eq_mul]

include i

private theorem integral_inv (b : TimeGroup G → ℝ) :
    ∫ z, scale z⁻¹ * b z⁻¹ ∂m.intensity = ∫ z, b z ∂m.intensity := by
  rw [intensity, integral_lambda, integral_lambda]
  conv_rhs => rw [← i, integral_map_equiv]
  exact integral_congr_ae (.of_forall (relation b))

theorem ContactLaw.cone_check (h : m.ContactLaw) {b : TimeGroup G → ℝ}
    (hb : InCone m.intensity b) :
    let c := fun z => scale z⁻¹ * b z⁻¹
    InCone m.intensity c ∧ m.contactIdeal c = m.contactIdeal b := by
  let r := fun (b : TimeGroup G → ℝ) z => scale z⁻¹ * b z⁻¹
  have rev {b} (hb : InCone m.intensity b) : InCone m.intensity (r b) := by
    refine ⟨fun z => mul_nonneg (scale_pos _).le (hb.nonneg _), ?_⟩
    rw [intensity, integrable_lambda]
    have g := (integrable_lambda _).mp hb.integrable
    rw [← i, integrable_map_equiv] at g
    exact g.congr (.of_forall fun z => (relation b z).symm)
  refine ⟨rev hb,?_⟩
  obtain ⟨d,t,lim⟩ := h.finite.approx_seq hb
  have dc n := (t n).cone h.finite
  have hz n :
      ∫ z, ‖r (d n) z - r b z‖ ∂m.intensity = ∫ z, ‖d n z - b z‖ ∂m.intensity := by
    refine Eq.trans ?_ (integral_inv i (fun z => ‖d n z - b z‖))
    exact integral_congr_ae (.of_forall fun z => by
      dsimp only [r]
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (scale_pos _).le])
  have p := h.ideal.tendsto (.of_forall fun n => rev (dc n)) (rev hb)
    (by simp_rw [hz]; exact lim)
  have he n : m.contactIdeal (r (d n)) = m.contactIdeal (d n) := by
    let a : Profile G := ⟨d n, .of_continuous (t n).continuous (t n).compact, (t n).nonneg⟩
    rw [show r (d n) = a.adjoint.toFun by exact funext fun z => (a.adjoint_apply z).symm]
    exact h.ideal.check a ⟨(t n).continuous,(t n).away⟩
  simp_rw [he] at p
  exact tendsto_nhds_unique p (h.ideal.tendsto (.of_forall dc) hb lim)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
