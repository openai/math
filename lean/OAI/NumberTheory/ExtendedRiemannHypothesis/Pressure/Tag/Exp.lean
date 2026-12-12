module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Exponential under addition for formal power series
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open PowerSeries

open scoped MvPowerSeries.WithPiTopology

private lemma nonarch_of_linear (A : Type*) [Ring A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsLinearTopology A A] : NonarchimedeanRing A where
  is_nonarchimedean U hU := by
    obtain ⟨N, hN, h⟩ := (IsLinearTopology.hasBasis_open_submodule A).mem_iff.mp hU
    exact ⟨⟨N.toAddSubgroup, hN⟩, h⟩

private lemma sum_mul {A : Type*} [CommRing A] [UniformSpace A]
    [IsTopologicalRing A] [IsUniformAddGroup A] [IsLinearTopology A A] [T2Space A]
    {f g : PowerSeries A} {s t u : A}
    (sf : HasSum (fun n => coeff n f) s) (sg : HasSum (fun n => coeff n g) t)
    (su : HasSum (fun n => coeff n (f * g)) u) : u = s * t := by
  have := nonarch_of_linear A
  have h := sf.summable.mul_of_nonarchimedean sg.summable
  rw [← su.tsum_eq, ← sf.tsum_eq, ← sg.tsum_eq,
    sf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal sg.summable h]
  simp only [coeff_mul]

variable {R : Type*} [CommRing R] [Algebra ℚ R] {σ : Type*}

private lemma exp_sum [UniformSpace R] [DiscreteUniformity R]
    {f : MvPowerSeries σ R} (hf : HasSubst f) :
    HasSum (fun n => coeff n (rescale f (exp (MvPowerSeries σ R))))
      (subst f (exp R)) := by
  rw [← coe_substAlgHom hf, substAlgHom_eq_aeval]
  convert! hasSum_aeval hf.hasEval (exp R) using 1
  ext n : 1
  rw [coeff_rescale, ← map_exp (algebraMap R (MvPowerSeries σ R)), coeff_map,
    Algebra.smul_def, mul_comm]

/-- Exponential of a sum, obtained by the Cauchy product in the coefficientwise topology
with discrete coefficient ring. -/
public theorem subst_exp_add {f g : MvPowerSeries σ R} (hf : HasSubst f) (hg : HasSubst g) :
    subst (f + g) (exp R) = subst f (exp R) * subst g (exp R) := by
  let : UniformSpace R := ⊥
  have : DiscreteUniformity R := ⟨rfl⟩
  apply sum_mul (f := rescale f (exp (MvPowerSeries σ R)))
    (g := rescale g (exp (MvPowerSeries σ R))) (exp_sum hf) (exp_sum hg)
  rw [exp_mul_exp_eq_exp_add]
  exact exp_sum (hf.add hg)

omit [Algebra ℚ R] in
public theorem subst_rescale (r : R) {f : MvPowerSeries σ R} (hf : HasSubst f)
    (g : PowerSeries R) :
    subst f (rescale r g) = subst (r • f) g := by
  rw [rescale_eq_subst, subst_comp_subst_apply (.smul_X' r) hf, subst_smul hf, subst_X hf]

end OAI.NumberTheory.ExtendedRiemannHypothesis
