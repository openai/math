module

public import OAI.NumberTheory.Langlands.AutCore
public import OAI.NumberTheory.Langlands.HilbRepCentral

/-!
# Cuspidal central character and centering
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Filter Topology
open MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

lemma HilbDual.diagonal_scalar {R : Type} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {τ : HilbDual (MGL n R)}
    {f : MGL n R → ℂ} (hf : f ∈ τ.diagonal) (z : Rˣ) :
    f (scalar (Fin n) z) = (τ.central z : ℂ) * f 1 := by
  rw [← τ.diagonal_rep] at hf
  obtain ⟨x, rfl⟩ := hf
  dsimp only
  rw [τ.ρ_scalar, inner_smul_right, map_one]
  rfl

lemma MGL.rat_scalar (z : Fˣ) :
    rat (scalar (Fin n) z) = scalar (Fin n) (Idele.principal F z) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  by_cases h : i = j <;> simp [scalar, h]

namespace UCusp

open Analysis.Langlands Langlands

variable (π : UCusp F n)

lemma central_principal (z : Fˣ) : π.base.central (Idele.principal F z) = 1 := by
  obtain ⟨f, hf⟩ := π.occurs
  apply Units.ext
  apply mul_right_cancel₀ hf.nonzero
  rw [← HilbDual.diagonal_scalar hf.coeff, Units.val_one, one_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [mul_one, ← Matrix.GeneralLinearGroup.scalar_commute, ← rat_scalar,
      hf.rational]

theorem central_onIdele : π.central.onIdele = π.base.central :=
  Classical.epsilon_spec (show ∃ χ : HeckeChar F, χ.onIdele = π.base.central from
    ⟨IdeleClass.lift _ π.central_principal, rfl⟩)

lemma ρ_scalar (z : Idele F) (x : π.rep) :
    π.rep.ρ (scalar (Fin n) z) x = (π.central.onIdele z : ℂ) • x := by
  rw [central_onIdele]
  exact π.base.ρ_scalar ..

lemma central_unitary : π.central.IsUnitary := by
  intro x
  induction x using IdeleClass.induction_on with | _ x =>
    rw [← HeckeChar.onIdele_apply, central_onIdele]
    exact π.base.central_unitary _

lemma central_splitUnit (t : Multiplicative ℝ) :
    π.central.onIdele (splitUnit n F t) =
      cpowHom (π.central.param / n) (logEquiv.symm t) := by
  change π.central (IdeleClass.split F (rpowHom (n : ℝ)⁻¹ (logEquiv.symm t))) = _
  apply Units.ext
  rw [π.central.apply_split, coe_cpowHom, coe_cpowHom,
    coe_rpowHom, Real.log_rpow (Units.coe_nnreal_pos _)]
  push_cast
  ring_nf

lemma centered_iff [NeZero n] : π.Centered ↔ π.central.param = 0 := by
  constructor
  · intro h
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    suffices π.central.param / n = 0 by simpa [hn] using this
    apply cpowHom_injective
    rw [cpowHom_zero]
    refine ContinuousMonoidHom.ext fun t => ?_
    obtain ⟨t, rfl⟩ := logEquiv.symm.surjective t
    rw [← central_splitUnit, central_onIdele]
    obtain ⟨x, hx⟩ := exists_ne (0 : π.rep)
    refine Units.ext (π.base.central_eq hx ?_)
    change π.rep.ρ (split n F t) x = (1 : ℂ) • x
    rw [h, one_smul]
    rfl
  · intro h t
    refine ContinuousLinearMap.ext fun x => ?_
    change π.rep.ρ (scalar _ (splitUnit n F t)) x = x
    rw [π.ρ_scalar, central_splitUnit, h, zero_div, cpowHom_zero]
    exact one_smul ℂ x

lemma re_central_param : π.central.param.re = 0 := by
  have h := π.central_unitary (IdeleClass.split F (logEquiv.symm (.ofAdd 1)))
  rw [π.central.apply_split, coe_cpowHom_exp, Complex.ofReal_one, mul_one,
      Complex.norm_exp] at h
  simpa using h

lemma central_param_eq :
    π.central.param = Complex.I * π.central.param.im := by
  apply Complex.ext <;> simp [π.re_central_param]

lemma witness_split {f} (hf : Witness π.base f)
    (t) (g : G) :
    f (split n F t * g) = (π.central.onIdele (splitUnit n F t) : ℂ) * f g := by
  obtain ⟨z, -, h⟩ := hf.phase t
  rw [central_onIdele]
  suffices (π.base.central (splitUnit n F t) : ℂ) = z by rw [h, this]
  apply mul_right_cancel₀ hf.nonzero
  rw [← HilbDual.diagonal_scalar hf.coeff]
  change l2Corr f (split n F t) = _
  rw [l2Corr, l2Corr, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← (split_commute ..).eq, h, mul_one, mul_left_comm]

lemma witness_isAutoL2 [NeZero n] (hc : π.Centered) {f} (hf : Witness π.base f) :
    IsAutoL2 f where
  continuous := hf.continuous
  rational := hf.rational
  split_inv t g := by
    rw [π.witness_split hf, central_splitUnit, π.centered_iff.mp hc, zero_div, cpowHom_zero]
    exact one_mul _
  memLp := hf.memLp

end UCusp

end OAI.NumberTheory.Langlands
