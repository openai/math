module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.ClockFace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Range
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# Good Frobenii for the marked motive
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw
open Common P6.Higher Module Filter TensorProduct
open Weight (Fr)
open scoped Topology _root_.Matrix

open scoped _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.Dyadic

theorem inv_spectrum {X : Type} [AddCommGroup X] [Module ℂ X]
    {ρ : Representation ℂ (GalAbs ℚ) X} {g z}
    (h : z ∈ spectrum ℂ (ρ g)) : z⁻¹ ∈ spectrum ℂ (ρ g⁻¹) := by
  let u : (Module.End ℂ X)ˣ :=
    ⟨ρ g, ρ g⁻¹, by rw [← map_mul]; simp, by rw [← map_mul]; simp⟩
  exact spectrum.inv₀_mem_inv (a := u) h

variable (A : AV ℚ)

private theorem onV :
    ∀ᶠ fr in Fr.filter, ∀ z ∈ spectrum ℂ (ρV A fr.g), ‖z‖ = Real.sqrt fr.q := by
  have hv : Tendsto Fr.v Fr.filter cofinite := by
    apply Tendsto.mono_right _ (comap_cofinite_le fun v => v.p.val)
    rw [tendsto_comap_iff, Nat.cofinite_eq_atTop]
    exact Fr.tendsto_p
  filter_upwards [hv.eventually A.eventually_goodAt, Fr.eventually_ne_p little.val] with fr hd hn
  have hp : little ≠ fr.v.p := fun e => hn (congrArg Subtype.val e)
  rw [Fr.g, map_pow, spectrum.map_pow_of_pos _ fr.n_pos]
  rintro _ ⟨z, hz, rfl⟩
  have h : z⁻¹ ∈ (A.euler fr.v).roots := by
    rw [A.eulerCompatible.eq_frobPoly fr.v little hp,
      frobPoly_unramified _ _ _ (A.unram_ρVC _ hd _ hp), FPlace.frob_true,
      Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
      ← Module.End.mem_spectrum_iff_isRoot_charpoly]
    exact inv_spectrum hz
  have t := A.weight_good _ hd h
  rw [norm_inv, inv_inj] at t
  rw [norm_pow, t, ← fr.q_eq, Nat.cast_pow]
  symm
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), pow_right_comm,
    Real.sq_sqrt (by positivity)]

variable [A.BlochSetup]

theorem proj_surjective : Function.Surjective (proj A) :=
  A.smoothExact_G.surjective_onVpC _

private theorem expansion : ∃ e : Slot A ≃ₗ[ℂ]
    (GS.splitTorus ℚ (Fin A.rank)).VpC little,
    ∀ x, A.inclG.onVpC little (e x) = ∑ i, x i • tor A i := by
  let I : Fin A.rank → GS ℚ := fun _ => GS.Gm ℚ
  refine ⟨(LinearEquiv.piCongrRight fun _ => tateBasis).trans
    (GS.piVpC little I).symm.toLinearEquiv, fun x => ?_⟩
  change A.inclG.onVpC little ((GS.piVpC little I).symm (fun i => tateBasis (x i))) = _
  rw [GS.piVpC_symm_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← LinearMap.comp_apply, ← GS.onVpC_comp, tor, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
  rfl

theorem tor_independent : LinearIndependent ℂ (tor A) := by
  rw [Fintype.linearIndependent_iff]
  intro x hx i
  obtain ⟨e, h⟩ := expansion A
  rw [← h] at hx
  have : x = 0 := by
    apply e.injective
    apply A.smoothExact_G.injective_onVpC little
    rw [hx, map_zero, map_zero]
  exact congrFun this i

theorem ker_proj : (proj A).ker = Submodule.span ℂ (Set.range (tor A)) := by
  apply le_antisymm
  · intro w hw
    obtain ⟨v, rfl⟩ := (A.smoothExact_G.exact_onVpC little w).mp hw
    obtain ⟨e, h⟩ := expansion A
    obtain ⟨x, rfl⟩ := e.surjective v
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact proj_tor A i

theorem eventually_good : ∀ᶠ fr in Fr.filter, Good A fr := by
  filter_upwards [onV A, eventually_cycC] with fr hv hc
  refine ⟨hc, hv, ?_⟩
  have hq : (1 : ℝ) < fr.q := by exact_mod_cast fr.one_lt_q
  intro z hz
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
  have he := hw.apply_eq_smul
  by_cases hm : proj A w = 0
  · have h : (proj A).ker ≤ Module.End.eigenspace (ρW A fr.g) fr.q := by
      rw [ker_proj, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Module.End.mem_eigenspace_iff.mpr (by rw [rhoW_tor, hc])
    have he' := Module.End.mem_eigenspace_iff.mp (h hm)
    rw [he, smul_left_inj hw.2] at he'
    rw [he', Complex.norm_natCast]
    exact hq
  · have : Module.End.HasEigenvector (ρV A fr.g) z (proj A w) :=
      ⟨Module.End.mem_eigenspace_iff.mpr (by rw [← proj_rhoW, he, map_smul]), hm⟩
    rw [hv z (Module.End.hasEigenvalue_of_hasEigenvector this).mem_spectrum]
    simpa using Real.sqrt_lt_sqrt zero_le_one hq


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw
