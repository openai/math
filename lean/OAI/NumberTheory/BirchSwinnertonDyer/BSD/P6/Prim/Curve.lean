module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Delta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Arch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeComplex

/-!
# The curve in a palette
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
open scoped ComplexConjugate Analytic
section
variable (d : WeierstrassCurve ℚ) [d.IsElliptic] (K : Type) [RCLike K]

def flatExp : K →+ (Cubic.ec d).pts K :=
  ((Cubic.ec d).expOver K).comp (dtOver d K).symm.toLinearMap.toAddMonoidHom

theorem flatExp_def (z : K) :
    flatExp d K z = (Cubic.ec d).expOver K ((dtOver d K).symm z) := rfl

theorem continuous_flatExp : Continuous (flatExp d K) :=
  (Cubic.ec d).continuous_expOver.comp ((dtOver d K).symm.toLinearMap.continuous_of_finiteDimensional)

theorem flatExp_surjective : Function.Surjective (flatExp d ℂ) :=
  (Cubic.ec d).surjective_expOver_complex.comp (dtOver d ℂ).symm.surjective

variable {K} {L : Type} [RCLike L]

theorem map_flatExp (f : K →ₐ[ℚ] L) (hf : Continuous f) (z : K) :
    (Cubic.ec d).mapPts f (flatExp d K z) = flatExp d L (f z) := by
  rw [flatExp_def, flatExp_def, (Cubic.ec d).mapPts_expOver f hf]
  congr 1
  apply (dtOver d L).injective
  refine (dtOver_map _ _ f.comp_algebraMap _).trans ?_
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; rfl

end

class Palette extends Plate where
  eqn : WeierstrassCurve ℚ
  [elliptic : eqn.IsElliptic]
  eqn_a₁ : eqn.a₁ = 0
  eqn_a₂ : eqn.a₂ = 0
  eqn_a₃ : eqn.a₃ = 0
  Omega : ℝ
  Omega_pos : 0 < Omega
  periods (z : ℂ) : flatExp eqn ℂ (Omega * z) = 0 ↔ ∃ a, gArch a = z

export Palette (eqn eqn_a₁ eqn_a₂ eqn_a₃ Omega Omega_pos)
attribute [reducible] Palette.eqn
attribute [instance] Palette.elliptic
attribute [simp] eqn_a₁ eqn_a₂ eqn_a₃

abbrev waveConj := (Complex.conjAe.restrictScalars ℚ).toAlgHom

variable [Palette]

abbrev refE := Cubic.ec eqn

theorem Omega_ne : (Omega : ℂ) ≠ 0 := by exact_mod_cast Omega_pos.ne'

/-- Complex analytic uniformization with periods 1 and gRoot. -/
def wave : ℂ →+ refE.pts ℂ :=
  (flatExp eqn ℂ).comp (AddMonoidHom.mulLeft (Omega : ℂ))

variable (z : ℂ)

theorem wave_def : wave z = flatExp eqn ℂ (Omega * z) := rfl

theorem continuous_wave : Continuous wave :=
  (continuous_flatExp ..).comp (continuous_const.mul continuous_id)

theorem wave_surjective : Function.Surjective wave := by
  intro P
  obtain ⟨v, rfl⟩ := flatExp_surjective eqn P
  refine ⟨v / Omega, ?_⟩
  rw [wave_def, mul_div_cancel₀ _ Omega_ne]

theorem wave_eq_zero : wave z = 0 ↔ ∃ a, gArch a = z :=
  Palette.periods z

@[simp] theorem wave_gArch (a : Gauss ℤ) : wave (gArch a) = 0 :=
  (wave_eq_zero _).mpr ⟨_, rfl⟩

theorem map_wave_conj : refE.mapPts waveConj (wave z) = wave (conj z) := by
  rw [wave_def, wave_def, map_flatExp _ _ Complex.continuous_conj, map_mul]
  exact congrArg _ (congrArg (· * waveConj z) (Complex.conj_ofReal Omega))

def waveVelocity : refE.LieOver ℂ := (dtOver eqn ℂ).symm Omega

theorem dt_waveVelocity : dtOver eqn ℂ waveVelocity = Omega :=
  LinearEquiv.apply_symm_apply ..

theorem wave_exp : wave z = refE.expOver ℂ (z • waveVelocity) := by
  rw [wave_def, flatExp_def, mul_comm]
  exact congrArg (refE.expOver ℂ) (map_smul (dtOver eqn ℂ).symm z (Omega : ℂ))

theorem hasDerivAt_t_wave : HasDerivAt (fun z => t (wave z)) Omega 0 := by
  simp_rw [wave_exp]
  rw [← dt_waveVelocity]
  exact (regular_t _ _).2

@[simp] theorem y_neg_ref {K : Type} [Field K] [Algebra ℚ K] (P : refE.pts K) :
    y (-P) = -y P := by
  rcases eq_or_ne P 0 with rfl|h
  · simp
  simp [y_neg h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
