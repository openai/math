module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolBan

/-! Rational scalars on Banaches. -/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

namespace Ban

variable {𝕜 : Type} [RCLike 𝕜] {P : Probe.{u}}

instance : Linear ℚ (Ban 𝕜 P) :=
  restrictLinear _ (algebraMap ℚ ℝ)

variable {X Y : Ban 𝕜 P}

theorem smul_rat_hom (q : ℚ) (f : X ⟶ Y) :
    (q • f).hom = f.hom ≫ Y.scalar q := by
  rw [← Rat.cast_smul_eq_qsmul 𝕜]
  exact smul_hom ..

end Ban

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
