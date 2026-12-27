module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.RailTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Coast

/-!
# Combining all hypotheses
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
variable {C : Type*} [Category* C] [Abelian C]
variable {A B : Sample p}

attribute [local instance] Abelian.hasFiniteBiproducts

open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
variable {V : Type}

variable [LinearOrder ι] [Finite V]

/-- Hypotheses for the factorization theorem. -/
structure Coast.Fair (F : Coast p V C) (ℓ : ℝ) (bw : ι → ℝ)
    (fee : V → ℝ → ℝ → ℝ) (U W Fin : C → Prop) : Prop where
  pos : 0 < ℓ
  motion (v) : (F.tide v).Motion ℓ bw (fee v)
  tested : Tested F.Y ℓ bw
  tested' : Tested F.Z ℓ bw
  clear : F.Clear
  calm : F.Calm U W Fin

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
