module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Grid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Coupling criterion for grid patches
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ

namespace Division

variable {T : Tower} {G : GS ℚ} (D : Division T G) {ι : Type} [Fintype ι]

def Coupling (b : Module.Basis ι ℤ G.betti) (S U V : DivTable T) (B C : ℝ) : Prop :=
  ∀ {σ : Ω →ₐ[ℚ] ℂ} {n : ℕ+} {w : ℚ} {d c : ℝ}, 0 < w → 0 ≤ d → 0 ≤ c →
    ∀ {A : D.Grid b σ U n} {A' : D.Grid b σ V n}, A.Bounded B → A'.Bounded B →
      ∀ {q : ℕ}, 0 < q → ∀ (s : Set (ι → ℕ)) {η : ℝ},
        C * (1 + (d + c)/w) * (q : ℝ)^(-(1/8 : ℝ)) ≤ η →
          (U.table S n w).CoupledOver (V.table S n w) σ.toRingHom
            (A.patch q s) (A'.patch q s) d c η

end Division
end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
