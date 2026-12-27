module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Windows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.P2

namespace BSD.P4.Interp.DivTable

local notation "Ω" => AlgebraicClosure ℚ

structure AllWindows {T : Tower} (U S : DivTable T) (n : ℕ+) (M : ℕ) (B : Pole) : Prop where
  nonneg : 0 ≤ B
  pin : B.IsPin
  arch (v : AbsPlace) (σ : Ω →+* ℂ) (h : ∀ z, ‖σ z‖ = v.abs z) :
    U.Windows S n σ M (B (.inl v))
  finite {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
      [IsAlgClosed K]
      (v : AbsPlace) (σ : Ω →+* K) (h : ∀ z, ‖σ z‖ = v.abs z) :
    U.Windows S n σ M (B (.inl v))

end BSD.P4.Interp.DivTable

end OAI.NumberTheory.BirchSwinnertonDyer
