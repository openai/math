module
public import OAI.NumberTheory.Langlands.FiniteRS.API
public import OAI.NumberTheory.Langlands.FiniteRS.Classic
import OAI.NumberTheory.Langlands.FiniteRS.IntegrationProof
import OAI.NumberTheory.Langlands.FiniteRS.InputClosure
import OAI.NumberTheory.Langlands.FiniteRS.Balance
import OAI.NumberTheory.Langlands.FiniteRS.Closure

/-! Corollary: the classic j=0 equation for all unequal ranks. -/

public section

namespace OAI.NumberTheory.Langlands.FiniteRS
open _root_.MeasureTheory BZ

theorem classic {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [MeasurableSpace K] [BorelSpace K] {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    {x y : Irr K} (gx : x.Generic) (gy : y.Generic)
    {m l : ℕ} (hm : 0 < m) (hx : x.rank = m+(l+1)) (hy : y.rank = m)
    {μ : Measure (MGL m K)} (hμ : IsMeasure μ) :
    (∀ W ∈ Whittaker ψ (x.repAt hx), ∀ W' ∈ Whittaker ψ⁻¹ (y.repAt hy),
      ClassicFE ψ μ W W' (signedGamma ψ x y).val) ∧
    ∃ W ∈ Whittaker ψ (x.repAt hx),
      ∃ W' ∈ Whittaker ψ⁻¹ (y.repAt hy), frontZ μ W W' = 1 := by
  have := theory
  have := fourier K
  have := jacobian K
  have p := Theory.pivot hψ gx gy hm hx hy hμ
  exact ⟨fun _ h _ h' => p.classic hψ hμ h h',p.classic_test hψ⟩

end OAI.NumberTheory.Langlands.FiniteRS
