module
public import OAI.NumberTheory.Langlands.FiniteRS.GCD.Statement
public import OAI.NumberTheory.Langlands.FiniteRS.PairAPI
public import OAI.NumberTheory.Langlands.FiniteRS.Crossing
import OAI.NumberTheory.Langlands.FiniteRS.GCD.Endpoints
import OAI.NumberTheory.Langlands.FiniteRS.GCD.Step

/-! # The GCD bridge -/

public section
namespace OAI.NumberTheory.Langlands.FiniteRS.GCD

theorem results_core (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [MeasurableSpace K] [BorelSpace K] [CrossingInput] [Theory] [PairTheory] :
    Results K where
  exists_standard := exists_standard
  quot := Standard.quot
  central := Standard.central
  dual := Standard.dual
  wh_dim hx _ hψ := (hx.line hψ).choose_spec.rank
  equal hn _ _ _ _ hx hy _ hψ _ hμ := equal_rank hn hx hy hψ hμ
  unequal := by
    intro m d hm π τ x y hx hy ψ hψ μ hμ j hj
    have := hμ.sigmaFinite
    induction j with
    | zero => exact unequal_zero hm hx hy hψ hμ
    | succ j ih => exact raise hψ hj (ih (by omega))

end OAI.NumberTheory.Langlands.FiniteRS.GCD
