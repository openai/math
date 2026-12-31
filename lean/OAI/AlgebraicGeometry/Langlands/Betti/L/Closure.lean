module

public import OAI.NumberTheory.Langlands.AG.Cartier
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Concert
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.GeoAPI
public import OAI.AlgebraicGeometry.Langlands.Betti.Z.Diamond
public import OAI.AlgebraicGeometry.Langlands.Betti.An.CAPI
public import OAI.AlgebraicGeometry.Langlands.Betti.Analytic
import OAI.AlgebraicGeometry.Langlands.Betti.UClosure
import OAI.AlgebraicGeometry.Langlands.Betti.L.Polish

/-! # Diamond via any Spectra -/

public section
namespace OAI.AlgebraicGeometry.Langlands.Betti.L

open NumberTheory.Langlands.AG EtaleTheory HTheory

theorem diamond [Concrete] [CartierAPI] (g : GeoAPI ℂ) (a : AnalyticClaim) (c : An.Claims)
    (h : DR.Concert) (hs : Z.Sink Bt.theory) (ht : Z.Thin _ Bt.fil) :
    ∃ l : DR.Chern ℂ, ∃ f : Z.Map (DR.theory l) Bt.theory, Z.Diamond DR.Fil f := by
  exact ⟨_, polish (spectra fun _ => c.nice) g a c hs ht⟩

end OAI.AlgebraicGeometry.Langlands.Betti.L
