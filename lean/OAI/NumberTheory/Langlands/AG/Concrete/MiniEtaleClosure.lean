module

public import OAI.NumberTheory.Langlands.AG.MiniEtaleBase
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.Diagonal
import OAI.NumberTheory.Langlands.AG.EtaleSource

/-!
# Closure of mini-étale test. Uses étale source locality once.
-/

public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

namespace Concrete

theorem miniEtaleAPI (k : Type) [Field k] : MiniEtaleAPI k := by
  let : EtaleSourceAPI k := etaleSourceAPI
  constructor
  intro U X V hx hu u _ hv hs he
  have : IsScheme U := by
    obtain ⟨p,_,_,_,Y,_,⟨e⟩⟩ := hu
    exact IsScheme.of_iso e.symm
  have hr : Representable u := Diag.cancel Representable
    (representable (u ≫ toPt X)) hx.diagonal.representable
  exact ⟨hu,hr.etale_descend hv.etale hs he⟩

attribute [scoped instance] miniEtaleAPI

end Concrete
end OAI.NumberTheory.Langlands.AG
