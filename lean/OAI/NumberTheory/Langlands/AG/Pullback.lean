module

public import OAI.NumberTheory.Langlands.AG.Limits

/-!
# Pullbacks instance

For use with abstract bivariant operations. In concrete calculations,
prefer the explicit `Space.pb`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

instance chowHasPullbacks (k : Type) [CommRing k] : HasPullbacks (Space k) :=
  @hasPullbacks_of_hasLimit_cospan _ _
    (fun {_ _ _ f g} => (Space.pb.isPullback f g).hasPullback)

end OAI.NumberTheory.Langlands.AG
