module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Support
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Link
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Axial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Full
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Kit.RealDim

/-!
## Full requirements linking a realization to a joint package

For downstream use this hypothesis is packaged non-exposed as
`[R.World]` to save import costs.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory

structure HeavyWorld (R : Realization) : Prop where
  dimensioned :
    ∃ D : R.P.k.RealDim, ∀ {X Y} (f : X ⟶ Y), R.P.loss f = ENNReal.ofReal (D.loss f)
  transport : R.Transport
  supports : R.ProbeSupport
  axial : R.AxialLaws
  symm_maps_jet (g D i p tag a x t) :
    (R.symm g).Maps (R.jet D i p tag a x t)
      (R.jet (Box.reindex (g none) D) (g none i) p tag a x t)
  linked : ∃ (u : Factorial) (J : Joint u), J.Full ∧
      R.jetFilter = u.u ∧ Nonempty (R.Link J.W J.j)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
