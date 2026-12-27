module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Board
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Acyclic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.GenericGrid

/-!
# Specialize GenericGrid to a Context
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter MeasureTheory
open scoped Topology ENNReal

namespace BSD.P4.Spec

open BSDSpec.Ports
open P3 P3.Vol P3.Dyad P3.Jensen P3.Paired

variable (C : Context)

abbrev grid (Q : Pair (Ban ℂ C.R.sat) (ZMod 2)) : Grid (board C ℂ) Q.R :=
  gGrid C.R.q.up Q

theorem hasTorsion (F : Pair (Entire (Ban ℂ C.R.sat)) (ZMod 2)) (h : RapidSeries F)
    (hp : ∀ᵐ z : ℂ ∂volume, ∀ i, IsIso ((F.map (Entire.eval z)).blocks.p i))
    (z : ℂ) (hz : Acyclic (F.map (Entire.eval z))) :
    HasTorsion (grid C (F.map (Entire.eval z))) (τ (F.map (Entire.eval z))) :=
  gHasTorsion C.R.q.up F h hp z hz

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
