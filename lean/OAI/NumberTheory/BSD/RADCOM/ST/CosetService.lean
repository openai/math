module

public import OAI.NumberTheory.BSD.RADCOM.C07.D.Turn
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Ready
public import OAI.NumberTheory.BSD.RADCOM.ST.ExcessDefs

public section

namespace OAI.NumberTheory.BSD.RADCOM.ST
open Filter
open scoped Quaternion

class CosetService [EvalTheory] : Prop where
  hasTurns {W : Coh} [W.Here] [W.TorComplete] {P : GoodSet} {G H : QGroup}
    {F : PhaseRF W P G} {R : Rotation (W.evalBase P) G}
    (h : F.Seeded R) (full : F.fam.IsRF P)
    (s : CosetGauge G H) (mem : ∀ p ω, (R.h p ω : ℍ) ∈ H) :
    F.HasTurns s
  coset {W : Coh} [W.Here] [W.TorComplete] {P : GoodSet} {G : QGroup}
    {F : PhaseRF W P G} {R : Rotation (W.evalBase P) G}
    (h : F.Seeded R) (full : F.fam.IsRF P)
    (U : Ultrafilter ℝ) (hU : U.toFilter ≤ atTop)
    (H : Subgroup (Z G)) (hH : IsClosed (H : Set (Z G))) (hs : (R.σ U).support ⊆ H) :
    ∀ x, R.α x ∈ H

end OAI.NumberTheory.BSD.RADCOM.ST
