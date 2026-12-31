module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.SignalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaDefs

/-!
# Encoding of the initial covariance for matching

We don't need details of how a packed covariance is encoded into
a (rough) symbol; just agreement of the corresponding `Rf.target`
with projecting and capping.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open SmoothBranching
open scoped Extensions.Matrix
open SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf
open scoped ContDiff Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped ComplexConjugate
sb_fix_matrix

variable [Freq] {Y : Mfd 3} [Pack Y] {I : Type} [Fintype I]
local notation "N" => Freq.N

structure Forecast (G : PBun Y I) (q q' : Hy (MSym 3 I I)) : Prop where
  rapid : RapidSym 0 q
  exact : Ev (target N q' = toPair
    (lpLow (N^2) ∘ₗ G.proj ∘ₗ qt 0 q ∘ₗ G.proj ∘ₗ lpLow (N^2)))

open SmoothBranching.DeckStat.Rh Filter

structure Seedable (S : Session) {I : Type} [Fintype I]
    (q : Spect I) (u : Toss → Hy (FSeq 3 I)) : Prop where
  ready : DeckStat.Rh.Ready S q u
  bounds : ∀ᶠ w in S.hp, Rf.Active (u w) ∧
    Ev (VRapid (u w) ∧ vflipConj (u w) = u w)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth
