module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Cue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tagged
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Layout.HdrPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Register

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Log

variable {C : Context}

namespace Ward

variable {W : WX C} {ps : List (Cut W.T)} {x : W.I} {c : ℝ}
variable (h : W.Ward ps x c) (m : W.Tagged ps x c) (V : Primary)
variable (d : W.T) {X Y : W.vpG (.rat _)}
variable (u : RepBy (((W.shelf ps 1).box d).secG (.rat _)) X)
variable (v : RepBy (((W.shelf ps (W.voice V x c)).box d).secG (.rat _)) Y)

include m

-- This API retains the concentration hypotheses. `pass_rear` omits them.
/-- Horizontal pair test for forest legs. -/
theorem pass :
    (cx : Concentrated (W.stage (.rat _) ps 1) d) →
    (cy : Concentrated (W.stage (.rat _) ps (W.voice V x c)) d) →
    (P : W.α → Pool C) → (hd : ∀ i, Disjoint (W.support i) (P i).supp) →
    ∃ e, (W.layout P hd h.toHolster.light).Pass V X Y (h.cue V d u v) e :=
  fun _ _ => h.pass_rear m .solo V d u v

end Ward
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
