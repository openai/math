module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Rear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Top
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScaleVP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Linear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardColumns


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Log
open scoped ObjLinear

variable {C : Context} (W : WX C)

namespace Ward

variable {W} {ps : List (Cut W.T)} {x : W.I} {c : ℝ}

noncomputable def jetRear (h : W.Ward ps x c) (r : W.Rear) (V : Primary) (p : Nat.Primes) :
    Columns ℚ_[p] (V.dR p) (W.stage (.towerPlus _ p) ps r.word)
      (W.stage (.towerPlus _ p) ps (r.voice V x c)) := by
  exact h.bow p r V

@[expose] noncomputable def jet (h : W.Ward ps x c) (V : Primary) (p : Nat.Primes) :
    Columns ℚ_[p] (V.dR p) (W.stage (.towerPlus _ p) ps 1)
      (W.stage (.towerPlus _ p) ps (W.voice V x c)) :=
  h.jetRear .solo V p

end Ward
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
