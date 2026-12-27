module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardColumns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Derived

/-!
# Negative counterpart

The column system with an arbitrary rear is `jetNegRear`.
The negative-letter system uses the dual de Rham space
and is compatible with duality. See `Bight.lean`.
The duality operations are also imported here from the module
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Derived`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log
open scoped ObjLinear

variable {C : Context} (W : WX C)

abbrev negVoice (V : Primary) (x : W.I) (c : ℝ) : W.α → Wrd W.I :=
  fun _ => Wrd.ins (.minus V) x c

lemma negVoice_ok (V : Primary) (x : W.I) (c : ℝ) (b : W.b.Light) :
    W.Valid (W.negVoice V x c) :=
  ModelPlan.Valid.ins b W.allows (C.model.mem_alphabet _) _ (Bound.Lin.const ..)

section
variable {W}

abbrev Rear.negVoice (r : W.Rear) (V : Primary) (x : W.I) (c : ℝ) :=
  r.after (W.negVoice V x c)

lemma Rear.negVoice_ok (r : W.Rear) (V : Primary) (x : W.I) (c : ℝ) (l : W.b.Light) :
    W.Valid (r.negVoice V x c) :=
  r.valid_after (W.negVoice_ok V x c l)

end

namespace Ward
variable {W} {ps : List (Cut W.T)} {x : W.I} {c : ℝ}

noncomputable def jetNegRear (h : W.Ward ps x c) (r : W.Rear) (V : Primary) (p : Nat.Primes) :
    Columns ℚ_[p] (Module.Dual ℚ_[p] (V.dR p))
      (W.stage (.towerPlus _ p) ps r.word)
      (W.stage (.towerPlus _ p) ps (r.negVoice V x c)) := by
  exact h.arc p r V

@[expose] noncomputable def jetNeg (h : W.Ward ps x c) (V : Primary) (p : Nat.Primes) :
    Columns ℚ_[p] (Module.Dual ℚ_[p] (V.dR p))
      (W.stage (.towerPlus _ p) ps 1)
      (W.stage (.towerPlus _ p) ps (W.negVoice V x c)) :=
  h.jetNegRear .solo V p

end Ward
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
