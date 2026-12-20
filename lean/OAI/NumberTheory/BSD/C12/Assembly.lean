module

public import OAI.NumberTheory.BSD.C12.Recover.Window
public import OAI.NumberTheory.BSD.C12.Division.API
public import OAI.NumberTheory.BSD.C12.Test.Alignment

public section
open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C12

class AssemblyAPI : Prop where
  goal {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {a : ℕ}
      (R : Recover.Realization s a) (E : Geo) (hG : G.Standard) (ha : 0 < a) :
    ∃ J : Type, ∃ t : D.Screen J, t.Goal E a

theorem assembly [Recover.WindowAPI] [DivisionAPI] [Deck.ScreenAPI] [AlignmentAPI] :
    AssemblyAPI where
  goal R E hG _ := by
    obtain ⟨v, hv, hw⟩ := Recover.WindowAPI.exists_window E R
    obtain ⟨J, t, prim⟩ := DivisionAPI.exists_prim hw
    exact ⟨J, t, AlignmentAPI.goal hG hv prim.some⟩

end OAI.NumberTheory.BSD.C12
