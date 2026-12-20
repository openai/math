module

public import OAI.NumberTheory.BSD.Cat.Neutral.MapTensor
public import OAI.NumberTheory.BSD.C03.Strong.Pressure

/-!
# Strong extensions on neutrals

`F : Strong A B` induces `F.N` exact, volume preserving, faithful.
If also `[A.Ntensor] [B.Ntensor]`, this is monoidal.

If the functor on coherents is an equivalence (as for trimming), so is
the functor on neutrals.
-/

public section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC.Map

variable {A B : AC} (F : Map A B) [F.G.Vol] [F.PresDegree] [F.PresTilt]

instance (priority := low) : F.PresNeutral where
  neutral h := (F.root _).neutral_iff.mpr h

instance [F.C.EssSurj] : F.N.EssSurj where
  essSurj Y := by
    obtain ⟨X, ⟨e⟩⟩ := F.C.essSurj (B.nb Y).obj
    let Z : A.Bundle := ⟨X, _, A.η.root X, (F.free_iff ⟨e⟩).mp (B.nb Y).free⟩
    have h := (F.root Z).neutral_iff.mp ((B.nb_neutral Y).viaIso e.symm)
    exact ⟨Z.nobj h, ⟨B.ofNbIso _ _ ((F.bundle Z).ofIso (B.nb Y) e)⟩⟩

end OAI.NumberTheory.BSD.AC.Map
