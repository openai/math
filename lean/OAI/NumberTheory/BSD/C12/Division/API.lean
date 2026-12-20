module

public import OAI.NumberTheory.BSD.C12.Division.Window
public import OAI.NumberTheory.BSD.C12.Test.Prim
public import OAI.NumberTheory.BSD.C12.Diag.Sum

public section

namespace OAI.NumberTheory.BSD.C12

open Deck C11
open RankCircuits.EC (Geo)
open Filter (hyperfilter)

class DivisionAPI : Prop where
  prim {G : PhaseGroup} {D : Deck G} {I : Type} {a : ℕ}
    {s : D.Screen I} {E : Geo} {v : Fin (4*a) → Multi a}
    (hw : ∀ ε, 0 < ε → Nonempty (s.Window E v ε))
    (S : Screen.Sum (hyperfilter ℕ) (fun _ => s)) :
    Nonempty (S.screen.Prim E v)

theorem DivisionAPI.exists_prim [DivisionAPI] [ScreenAPI]
    {G : PhaseGroup} {D : Deck G} {I : Type} {a : ℕ}
    {s : D.Screen I} {E : Geo} {v : Fin (4*a) → Multi a}
    (hw : ∀ ε, 0 < ε → Nonempty (s.Window E v ε)) :
    ∃ J : Type, ∃ t : D.Screen J, Nonempty (t.Prim E v) := by
  obtain ⟨S⟩ := ScreenAPI.sum (hyperfilter ℕ) (fun _ => s)
  exact ⟨_, _, prim hw S⟩

end OAI.NumberTheory.BSD.C12
