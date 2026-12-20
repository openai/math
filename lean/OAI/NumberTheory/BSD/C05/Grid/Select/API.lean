module

public import OAI.NumberTheory.BSD.C05.Grid.Select.Diagrams
public import OAI.NumberTheory.BSD.C05.Grid.Select.Seeds
public import OAI.NumberTheory.BSD.C05.Grid.Select.Loeb.Universal
public import OAI.NumberTheory.BSD.C05.Env.Ext
public import OAI.NumberTheory.BSD.C05.Grid.Ultra.Post

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD.C05


class SelectionAPI : Prop where
  select {M : MarkAlg} {A B : Env} [B.C.Full]
      {b : Type} [Finite b] {Y : Pad b A.C}
      (e : A.Ext B Loeb.ultra)
      (spans : ∀ c : ℝ, 0 < c → ∃ X : A.C.Obj, X.vol = c)
      {β C : ℝ} (hβ : 0 < β) (hC : 0 < C)
      (input : ∀ (ι : Type) [Fintype ι] [Nonempty ι], HasDiagrams M A Y β C ι) :
      Seeds M B.scalars (Y.post e.F)

end OAI.NumberTheory.BSD.C05
