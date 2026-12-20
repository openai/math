module
public import OAI.NumberTheory.BSD.C05.Initial.Framed
public import OAI.NumberTheory.BSD.C05.Frame.Shadow.Defs

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05
open GFrame

public class ShiftFromFrame : Prop where
  output (s : ℕ → Initial.Framed) (h : Inputs (fun n => (s n).bench)) :
    ∃ β K, 0 < β ∧ 0 < K ∧ ∀ ι : Type, ∀ [Fintype ι],
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ S : ∀ n, Shadow (s (φ n)).A (fun b => b) ι, ShadowLaw S β K

end OAI.NumberTheory.BSD.C05
