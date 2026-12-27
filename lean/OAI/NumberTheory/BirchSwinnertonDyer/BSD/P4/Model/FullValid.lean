module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan.Valid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context

/-! Validity for full models. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 Log

variable {R : Realization} [R.World] {α I L : Type}

namespace Model

variable (M : Model R) [M.Full]

theorem accepts (x : WW L) : M.Accepts x :=
  fun _ _ _ => M.mem_alphabet _

theorem valid {b : Budget α} (hb : b.Light) {B : α → AxBlock ℝ I}
    (hB : ∀ i, M.Allows (B i)) {w : α → Wrd I} (hw : WrdCtrl b.u w) :
    M.Valid b B w :=
  ⟨hB, hw, fun _ => M.accepts _, .inl hb⟩

theorem valid_point (b : Budget Unit) {B : AxBlock ℝ I}
    (hB : M.Allows B) (w : Wrd I) :
    M.Valid b (fun _ => B) (fun _ => w) :=
  M.valid (Budget.light_finite _) (fun _ => hB) (.const ..)

end Model

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
