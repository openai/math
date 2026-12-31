module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Workshop.Routine
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Big

/-! Restrict to configurations with large enough exceptional set. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

theorem validBig_common (F : Type) [Field F] [NumberField F] :
    Commonly (Config.ValidBig (F := F)) := by
  intro g
  refine ⟨(Finset.Iic (g.setup.spanCost ^ 64)).subtype Nat.Prime, fun S hS =>
    ⟨fun p hp => show g.setup.spanCost ^ 64 < p.val from ?_⟩⟩
  exact lt_of_not_ge fun ps => hp (Finset.mem_union_right _
    (hS (Finset.mem_subtype.mpr (Finset.mem_Iic.mpr ps))))

theorem Workshop.initiate_of_big [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabilizers] (w : Workshop)
    (he : ConfigsExist)
    (h : ∀ {F : Type} [Field F] [NumberField F] (g : Config F) [g.ValidBig],
      ∀ (B : Base) [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid], w.WorksAt g T) :
    w.Initiated :=
  Workshop.initiate he fun T _ => (validBig_common _).mono (fun g _ => h g _ T)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
