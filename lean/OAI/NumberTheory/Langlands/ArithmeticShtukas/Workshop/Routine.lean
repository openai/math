module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Workshop.Prize
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ConfigMore

/-!
# Routine: attaining a good configuration
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Workshop

universe u

variable [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabilizers] {w : Workshop.{u}}

public theorem initiate (he : ConfigsExist)
    (h : ∀ {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid],
      ∀ {F : Type} [Field F] [NumberField F],
      Commonly fun g : Config F => w.WorksAt g T) :
    w.Initiated := by
  intro B _ T _ F _ _ ι n b hn hb a
  obtain ⟨d,hd⟩ := (h T).data he ι n b hn hb
  obtain ⟨t,ht,e⟩ := hd a
  exact ⟨t,⟨d,ht⟩,e⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Workshop
