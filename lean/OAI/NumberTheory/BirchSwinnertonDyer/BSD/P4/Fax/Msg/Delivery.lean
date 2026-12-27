module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Receive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Dispatch


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter

namespace BSD.P4.Fax.Msg
open P2 SharedCat

variable (m : Msg) {C : Context} (W : WX C) (i : W.I) (s : Cut ℝ) (c : ℝ) (d : ℕ)

variable (C) in
theorem deliver_away :
    ∀ᶠ d in clears, m.Paid d ∧
      ∀ (W : WX C) [Subsingleton W.α], Nonempty W.α → ∀ i : W.I,
        ∃ f : m.Letter W i s c, Receives d f := by
  exact dispatch m C s c

end BSD.P4.Fax.Msg

end OAI.NumberTheory.BirchSwinnertonDyer
