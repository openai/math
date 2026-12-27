module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz.WPCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz.WPStep

/-!

# Polarization coherence

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz
open _root_.CategoryTheory CategoryTheory SharedCat P2 Log

variable {C : Context} {W : WX C}
variable (w : W.Waltz) (X Y Z : Primary)

/-- Coherence under reindexing (e.g., changing to a zoomed budget). -/
lemma pull_wp (t : W.Reprise) (j : w.Ticket X) (f : X.obj.tensor Y.obj ⟶ Z.obj) (i : t.β) :
    (w.pull t).wpMatrix X Y Z (w.pull_ticket t j) f i =
      w.wpMatrix X Y Z j f (t.r i) := by
  exact w.pull_wpImpl X Y Z t j f i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz
