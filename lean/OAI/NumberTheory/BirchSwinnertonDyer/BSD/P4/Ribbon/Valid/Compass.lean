module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Access
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Cut

/-! # Actual prism bridge -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound



namespace Ribbon.Valid

variable {C : Context} {X Y : Ribbon}
variable (hx : X.Valid C) (hy : Y.Valid C) (A : Primary)
variable {s : Set (ℝ → ℝ)}

lemma clock_prism (q) : hx.clock A q = (hx.asPrim A q).prism := by
  unfold clock
  rw [C.helm_eq]
  rfl

lemma undo_unclip (h : X.Clip Y s) (q) :
    hx.undo hy A h q = (hx.asPrim A q).unclip (hy.asPrim A q) (h.retag _) := by
  unfold undo
  rw [C.helm_eq]
  rfl

lemma rep_prism (s) (q) : (hx.cut A s).Rep ((hx.asPrim A q).prism.cut s) := by
  simpa only [clock_prism] using hx.rep_cut A s q

lemma rep_unclipShip (h : X.Clip Y s) (q) :
    (hx.unclipShip hy A h).Rep ((hx.asPrim A q).unclip (hy.asPrim A q) (h.retag _)) := by
  simpa only [undo_unclip] using hx.rep_unclip hy A h q

end Ribbon.Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
