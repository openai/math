module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Loom
public import OAI.NumberTheory.Langlands.Jensen.Stalk

/-!
# Theater accommodating stalk-marked families
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Shelf

open CategoryTheory.Langlands

open Jensen

variable {p : ℕ} [Fact p.Prime]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
  {d : Shelf p (BF C)} {S : StudyOf p} {U : Region p}
  {g : Region p → Rack.Gens (FB.system C) (Ground p)}
  [IsAlgClosed (Ground p)]

/-- If a shelf is supplied on all opens with generators containing all
the literal inputs, with the Jensen criterion, one can also do the tests with
other inputs which have locally been marked. In actual use take for `g`
the screen generators. -/
theorem tie_stalks
    (h : ∀ W, IsOpen W → W ⊆ U → d.literals S W ≤ g W ∧ On (FB.system C) W (g W)) :
    d.Tie S U (stalks g U) := by
  intro V o i
  apply (on_stalks o (fun W o' j => (h W o' (j.trans i)).2)).of_le
  refine sup_le ?_ (stalks_anti i)
  intro A x hx a ha
  refine ⟨V, o.mem_nhds ha, fun W o' _ j => ?_⟩
  obtain ⟨l,k⟩ := h W o' (j.trans i)
  exact k.markOn (l _ (d.literals_anti S j _ hx))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Shelf
