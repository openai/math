module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Request
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Rect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.Slice

/-!
# Twist frames
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}

/-- Boxes satisfying frame requests and the volume test at each anchor cut. -/
structure Frame (g : Grid C (Context A μ)) (mass : ℝ) where
  rect : Rect g mass
  box : Base μ × Tw μ → g.Slice
  empty (p) : box (p, 0) = g.piece p.full
  anchor (p t a) :
    (box (p, t) ⊓ g.piece ((p + cost t).attach a)).rank = mass * vol (p.attach a)
  obey {s t : Term μ} : Req s t → s.eval box ≤ t.eval box

end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
