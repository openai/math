module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SeamContact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Contact


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat LegTwist QSlot

variable {C : Context} {W : WX C} {g : Glass C.R}
variable {w : W.α → Wrd W.I}
variable (hg : W.Loose g) (hw : W.Valid w)
variable {i j : W.I} (hne : i ≠ j)

include hg hw hne

/-- Thin contact: destination leg vanishes after source leg and an edge. -/
theorem Loose.thin (e : Cut W.S) (he : edge e.val) (l r : Cut W.L)
    (h : ∀ k, ∃ (a b c d : ℝ) (m : ℕ), a ≤ b ∧ c ≤ d ∧
      l.val k = m • Leg.band a b ∧ r.val k = m • Leg.band c d ∧
      Leg.Thin (e.val k) a b c d) :
    Killed (QSlot (W.XG g w) [legCut i l, edgeCut i j e]) (legCut j r) := by
  exact hg.impl_thin hw hne e he l r h

/-- Thick contact: seam vanishes on the pair of legs. -/
theorem Loose.thick (e : Cut W.S) (l r : Cut W.L)
    (h : ∀ k, ∃ (a b c d : ℝ) (m n : ℕ), a ≤ b ∧ c ≤ d ∧
      l.val k = m • Leg.band a b ∧ r.val k = n • Leg.band c d ∧
      Leg.Thick (e.val k) a b c d m n) :
    Killed (QSlot (W.XG g w) [legCut i l, legCut j r]) (edgeCut i j e) := by
  exact hg.impl_thick hw hne e l r h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
