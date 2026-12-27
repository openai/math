module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Section
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Cuts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlassAQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.Bounded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SepLimit


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.WX
open P2 Log SharedCat LegTwist QSlot

variable {C : Context} (W : WX C)
variable {w : W.α → Wrd W.I}

/-- Separation in rational families. -/
theorem sep_rat (hb : W.b.Light) (hw : W.Valid w)
    (i : W.I) (p q : Cut W.L)
    (h : ∀ j t, p.val j t = 0 ∨ q.val j t = 0) :
    IsIso (increase (QSlot (W.XG (.rat _) w) [legCut i p]) (legCut i q)) := by
  exact sep_rat_impl hw hb i p q h

/-- Integral separation within one octave. -/
theorem sep_clear (hb : W.b.Bounded) (hw : W.Valid w)
    (i : W.I) (p q : Cut W.L)
    (h : ∀ j t, p.val j t = 0 ∨ q.val j t = 0)
    (ho : ∀ j, ∃ a : ℝ, ∀ t, t ∉ Set.Ico a (a + Real.log 2) →
      p.val j t = 0 ∧ q.val j t = 0) :
    IsIso (increase (QSlot (W.XG (.clear _) w) [legCut i p]) (legCut i q)) := by
  exact sep_clear_impl hw hb i p q h ho

end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
