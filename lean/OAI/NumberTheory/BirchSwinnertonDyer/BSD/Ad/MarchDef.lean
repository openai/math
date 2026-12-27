module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Roll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MultiCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Laws

/-! Multiple tensor product on rolls. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

variable {I : Type} {e : Macro I} {J : Span}
variable {α ι : Type}

theorem World.Pad.Deck.loc_multi {S : World} [Finite ι] [Finite α]
    {x : ι → S.Pad J α} (h : ∀ t, (x t).Local) :
    (World.Pad.multi x).Local := by
  exact World.Pad.Local.multi h

namespace Macro.Roll

variable [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

def multi (x : ι → e.Roll J α) : e.Roll J (ι × α) where
  p i := World.Pad.multi (fun t => (x t).p i)
  round i := (World.Pad.round_multi _).mpr fun t => (x t).round i
  loc i := World.Pad.Deck.loc_multi fun t => (x t).loc i

@[simp] lemma p_multi (x : ι → e.Roll J α) (i) :
    (multi x).p i = World.Pad.multi (fun t => (x t).p i) := rfl

end Macro.Roll
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
