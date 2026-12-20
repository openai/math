module

public import OAI.NumberTheory.BSD.Prob.Label

/-! More label operations. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD

variable {L M : Type*} [RankLat L] [RankLat M]
variable {α : Type*} [MeasurableSpace α]

namespace Cell

/-- Push a cell by a map of cuts, assuming the image pair complementary. -/
def push (p : Cell L) (f : L → M) : Cell M := split (f p.yes) (f p.no)

lemma yes_push {p : Cell L} {f : L → M}
    (h : IsCompl (f p.yes) (f p.no)) : (p.push f).yes = f p.yes := by
  rw [push, split, dite_eq_left ⟨h.inf_eq_bot, h.sup_eq_top⟩]

lemma no_push {p : Cell L} {f : L → M}
    (h : IsCompl (f p.yes) (f p.no)) : (p.push f).no = f p.no := by
  rw [push, split, dite_eq_left ⟨h.inf_eq_bot, h.sup_eq_top⟩]

/-- Predicate on pairs of cells respected by joints. -/
structure ClosedRel (P : Cell L → Cell M → Prop) : Prop where
  top : P ⊤ ⊤
  compl {p q} : P p q → P pᶜ qᶜ
  meet {p p' q q'} : p.Comm p' → q.Comm q' → P p q → P p' q' → P (p.meet p') (q.meet q')
  isClosed : IsClosed {x : Cell L × Cell M | P x.1 x.2}

end Cell

namespace Label

def Rel (x : Label L α) (P : Cell L → Cell M → Prop) (y : Label M α) : Prop :=
  ∀ s, MeasurableSet s → P (x.cell s) (y.cell s)

open scoped Classical in
/-- Measure on a cut, assuming preserved. -/
def massOn (x : Label L α) (u : L) : Measure α :=
  if h : ∃ μ : Measure α, ∀ s, MeasurableSet s →
      μ s = ENNReal.ofReal (len (u ⊓ x.ev s)) then
    h.choose
  else 0

instance (x : Label L α) (u : L) : IsFiniteMeasure (x.massOn u) := by
  unfold massOn
  split
  · rename_i h
    exact ⟨by rw [h.choose_spec _ .univ]; simp⟩
  · infer_instance

/-- Push along a map of cuts preserving endpoints; abbreviation for `push'`. -/
abbrev pushFull (x : Label L α) (f : L → M) (hbot : f ⊥ = ⊥) (htop : f ⊤ = ⊤) : Label M α :=
  x.push' f fun _ => by
    rcases subsingleton_or_nontrivial L with _|_
    · exact absurd ((hbot.symm.trans (congrArg f (Subsingleton.elim _ _))).trans htop)
        bot_ne_top
    · exact x.nonempty_value

end Label
end OAI.NumberTheory.BSD
