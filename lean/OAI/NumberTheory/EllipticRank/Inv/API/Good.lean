module

public import OAI.NumberTheory.EllipticRank.Inv.API.Spine
public import OAI.NumberTheory.EllipticRank.Inv.Pay

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

variable {f : P.C.Fork} {t : P.C.Tok}

theorem good_seed (x : P.C.Key) : P.Good (.seed x) :=
  ⟨P.vol_le _, Nat.zero_le _⟩

theorem good_child (b : Bool) : P.Good (f.child b) ↔ P.GoodFork f := .rfl

theorem Good.vol (h : P.Good t) : t.shape.vol ≤ P.s.M := h.1.vol

theorem GoodFork.child (h : P.GoodFork f) (b : Bool) : P.Good (f.child b) := h

theorem GoodFork.vol (h : P.GoodFork f) : f.shape.vol ≤ P.s.M := h.1.2.1

theorem GoodFork.n (h : P.GoodFork f) : f.n ≤ P.s.M := h.1.1

theorem GoodFork.arg (h : P.GoodFork f) (j) : P.Good (f.arg j) :=
  ⟨h.1.2.2 _,(f.arg_lt j).le.trans h.2⟩

theorem GoodFork.size (h : P.GoodFork f) : f.src.size ≤ P.s.M :=
  (show f.src.size = f.n from Fintype.card_fin _).le.trans h.n

theorem GoodFork.src (h : P.GoodFork f) : P.GoodLot f.src :=
  ⟨h.size,h.arg⟩

theorem good_nil (P : Palette) : P.GoodLot (.nil _) := by simp [GoodLot,slot_simp]

theorem GoodLot.vol {l : SlotList P.C.Tok} (h : P.GoodLot l) :
    l.total (fun t => t.shape.vol) ≤ (P.s.M : ℝ)^2 := by
  refine (SlotList.total_bound (l := l) (r := P.s.M) (fun i => (h.2 i).vol)).trans ?_
  pay [h.1]

namespace Trade

theorem in_good : ∀ t : P.Trade, P.GoodLot t.input
  | .reset _ _ h _ => h
  | .split _ h _ => h.src
  | .cash _ _ _ h => h

theorem out_good : ∀ t : P.Trade, P.GoodLot t.output
  | .reset _ _ _ h => h
  | .split _ h _ => by
    simp only [output,GoodLot,slot_simp]
    exact ⟨by pay,h.child false,h.child true⟩
  | .cash .. => good_nil _

theorem vol_nn (t : P.Trade) : 0 ≤ t.vol :=
  SlotList.total_nn (fun _ => Shape.vol_nonneg _)

theorem vol_le (t : P.Trade) : t.vol ≤ (P.s.M : ℝ)^2 := t.in_good.vol

/-- Reset on empty bundle; useful to keep transaction family nonempty. -/
def idle (P : Palette) : P.Trade :=
  .reset (.nil _) (.nil _) (P.good_nil) (P.good_nil)

end Trade

namespace Joint

theorem size_slot (j : P.Joint) (i) : (j.list.slot i).slots.size ≤ P.s.M ^ 5 := by
  refine le_trans ?_ j.total
  rw [Block.slots_pi,SlotList.size_pi]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (j.list.slot i).slots.size) (Finset.mem_univ i)

end Joint

end OAI.NumberTheory.EllipticRank.Inv.Palette
