module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Represents
public import OAI.NumberTheory.EllipticRank.Inv.API.Wiring
public import OAI.NumberTheory.EllipticRank.Inv.Price.Discrepancy

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

variable {α β : Shape P.g} {x : State W}

namespace State

/-- Actual position available to spend beyond dormant bill, using hero or native ports. -/
structure Free (x : State W) (a : Bundle P.W α) : Prop where
  special : Special a.slots
  size : a.slots.size ≤ P.s.T^40
  has : x.w.Has (a.slots.prod x.bill.target.slots)

def Heroes (a : Bundle P.W α) : Prop :=
  a.l.All (fun t => t.stamp.hero = true)

theorem Free.available {s : Seal W B} {a : Bundle P.W α} (h : x.Free a)
    (n : s.Near x) {b : Bundle P.W β} (f : s.Frame b) :
    x.w.Has (a.slots.prod b.slots) :=
  h.has.left.combine_special h.special (f.rich n).hero (f.has n)

end State

/-- Weight applied to discrepancy, depending on number of fast execution steps. -/
def weight (P : Palette) (i : ℕ) := P.s.L - i * (P.s.l : ℝ)^2

theorem weight_le (P : Palette) (i) : P.weight i ≤ P.s.L := by unfold weight; pay

theorem weight_low {i} (le : i ≤ P.s.l^2) : P.s.L / (1 + P.s.disc) ≤ P.weight i := by
  unfold weight; pay [le]

/-- Keep this low: potential plus toll for actual cargo plus weighted discrepancy
between actual and reference. Weight decreases on fast steps. -/
def State.equity (x : State W) (i : ℕ) (a b : Bundle P.W α) :=
  x.pot + a.slots.total toll + P.weight i * x.w.delta a b

namespace Seal
variable {s : Seal W B}

/-- Against *any* reference presentation b of cargo, can present actual holdings
with equity and rate errors within budget and, if required, only hero ports. -/
def Holds (s : Seal W B) (x : State W) (c : P.Cargo) (i : ℕ) (q error : ℝ)
    (must : Prop) : Prop :=
  ∀ {β} (b : Bundle P.W β), s.mask.Represents b c →
    ∃ a, x.Free a ∧ x.equity i a b ≤ q ∧ we a ≤ error ∧ (must → State.Heroes a)

/-- One witness pair suffices: redraw both via wiring without changing discrepancy. -/
theorem holds {c i q error must} (a b : Bundle P.W α)
    (g : s.mask.Represents b c) (f : x.Free a)
    (low : x.equity i a b ≤ q) (err : we a ≤ error) (hero : must → State.Heroes a) :
    s.Holds x c i q error must := by
  intro β d h
  have e := h.unique g
  obtain ⟨p,l,m⟩ := Bundle.relocate (P := Clock.dry) a b d e.symm
  have u : p.slots = a.slots := by rw [Bundle.slots_eq,Bundle.slots_eq,l]
  have v : d.slots.bag = b.slots.bag := by simp only [slot_simp,e]
  have diff : x.w.q.diff p d = x.w.q.diff a b := x.sound.cold_same m
  refine ⟨p,⟨by rw [u]; exact f.special,by rw [u]; exact f.size,
    by rw [u]; exact f.has⟩,?_,by rw [we,u]; exact err,?_⟩
  · suffices x.equity i p d = x.equity i a b by exact this.trans_le low
    simp only [State.equity,delta,diff,wr,we,u,SlotList.total_bag,v]
  · intro t; rw [State.Heroes,l]; exact hero t

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
