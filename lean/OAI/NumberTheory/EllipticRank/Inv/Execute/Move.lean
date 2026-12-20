module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Hold
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Split

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

/-- One execution walk; alt used only for projection comparisons. -/
structure Act (s : Seal W B) (x : State W) (p : P.Op) (a : Bundle P.W p.shape)
    (y z : State W) (t : P.Stamp) : Prop where
  free : x.Free a
  walk : x.Walk a.slots y
  alt : s.Near z
  exe : x.w.Execution a p.b p.k p.i y.w z.w t

variable {p : P.Op} {a : Bundle P.W p.shape}

/-- Execute instruction on actual input. Reference ports available jointly
with actual and dormant holdings. Both main and alternative move lift to walks
leaving dormant alone; alternative endpoint Near. -/
theorem act (close : s.base.Below ((P.s.T : ℝ)^100) x) (f : x.Free a)
    (b : s.Frame p.b) (r : s.Frame p.result) (v : p.shape.vol ≤ P.s.H / 4) :
    ∃ y z t, s.Act x p a y z t := by
  have n : s.Near x := close.mono (by pay)
  have all := ((r.rich n).prod (b.rich n)).combine f.has
    (f.special.prod x.owned.special)
    (by rw [SlotList.size_prod]; pay [r.size,b.size])
  have use : x.w.Has ((a.slots.prod p.result.slots).prod (x.bill.target.slots.prod p.b.slots)) :=
    all.of_bag (by simp only [SlotList.bag_prod]; ac_rfl)
  have re : x.w.Has (((a.slots.prod p.result.slots).prod x.bill.target.slots).prod p.b.slots) :=
    use.of_bag (by simp only [SlotList.bag_prod,add_assoc])

  have go : x.w.Has ((a.prod p.result).slots.prod p.b.slots) :=
    re.sub (by
      rw [Bundle.slots_prod]
      simp only [SlotList.bag_prod]
      exact add_le_add le_self_add le_rfl)
  obtain ⟨w,w',t,good,good',e⟩ := W.execute x.good a p.b p.k p.i v go
  obtain ⟨y,rfl,h⟩ := n.safe.walk good e.move f.has (by pay [f.size])
  have size : (a.slots.prod (p.k.prod p.i).slots).size ≤ P.s.T^41 := by
    change (a.slots.prod p.result.slots).size ≤ _
    rw [SlotList.size_prod]; pay [f.size,r.size]
  obtain ⟨z,rfl,j⟩ := n.safe.walk good' e.second re.left (by pay [size])
  have below := j.below (d := (P.s.T : ℝ)^45) (by pay [size])
  exact ⟨y,z,t,f,h,(close.trans below).mono (by pay),e⟩

namespace Act
variable {y z : State W} {t : P.Stamp}
variable (g : s.Act x p a y z t)
include g

/-- Main move has gap zero since it consumes only hero or native ports. -/
theorem gap : x.w.Gap 0 y.w :=
  g.exe.move.gap_special g.free.has.left g.free.special

theorem below : x.Below ((P.s.T : ℝ)^45) y :=
  g.walk.below (by pay [g.free.size])

theorem heroes : State.Heroes (t.one p.shape) :=
  fun _ => g.exe.mint.hero

/-- Output held freely, since newly minted port cannot clash with dormant. -/
theorem post : y.Free (t.one p.shape) := by
  refine ⟨(fun _ => Or.inr g.exe.mint.hero),by simp only [slot_simp]; pay,?_⟩
  intro j nn
  classical
  simp only [needs_prod]
  change needs (.single (.key (⟨p.shape,t⟩ : P.Port))) j + _ ≤ _
  rw [needs_single]
  split
  · next e =>
      cases e
      rw [g.walk.bill]
      have h := x.has _ nn
      rw [g.exe.mint.fresh,Nat.le_zero] at h
      rw [h,add_zero]
      exact g.exe.mint.copies
  · rw [zero_add]; exact y.has j nn

theorem toll_zero : (t.one p.shape).slots.total toll = 0 := by
  have src : t.source = none := g.exe.mint.source
  simp only [slot_simp,toll,src]; rfl

end Act
end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
