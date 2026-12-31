module

public import OAI.NumberTheory.Langlands.BlochKato.BeamShape
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Kit

/-!
# The local comparison above a ferry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World

open ArithmeticIntersections Packet
open Descent Section Fam Mark

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {stk : Stock E.R} {W : World C k B E r stk}
  {T : Surface (C.G k)}

local notation "G" => C.G k

variable {i : Bool} {ι : Type} [Fintype ι] {x y : W.Pattern ι} {u : Set Wire}
  {g : TimeGroup (C.G k)} {S : W.Beam ι}

namespace Beam.Works

open Analysis.Langlands

open Lab EN

variable [Square.Gated W.fresh.space] [BasicAPI] [Fintype T.Bad]
  {b : W.Booth T} {h : Heat W.Ext}

local notation "Δ" => b.kit h

variable [b.F.Sound] [AxisAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI] [Kit.SiteAPI]


variable {A Y : Lab finiteKit} {p : Mark.Place A} {q : Mark.Place Y}
  (v : (b.kit h).Valid) (s : Beam.Works W i x y u g S)
  (a : x.Valid)
include v s a

theorem upper (pave : (Δ).Paved p x.temp)
    {d : Disjoint p.wires q.wires} {c V z w} (k : (Δ).Ceiling p q d y.temp c V z w) :
    (Δ).reckoning (p.prod q d) S.z.age S.z.temp ((Δ).remote.tens z w) ≤
      (Δ).reckoning p x.age x.temp z + Age.u g * (T.form (T.rel (∑ j, c j • y.age j)) * V) := by
  rw [s.temp_eq]
  have r := k s.valid.pitched (S.l.paved s.l_pos pave)
    (u:=S.r.score y.temp) (r:=S.r.take c)
    (fun j => .inr ⟨_,_,s.r_pos j,rfl,rfl⟩)
  rwa [s.left.reckoning v a.pitched s.valid.pitched,
    s.fee b.stagePayload.sound, mul_assoc] at r

theorem at_one (e : x.age = y.age) (eg : g = 1) (p : Mark.Place A) (z) :
    (Δ).reckoning p S.z.age S.z.temp z =
      (Δ).reckoning p x.age (x.temp+y.temp) z := by
  rw [s.temp_eq]
  have r := s.right eg
  rw [← e] at r
  exact s.left.reckoning_add v a.pitched s.valid.pitched r p ..

end Beam.Works
end World
end OAI.NumberTheory.Langlands.BlochKato
