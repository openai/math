module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze.Door
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze.Lounge

/-!
# Active reading of passive window cuts at a site
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze

open Filter
open scoped Ac Topology

variable [Wires.ExtensionKit.{0,0}]
variable [GenericKit.{0}]
  {K : Ac.{0}} [Tensor K] {S : Store.{0}} {B : ChartBook S} {M : PackOn B K}
  {P Q : WireSys K} {G H : Stock K.op S}
variable (s : Site M P)
variable {d : ℝ} (hd : 0 < d)

local notation "raw" => s.lamp.raw
local notation "F" => s.lamp.F
local notation "A" => s.lamp.amp (mul_pos s.pos hd)
local notation "P₀" => s.sys hd
local notation "q" => s.scale * d

def fan : (P₀).op.Amplifier M.op (roomSys s hd) :=
  (A).op.post (door raw s.pos F hd)

variable {X : K}

abbrev lampCut (c : B.Chart) (p : (P₀).pred (M.bat c ⊗ₒ X)) :
    Sb ((raw).W.eval (q) (F X)) :=
  (A).close c p

theorem fan_close (c : B.Chart) (p : (P₀).pred (M.bat c ⊗ₒ X)) :
    (fan s hd).close (X := X.op) c ((P₀).toOp (M.bat c ⊗ₒ X) p) =
      (lampCut s hd c p).op := rfl

theorem bus_op (m : (raw).S.Move) (p : Sb ((raw).W.eval (q) (F X))) :
    (roomBus s hd X.op).move m p.op =
      (((raw).R.controller (q)).storage (F X) |>.move m p : Sb _).op :=
  door_move raw s.pos m p

theorem fanDance : (fan s hd).Dances s.lamp.hop (roomBus s hd) where
  support {Y} c p := by
    let p' : (P₀).pred (M.bat c ⊗ₒ Y.unop) := p
    intro m n h
    exact (bus_op s hd m (lampCut s hd c p')).trans <|
      (congrArg Sb.op ((s.lamp.dances (mul_pos s.pos hd)).support c p' h)).trans <|
        (bus_op s hd n (lampCut s hd c p')).symm
  equiv {m i j} h Y p := by
    let p' : (P₀).pred (M.bat i ⊗ₒ Y.unop) := p
    refine (bus_op s hd _ (lampCut s hd i p')).trans <|
      (congrArg Sb.op ((s.lamp.dances (mul_pos s.pos hd)).equiv h p')).trans ?_
    exact (fan_close s hd j (M.relocate (P₀) h p')).symm.trans <|
      congrArg ((fan s hd).close (X := Y) j) (M.relocate_op (P₀) h p')

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze
