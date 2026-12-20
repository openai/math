module
public import OAI.NumberTheory.BSD.C04.Packet.Pi
public import OAI.NumberTheory.BSD.Cat.Exhaust
public import OAI.NumberTheory.BSD.C09.Chart.SubquotLink

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual OAI.NumberTheory.RankCircuits.EC
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.PacketSys

section

variable [RFClosed] {S : ArithSys} {E : Geo} {ι : Type} [Finite ι]
    (X : PacketSys S E ι)

structure Flag (α : Type) where
  factor : α → ℝ
  W (i : α) : WallSys ι ℚ (S.R E) (factor i)
  q (i : α) (A) : (X.W A).Subquot ((W i).obj A)

namespace Flag

variable {X} {α : Type} (s : Flag X α)

def slot (i : α) (A B w) :
    (X.slot A B w).fiber.Subquot ((((s.W i).obj A).rf.slot B w).fiber) :=
  let f := rfG (S.goodEnv E) (.slot B w)
  (f.root _).subquot (f.root _) (s.q i A)

@[implicit_reducible]
def step (i : α) : PacketSys S E ι where
  W := (s.W i).obj
  D := (s.W i).D
  Y A B w v g d := toDual ((s.slot i A B w).part (ofDual (X.Y A B w v g d)))

variable [Fintype α] [LinearOrder α] {c : ℝ}

structure Ok (hx : X.Base .full c) : Prop where
  exhaust (A) : Subquot.Exhaust (fun i => s.q i A)
  wall (i p A C) : (s.q i A).Sq (s.q i C) ((X.D p).run A C) (((s.W i).D p).run A C)
  triangle (i) : (s.W i).Triangle
  stable (i) {A : Herm ι ℚ} (ha : A.PD) {v : Col ι} (hv : v.Allowed) (B w) :
    let f := rfG (S.goodEnv E) (.slot B w)
    let P := (hx.law (PktMode.pd_full.mpr ha) hv B w).panel
    P.Stable (toDual (f.cut ((s.q i A).pull ⊥))) ∧
    P.Stable (toDual (f.cut ((s.q i A).pull ⊤)))

end Flag
end

class Grading : Prop where
  grade [RFClosed] {S : ArithSys} {E : Geo} {ι : Type} [Finite ι]
    {X : PacketSys S E ι} {α : Type} [Fintype α] [LinearOrder α]
    {c K : ℝ} (hx : X.Valid .full c K) (s : Flag X α) (h : s.Ok hx.toBase) :
    (pi s.step).Valid .full c K

end OAI.NumberTheory.BSD.PacketSys
