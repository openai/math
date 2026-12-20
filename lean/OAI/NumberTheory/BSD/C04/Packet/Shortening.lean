module
public import OAI.NumberTheory.BSD.C04.Packet.Sys
public import OAI.NumberTheory.BSD.Central.Point.Good
public import OAI.NumberTheory.BSD.C14.Box.PointDefs
public import OAI.NumberTheory.BSD.C04.Wall.Proj

@[expose] public section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.PacketSys

variable {ι : Type} [Finite ι]

/-- Wall consequences of the ray lemma. -/
structure WallShort {C : Stage} [C.Strict] {W : Herm ι ℚ → C.Obj}
    (D : WallAct WallPos.weight W) (m : PktMode) : Prop where
  mono (p) (hp : m.Active p) : (D p).Mono
  lex {a b : Wall ι} (ha : m.Ray a.col) (hab : a.Alt b) (s t) :
    (D.single a s).Lex (D.single b t)

section

variable [RFClosed] {S : ArithSys} {E : Geo} (X : PacketSys S E ι)

/-- Shortening conclusions along fixed pencil. -/
structure PencilShort (f h : GOp X.W X.W) : Prop where
  mono_left : f.Mono
  mono_right : h.Mono
  lex : f.Lex h
  point {P : S.A.Point} (hp : P.Good (S.goodEnv E).place)
    {A C : Herm ι ℚ} (e : A + f.deg = C) (B w v g d) :
    let y := P.dspec _ (X.Y C B w v g d)
    (P.map ((f.run A C).rf.slot B w)).dmap y ⊔
      (P.map ((h.run A C).rf.slot B w)).dmap y =
      P.dspec _ (X.Y A B w v g d)

/-- Shortening conclusions for all walls and marker pencils. -/
structure Short (m : PktMode) (c : ℝ) : Prop where
  point_wall {P : S.A.Point} (hp : P.Good (S.goodEnv E).place)
    (p) (ha : m.Active p) {A C : Herm ι ℚ} (e : A + WallPos.weight p = C) (B w v g d) :
    (P.map (((X.D p).run A C).rf.slot B w)).dmap (P.dspec _ (X.Y C B w v g d)) =
      P.dspec _ (X.Y A B w v g d)
  pencil {κ : Type} [Finite κ] {M : MarkAlg}
    {inc : Herm κ ℚ →+ Herm ι ℚ} {D : MarkerAct M inc X.W}
    (hd : X.MarkValid D) {a b : M.Lbl κ} (hab : a.Pencil b) {v : Col ι} {t : ℚ}
    (e : inc a.wt = t • v.sq ℚ) (ht : 0 < t) (hv : m.Ray v) :
    X.PencilShort (D a) (D b)
  kerWall (h : m = .full) (B : Box) (w) {v : Col ι} (hv : v.Allowed) (g : Dyad)
    (s : Thick ℚ) :
    ∃ W : WallSys ι ℚ S.A.G (c * B.m),
    ∃ i : GOp W.obj (fun A => (X.slot A B w).fiber),
      i.deg = s.val • v.sq ℚ ∧ i.Mono ∧
      W.D.Intertwine (X.D.proj (rfG _ (.slot B w))) i ∧
      ∀ A, i.range A = ofDual (X.Y A B w v g s.val)

theorem Short.dmap_wall {X} {m : PktMode} {c} (h : Short (S := S) (E := E) (ι := ι) X m c)
    (p) (ha : m.Active p) {A C : Herm ι ℚ} (e : A + WallPos.weight p = C) (B w v g d) :
    (((X.D p).run A C).rf.slot B w).fiber.dmap (X.Y C B w v g d) = X.Y A B w v g d :=
  h.point_wall (S.A.genPoint_good _) p ha e B w v g d

end

class Shortening : Prop where
  wall {ι : Type} [Finite ι] {C : Stage} [C.Strict] {W : Herm ι ℚ → C.Obj}
    {D : WallAct WallPos.weight W} {m : PktMode} {c}
    (h : m.WallOK D c) : WallShort D m
  short [RFClosed] {S : ArithSys} {E : Geo} {ι : Type} [Finite ι] {X : PacketSys S E ι} {m c}
    (h : X.Base m c) : X.Short m c

variable [Shortening]

theorem Base.short [RFClosed] {S : ArithSys} {E : Geo} {X : PacketSys S E ι} {m c}
    (h : X.Base m c) : X.Short m c :=
  Shortening.short h

theorem _root_.OAI.NumberTheory.BSD.PktMode.WallOK.short {C : Stage} [C.Strict] {W : Herm ι ℚ → C.Obj}
    {D : WallAct WallPos.weight W} {m : PktMode} {c}
    (h : m.WallOK D c) : WallShort D m :=
  Shortening.wall h

end OAI.NumberTheory.BSD.PacketSys
