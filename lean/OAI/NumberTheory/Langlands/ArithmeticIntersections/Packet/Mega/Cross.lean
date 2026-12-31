module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Prize
public import OAI.NumberTheory.Langlands.Port.PortSys
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMobile

/-!
# Price on untyped crosses

The assumption `HaveCross` is discharged separately. All formulas are made
on the finite-height locus. No scalar-boundedness is needed here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith
open scoped Pointwise

variable {R : Arith} {W : Wires R} {M : Mega W} {z : Set Wire}
    (c : M.Split z)

def LocatedIn {X : Type*} [SMul Sym X] (z : Set Wire) (x : X) : Prop :=
  ∃ t, Local t ∧ t ⊆ z ∧ Supports t x

theorem Side.pos {A : M.S.Bundle} {i} (h : M.Side z A i) : 0 < A.rank := by
  rw [h.rank]; exact zero_lt_one

abbrev Split.tillL := c.left.row c.sideL.pos
abbrev Split.tillR := c.right.row c.sideR.pos

section

variable [M.Quality]

def Split.passage : (c.tillL * c.tillR).Iso (M.hub.row M.quality.pos) :=
  ⟨c.iso, rfl⟩

variable [LMS.CompletionTheory.{0}] {v : M.S.Place}

def Split.pointL (p : v.system c.tillL) : v.system (M.hub.row M.quality.pos) :=
  c.inl.sys v p

def Split.pointR (q : v.system c.tillR) : v.system (M.hub.row M.quality.pos) :=
  c.inr.sys v q

def Split.pointLR (p : v.system c.tillL) (q : v.system c.tillR) :
    v.system (M.hub.row M.quality.pos) :=
  v.system.act c.passage (v.system.mul p q)

theorem Split.pointLR_zero_right (p : v.system c.tillL) :
    c.pointLR p 0 = c.pointL p :=
  (Port.sys_mk v c.passage p).symm

theorem Split.pointLR_zero_left (q : v.system c.tillR) :
    c.pointLR 0 q = c.pointR q := by
  have h := Port.sys_mk v ((Row.Iso.mulComm c.tillR c.tillL).trans c.passage) q
  rw [LMS.act_trans, LMS.act_mulComm] at h
  exact h.symm

end

structure Cross [M.Quality] (c : M.Split z) (g : M.space.Gauge) (A B X Y : Cut M.space) : Prop where
  height :
    (g.cut (X ⊗ᵤ B ⊔ A ⊗ᵤ Y) : EReal) =
      ↑((g.cut X).toReal * (B.rk - Y.rk) +
        (A.rk - X.rk) * (g.cut Y).toReal +
        (g.cut A).toReal * Y.rk + X.rk * (g.cut B).toReal)
  prize [LMS.CompletionTheory.{0}] {v : M.S.Place} (s : Specialization v) [s.Good]
      (p : v.system c.tillL) (q : v.system c.tillR) :
    M.prize s (c.pointLR p q) (X ⊗ᵤ B ⊔ A ⊗ᵤ Y) =
      M.prize s (c.pointL p) X * (B.rk - Y.rk) +
        (A.rk - X.rk) * M.prize s (c.pointR q) Y +
        M.prize s (c.pointL p) A * Y.rk + X.rk * M.prize s (c.pointR q) B

class HaveCross : Prop where
  cross {R : Arith} {W : Wires R} {M : Mega W} [M.Quality] {z : Set Wire}
      (c : M.Split z) {g : M.space.Gauge} (r : M.Realizes g)
      {A B X Y : Cut M.space} (hX : X ≤ A) (hY : Y ≤ B) (hab : A.Bare ∨ B.Bare)
      (sa : LocatedIn z A) (sb : LocatedIn zᶜ B)
      (sx : LocatedIn z X) (sy : LocatedIn zᶜ Y)
      (ha : g.cut A ≠ ⊤) (hb : g.cut B ≠ ⊤)
      (hx : g.cut X ≠ ⊤) (hy : g.cut Y ≠ ⊤) :
    Cross c g A B X Y

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
