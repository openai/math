module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Shared scale notation for EF
-/

@[expose] public section

namespace OAI.Geometry.Langlands.EF

/-- Sizes. First `L` is fixed sufficiently large, then `n` tends to infinity. -/
structure Scale where
  L : Nat
  n : Nat

/-- Binary vector space. -/
abbrev Face (m : ℕ) := Fin m → ZMod 2

namespace Scale

variable (s : Scale)

def t : Nat := 2 ^ s.n
theorem t_eq : s.t = 2 ^ s.n := rfl
attribute [irreducible] t

def b : Nat := s.t ^ s.L
theorem b_eq : s.b = s.t ^ s.L := rfl
attribute [irreducible] b

def h : Nat := s.b ^ 100
theorem h_eq : s.h = s.b ^ 100 := rfl
attribute [irreducible] h

def Q : Nat := 2 ^ s.n ^ 3
theorem Q_eq : s.Q = 2 ^ s.n ^ 3 := rfl
attribute [irreducible] Q

def P : Nat := 2 ^ s.n ^ 4
theorem P_eq : s.P = 2 ^ s.n ^ 4 := rfl
attribute [irreducible] P

def H : Nat := 2 ^ s.n ^ 6
theorem H_eq : s.H = 2 ^ s.n ^ 6 := rfl
attribute [irreducible] H

def T : Nat := 2 ^ s.n ^ 10
theorem T_eq : s.T = 2 ^ s.n ^ 10 := rfl
attribute [irreducible] T

def r : Nat := 2 ^ s.h * s.Q / s.t
theorem r_eq : s.r = 2 ^ s.h * s.Q / s.t := rfl
attribute [irreducible] r

def e : Nat := s.r * s.T
theorem e_eq : s.e = s.r * s.T := rfl
attribute [irreducible] e

def tiny (i : Nat) : Nat := s.e / 2 ^ (i * s.n ^ 2)
theorem tiny_eq (i : Nat) : s.tiny i = s.e / 2 ^ (i * s.n ^ 2) := rfl
attribute [irreducible] tiny

def f : Nat := s.b ^ 40
theorem f_eq : s.f = s.b ^ 40 := rfl
attribute [irreducible] f

/-- Exponent slot. -/
abbrev Cost := BitVec (s.h ^ 2)

def exp (j : s.Cost) : Int := (j.toNat : Int) - 2 ^ (s.h ^ 2 - 1)

/-- Worker subindex within each of the H lanes. -/
abbrev Core := Fin (s.T / s.H)

/-- XOR symmetry group. -/
abbrev Lane := Face (s.n ^ 6)

theorem card_lane : Nat.card s.Lane = s.H := by
  rw [Nat.card_eq_fintype_card, s.H_eq]
  simp [Lane, Face, ZMod.card]

end Scale

end OAI.Geometry.Langlands.EF
