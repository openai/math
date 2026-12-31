module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Multiset.Basic

/-!
# Archimedean blocks

Combinatorial labels for irreducible archimedean local parameters. The exponent `s` always
means exponent of the normalized modulus (so twice that with respect to complex distance, in
the sense that `|z|_ℂ^s = ‖z‖^(2 s)`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Archimedean parameter block. -/
inductive ArchBlock where
| real (e : Fin 2) (s : ℂ)
| plane (k : ℕ+) (s : ℂ)
| complex (m : ℤ) (s : ℂ)

namespace ArchBlock

/-- Degree over ℝ (the place at which the block is used must have this degree). -/
def degree : ArchBlock → ℕ
  | real .. => 1
  | plane .. => 1
  | complex .. => 2

/-- Dimension of the block. -/
def dim : ArchBlock → ℕ
  | real .. => 1
  | plane .. => 2
  | complex .. => 1

/-- Exponent of normalized modulus. -/
def exponent : ArchBlock → ℂ
  | real _ s | plane _ s | complex _ s => s

/-- Unitarity. -/
def Unitary (b : ArchBlock) : Prop := b.exponent.re = 0

/-- Contragredient. -/
def dual : ArchBlock → ArchBlock
  | real e s => real e (-s)
  | plane k s => plane k (-s)
  | complex m s => complex (-m) (-s)

/-- Twist by exponent. -/
def twist (b : ArchBlock) (t : ℂ) : ArchBlock :=
  match b with
  | real e s => real e (s + t)
  | plane k s => plane k (s + t)
  | complex m s => complex m (s + t)

/-- Shifts for the real gamma factor. -/
def shifts : ArchBlock → Multiset ℂ
  | real e s => {s + e.val}
  | plane k s => {s + k.val / 2, s + k.val / 2 + 1}
  | complex m s => {s + m.natAbs / 2, s + m.natAbs / 2 + 1}

/-- Exponent of i for standard epsilon factor (trace additive character, positive). -/
def iPow : ArchBlock → ℕ
  | real e _ => e.val
  | plane k _ => k.val + 1
  | complex m _ => m.natAbs

/-- Standard epsilon factor. -/
def eps (b : ArchBlock) : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero ^ b.iPow

/-- Characters on ℂˣ after restriction (angular weight, modulus exponent). -/
def weights : ArchBlock → Multiset (ℤ × ℂ)
  | real _ s => {(0, s)}
  | plane k s => {((k.val : ℤ), s), (-(k.val : ℤ), s)}
  | complex m s => {(m, s)}

end ArchBlock
end OAI.NumberTheory.Langlands
