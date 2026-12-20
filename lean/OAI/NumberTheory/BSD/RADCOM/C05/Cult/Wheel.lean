module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Term
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult

/-- Wheel parameters. -/
structure Wheel where
  e : ℕ
  N : ℕ
  gt : 1 < N

variable {T : Tower} {C : Sheet}

/-- Lattice for terms on a carrier. -/
abbrev Slots [C.Tensor] (W : World T C) (c : Carrier C) :=
  Set.Iic (c.full W)

namespace Wheel

variable (w : Wheel)

def H : ℝ := (w.N : ℝ)⁻¹

def d : ℝ := w.H / ((w.N : ℝ) - 1)

def axis : HMat ℕ := (QMat.unitCol w.e).cov

def gap : HMat ℕ := w.H • w.axis

theorem one_lt : 1 < (w.N : ℝ) := by exact_mod_cast w.gt

theorem pos : 0 < (w.N : ℝ) := one_pos.trans w.one_lt

theorem H_pos : 0 < w.H := inv_pos_of_pos w.pos

theorem d_pos : 0 < w.d := div_pos w.H_pos (sub_pos.mpr w.one_lt)

theorem d_mul : w.d * ((w.N : ℝ) - 1) = w.H :=
  div_mul_cancel₀ _ (sub_pos.mpr w.one_lt).ne'

open OAI.NumberTheory.HeckeWeil.AR

variable [C.Tensor] [C.Length]

/-- Pair of centers related by the wheel. -/
structure Active (W : World T C) (s : Finset ℕ) (c : Carrier C) (A B : HMat ℕ) : Prop where
  mem : w.e ∈ s
  carrier : c.Valid W s
  valid : W.Valid s A
  width : B = A + w.gap
  positive (a) : 0 < ((c.lane a).X W s ∅ A).rk
  growth (a) : w.N * ((c.lane a).X W s ∅ A).rk ≤ ((c.lane a).X W s ∅ B).rk

structure Kit (W : World T C) (c : Carrier C) where
  send : Slots W c → Slots W c
  read : Fin w.N → Slots W c → Slots W c
  mono : Monotone send
  term_send {s} : w.e ∈ s → ∀ {U : Slots W c}, Term W s c U.val → Term W s c (send U).val
  term_read {s} (k) : w.e ∈ s → ∀ {U : Slots W c}, Term W s c U.val →
    Term W s c (read k U).val

  send_len {s A B} : w.Active W s c A B → ∀ U,
    len ((send U).val s ∅ B) = w.N * len (U.val s ∅ A)
  send_le {s A B} : w.Active W s c A B → ∀ {U : Slots W c}, Term W s c U.val →
    (send U).val s ∅ B ≤ U.val s ∅ B
  read_len {s A B} : w.Active W s c A B → ∀ U, ∃ k,
    len ((send ⊤ ⊓ U).val s ∅ B) ≤ w.N * len ((read k U).val s ∅ A)
  split {s} : w.e ∈ W.pool → w.e ∉ s →
    ∀ {A₀}, W.Valid s A₀ → (∀ a, 0 < ((c.lane a).X W s ∅ A₀).rk) →
    ∀ {b}, 0 < b → b ≤ w.d → ∀ {A}, A = A₀ + b • w.axis →
    ∀ {U : Slots W c}, Term W s c U.val → ∀ k,
    (read k U).val (insert w.e s) ∅ A = U.val (insert w.e s) ∅ A

end Wheel
end OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult
