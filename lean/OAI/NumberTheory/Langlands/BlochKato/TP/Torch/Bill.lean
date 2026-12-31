module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Lit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Regular

/-!
# Literal dial statistics to be transferred

Unanchored cost (exact); debits (comparison inequalities) for the rank
read modulo a slot of mass m. The bounds apply under tests against every
book in the same field, translated by a regular multiplier; these books
need not fit inside the root.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter

variable {μ : Type}

/-- Canonical width profile. -/
def sky (w : ℝ) : Pin := w • Pin.H

lemma sky_width (w) : Pin.width (sky w) = w := by simp [sky]
lemma sky_through (w) (F : LField) : (sky w).Through F := (Pin.through_base _ _).smul _
lemma sky_arch {x : PinPoint} (h : x.rational = noon) (w) : sky w x = w := by
  simp [sky,Pin.H,h,noon]
lemma sky_finite {x : PinPoint} (h : x.rational ≠ noon) (w) : sky w x = 0 := by
  unfold noon at h
  simp [sky,Pin.H,h]

/-- Rate-mod-slot of a whole book, for slot mass m ≥ 0. -/
def debit (m : ℝ) (q : Pin) (l h : μ → ℝ) : ℝ :=
  breadth l h * min m (max (Pin.width q) 0)

namespace Dial

/-- Canonical unanchored level rank. -/
def pile (u : Ultrafilter ℕ) (w : ℝ) (a : μ → ℝ) (d : Dial μ) (t : ℝ) : ℝ :=
  let F := d.eventually_over.exists.choose
  rate F (d.lit u F (sky w) a t)

/-- Debit bounds on an anchor fee at this dial and level. -/
structure Holds (u : Ultrafilter ℕ) (F : GField) (p : Pin) (a : μ → ℝ)
    (d : Dial μ) (t m c fee : ℝ) : Prop where
  bounds (q : Pin) (hq : q.Through F) (l h : μ → ℝ) (τ : Raw μ u)
    (ht : Regular τ) (ht' : τ ∈ over u F) :
    let Y := times τ (book u F q l h)
    let X := d.lit u F p a t
    c * (debit m q l h - gapW F Y X) ≤ fee ∧ fee ≤ c * (debit m q l h + gapW F X Y)

def Bill (u : Ultrafilter ℕ) (w : ℝ) (a : μ → ℝ) (d : Dial μ)
    (t m c fee : ℝ) : Prop :=
  ∀ {F}, d.Over F → ∀ {p : Pin}, p.Through F → Pin.width p = w →
    d.Holds u F p a t m c fee

end Dial

namespace Cartridge

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable (C : Cartridge μ L) (u : Ultrafilter ℕ)
variable (F : GField)

/-- Exact rank law on all dial levels, scaled by c. -/
def Tells (w : ℝ) (a : μ → ℝ) (c : ℝ) : Prop :=
  ∀ (d : Dial μ) (t : ℝ), rk ((C.eval d).ge t) = c * d.pile u w a t

/-- Debit bounds on the fee read modulo anchor k. -/
def TellsAt (w : ℝ) (a : μ → ℝ) (c : ℝ) (k : L) (m : ℝ) : Prop :=
  ∀ (d : Dial μ) (t : ℝ), d.Bill u w a t m c (gap ((C.eval d).ge t) k)


def TellsFor (w : ℝ) (a : μ → ℝ) (c : ℝ) : Prop :=
  ∀ {d : Dial μ}, d.Over F → ∀ t, rk ((C.eval d).ge t) = c * d.pile u w a t

def TellsAtFor (w : ℝ) (a : μ → ℝ) (c : ℝ) (k : L) (m : ℝ) : Prop :=
  ∀ {d : Dial μ}, d.Over F → ∀ t, ∀ {p : Pin}, p.Through F → Pin.width p = w →
    d.Holds u F p a t m c (gap ((C.eval d).ge t) k)

end Cartridge

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
