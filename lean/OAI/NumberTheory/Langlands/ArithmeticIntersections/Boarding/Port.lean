module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Tape
public import Mathlib.Order.Filter.AtTopBot.Basic
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Primal lanes for slots or color quotients
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding

open scoped Ac
open Arith

variable {R : Arith}

open Filter
noncomputable section

/-- A slot-like system with its evaluation and radices (primal orientation). -/
structure Port (T : ℝ → R.Bundle) where
  X : ℝ → R.Bundle
  ev (w : ℝ) : Mor (T w).obj (X w).obj
  rad (p : Nat.Primes) (u w : ℝ) : Mor (X u).obj (X w).obj

section

variable {P : PrimePlaces R} {L : ℝ}

/-- Full slot. -/
@[implicit_reducible] def slot (t : Tape P L) (B : Box L) : Port t.T where
  X := t.S B
  ev := t.ev B
  rad p := t.radS p B

end

namespace Port

variable {T : ℝ → R.Bundle}

structure Clear (X : Port T) (ν : R.Place) (q : Nat.Primes) : Prop where
  broad {a b} : a ≤ b → ∀ᶠ w in atTop, ((ν.reduce a b).map (X.ev w)).Epic
  away {a b u w} : a ≤ b → u ≤ w → ((ν.reduce a b).map (X.rad q u w)).IsIso

abbrev Family (X Y : Port T) (ν : R.Place) (a b : ℝ) :=
  (w : ℝ) → Mor (ν.reduce a b (X.X w).obj) (ν.reduce a b (Y.X w).obj)

/-- A crossing respects evaluation and all radices. -/
structure Crosses (X Y : Port T) (ν : R.Place) (a b : ℝ) (c : Family X Y ν a b) : Prop where
  ev {w} : 0 ≤ w →
    (ν.reduce a b).map (X.ev w) ≫ₐ c w = (ν.reduce a b).map (Y.ev w)
  rad (p) {u w} : u ≤ w →
    (ν.reduce a b).map (X.rad p u w) ≫ₐ c w = c u ≫ₐ (ν.reduce a b).map (Y.rad p u w)

variable {X Y Z : Port T} {ν : R.Place} {a b : ℝ} {q : Nat.Primes}

theorem Crosses.comp {c d} (hc : X.Crosses Y ν a b c) (hd : Y.Crosses Z ν a b d) :
    X.Crosses Z ν a b (fun w => c w ≫ₐ d w) where
  ev hw := by rw [← Mor.seq_assoc, hc.ev hw, hd.ev hw]
  rad p _ _ h := by rw [← Mor.seq_assoc, hc.rad p h, Mor.seq_assoc, hd.rad p h, Mor.seq_assoc]

theorem Crosses.unique {c d} (hc : X.Crosses Y ν a b c) (hd : X.Crosses Y ν a b d)
    (hx : X.Clear ν q) (hy : Y.Clear ν q) (le : a ≤ b) :
    c = d := by
  funext u
  obtain ⟨w,e,hw,h⟩ :=
    ((hx.broad le).and ((eventually_ge_atTop 0).and (eventually_ge_atTop u))).exists
  have g : c w = d w := e.cancel.mp ((hc.ev hw).trans (hd.ev hw).symm)
  apply (hy.away le h).monic.cancel.mp
  rw [← hc.rad q h, ← hd.rad q h, g]

theorem Crosses.epic {c} (hc : X.Crosses Y ν a b c)
    (hx : X.Clear ν q) (hy : Y.Clear ν q) (le : a ≤ b) (u) : (c u).Epic := by
  obtain ⟨w,e,hw,h⟩ :=
    ((hy.broad le).and ((eventually_ge_atTop 0).and (eventually_ge_atTop u))).exists
  rw [← hc.ev hw] at e
  have k := (hx.away le h).epic.seq e.of_seq
  rw [hc.rad q h] at k
  obtain ⟨g,gg,gi⟩ := hy.away le h
  have : g.Epic := (show g.IsIso from ⟨_,gi,gg⟩).epic
  have p := k.seq this
  rwa [Mor.seq_assoc, gg, Mor.seq_aid] at p

/-- Compatibility with all natural operations on the windows (including sliding and
translation). For translation we allow applying a functor to the target window. -/
theorem Crosses.natural {ν' : R.Place} {a' b'} {c d} (hc : X.Crosses Y ν a b c)
    (hd : X.Crosses Y ν' a' b' d)
    (hx : X.Clear ν q) (hy : Y.Clear ν' q) (le : a ≤ b) (le' : a' ≤ b')
    (F : AF R.C R.C)
    (i : ∀ Z, Mor (ν.reduce a b Z) (F (ν'.reduce a' b' Z)))
    (nat : ∀ {Z W} (f : Mor Z W),
      (ν.reduce a b).map f ≫ₐ i W = i Z ≫ₐ F.map ((ν'.reduce a' b').map f))
    (u) : c u ≫ₐ i _ = i _ ≫ₐ F.map (d u) := by
  obtain ⟨w,e,hw,h⟩ :=
    ((hx.broad le).and ((eventually_ge_atTop 0).and (eventually_ge_atTop u))).exists
  have g : c w ≫ₐ i _ = i _ ≫ₐ F.map (d w) := by
    apply e.cancel.mp
    rw [← Mor.seq_assoc, hc.ev hw, ← Mor.seq_assoc, nat (X.ev w),
      Mor.seq_assoc, ← F.map_seq, hd.ev hw, nat]
  apply (F.map_isIso (hy.away le' h)).monic.cancel.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, ← nat, ← Mor.seq_assoc,
    ← hc.rad q h, Mor.seq_assoc, g, ← F.map_seq, ← hd.rad q h,
    F.map_seq, ← Mor.seq_assoc, nat, Mor.seq_assoc]

end Port

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding
