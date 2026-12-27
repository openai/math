module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Advance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Admit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Short
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Afternoon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.All
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Meridian


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate
open _root_.CategoryTheory CategoryTheory SharedCat Depth P3 P4
open Paired Vol Relative Germ OpenPort Filter MeasureTheory
open scoped ENNReal

universe v u

theorem step_lengths (B : Basin) :
    ∀ (S : Finset Nat.Primes) (hs : Guarded S) (H V : Entries S)
      (_ : V.obj.obj ≅ H.obj.obj.tensor Coeff.tate),
      let Q := OpenPort.analytic B S hs
      EqualLengths (Q.obj V) (advance (Q.obj H)) :=
  reduction certificate Stage.ledger B

/-- Low entries can be shifted at the same punctures. -/
def shifted {S : Set Nat.Primes} (on : HighOn) (H : Entries S) (h : H.obj.Low)
    (n : ℕ) : Entries S :=
  ⟨h.shift n on, fun _ hp => (H.property _ hp).shift n⟩

theorem shifted_obj {S : Set Nat.Primes} (on : HighOn) (H : Entries S) (h : H.obj.Low)
    (n : ℕ) : (shifted on H h n).obj.obj = H.obj.obj.shift n := rfl

theorem shift_lengths (on : HighOn) (B : Basin) :
    ∀ (S : Finset Nat.Primes) (hs : Guarded S) (H V : Entries S)
      (_ : H.obj.Low) (n : ℕ) (_ : V.obj.obj ≅ H.obj.obj.shift n),
      let Q := OpenPort.analytic B S hs
      EqualLengths.{v,u} (Q.obj V) (advance^[n] (Q.obj H)) := by
  intro S hs H V low n e Q
  induction n generalizing V with
  | zero =>
    let iso : V ≅ H := ObjectProperty.isoMk _ (ObjectProperty.isoMk _ e)
    exact EqualLengths.of_iso (Q.mapIso iso)
  | succ n ih =>
    let W := shifted on H low n
    rw [Function.iterate_succ_apply']
    exact EqualLengths.trans (step_lengths B S hs W V (e ≪≫ W.obj.obj.tensorTateIso.symm))
      ((ih W (Iso.refl _)).map)

section

variable {P : Probe.{0}} [P.Saturated] {Q R : Pair (EntCat (Ban ℂ P)) ℤ}

theorem advance_iterate_strict (h : Fold.Strict Ban.rank Q) (n : ℕ) :
    Fold.Strict Ban.rank (advance^[n] Q) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact advance_strict ih

theorem advance_iterate_potential (h : Fold.Strict Ban.rank Q) (n : ℕ) (z : ℂ) :
    potential (advance^[n] Q) z = potential Q (z + n) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', advance_potential (advance_iterate_strict h n),
      ih, Nat.cast_succ, add_assoc, add_comm 1]

/-- In disk realization the needed finiteness follows by strictness. -/
theorem EqualLengths.disk (h : EqualLengths.{0,1} Q R)
    (k : Fold.Strict Ban.rank R) (i : Precision.Index) (D : Disk) (j : ℤ) :
    elen ((diskH i D j).obj Q) = elen ((diskH i D j).obj R) :=
  h _ (diskRealization i D) j (disk_finite k i D j)

theorem EqualLengths.eq_ae (n : ℕ) (h : EqualLengths.{0,1} Q (advance^[n] R))
    (k : Fold.Strict Ban.rank Q) (l : Fold.Strict Ban.rank R) :
    ∀ᵐ z ∂volume, potential Q z = potential R (z+n) := by
  have l' := advance_iterate_strict l n
  filter_upwards [compare_disk k l' default (h.disk l' _)] with z hz
  exact hz.trans (advance_iterate_potential l n z)

end

theorem potential_shift (on : HighOn) (B : Basin) :
    ∀ (S : Finset Nat.Primes) (hs : Guarded S) (H V : Entries S)
      (_ : H.obj.Low) (n : ℕ) (_ : V.obj.obj ≅ H.obj.obj.shift n),
      let Q := OpenPort.analytic B S hs
      ∀ᵐ z ∂volume,
        Relative.potential (Q.obj V) z = Relative.potential (Q.obj H) (z + n) := by
  intro S hs H V low n e
  have ready := analytic_ready B S hs
  exact EqualLengths.eq_ae n (shift_lengths on B S hs H V low n e) (ready.strict _) (ready.strict _)

theorem potential_step (B : Basin) :
    ∀ (S : Finset Nat.Primes) (hs : Guarded S) (H V : Entries S)
      (_ : V.obj.obj ≅ H.obj.obj.tensor Coeff.tate),
      let Q := OpenPort.analytic B S hs
      ∀ᵐ z ∂volume,
        Relative.potential (Q.obj V) z = Relative.potential (Q.obj H) (z + 1) := by
  intro S hs H V e
  have ready := analytic_ready B S hs
  have he := EqualLengths.eq_ae 1 (k := ready.strict V) (l := ready.strict H)
    (h := step_lengths B S hs H V e)
  rw [Nat.cast_one] at he
  exact he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate
