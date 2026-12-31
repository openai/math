module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Troupe

/-!
# The main annual performance, using an actual station
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements Reel BX Node
open scoped Troupe

theorem Annual.hosted [VerticalSystem] [Troupe] [HaveSun] {s} (h : Annual s)
    {B : Base} [B.Regular] [Full B.R] [Trimmed B.R]
    [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    {T a} {c : Conservatory B} (host : c.Hosts T a) (cal : c.Calibrated)
    (r : Recover)
    (f : UFrame ℕ) [RawFree f] (O : BaseFrame) (u : Basis)
    {E : Finset Nat.Primes} (two : (⟨2,Nat.prime_two⟩ : Nat.Primes) ∈ E) :
    ∃ (d : Press B) (e : d.U = u.U)
      (L : LabelCat B.R.Bs (d.raw E).stack) (_ : L.Law) (X : Node.Station (d.raw E) L),
      d.c = c ∧ d.outer = O ∧ d.Credits r ∧ X.Loaded ∧ Performs d E X.world s T a e := by
  obtain ⟨d,rfl,rfl,e,ready,g⟩ := HasPresses.presses r cal O u.U
  obtain ⟨sound,pick⟩ := h ready host u e two
  obtain ⟨L,law⟩ := Troupe.avail B.R.Bs (d.raw E).stack
  obtain ⟨X,x⟩ := Settlement.exists_loaded _ sound L
  have : Nonempty E := ⟨⟨_,two⟩⟩
  exact ⟨d,e,L,law,X,rfl,rfl,g,x,pick (Settlement.good X)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
