module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Show

/-!
# Festival — core of the simultaneous realization
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements Reel BX Node

def Performs [VerticalSystem] [HaveSun] {B : Base} [Full B.R]
    [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    {f : UFrame ℕ} [RawFree f] (d : Press B) (E : Finset Nat.Primes)
    {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law] (W : World (d.raw E) L)
    (s : Story.Schedule) (T : PlaceTower) (a : Archive B) {u : Basis} (h : d.U = u.U) : Prop :=
  (∃ y : Soiree d E W, y.gala.FullHouse ∧ ∃ a', Gala.Show (g := y.gala) s T h a a') ∧
  ∀ κ, LargeCard κ → B.R.SizeLE κ → ∃ y : Soiree d E W,
    y.gala.A.R.SizeLE κ ∧ ∃ a', Gala.Show (g := y.gala) s T h a a'

/-- Uniform schedule adequate for any season. -/
def Annual [VerticalSystem] [HaveSun] (s : Story.Schedule) : Prop :=
  ∀ {B : Base} [B.Regular] [Full B.R] [Trimmed B.R]
    [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    {f : UFrame ℕ} [RawFree f] {T : PlaceTower} {a : Archive B} {d : Press B},
  d.Ready → d.c.Hosts T a →
  ∀ (u : Basis) (h : d.U = u.U) {E : Finset Nat.Primes},
  (⟨2,Nat.prime_two⟩ : Nat.Primes) ∈ E →
  (d.raw E).Sound ∧
  ∀ {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law] {W : World (d.raw E) L}, W.Good →
    Performs d E W s T a h

class Festival [VerticalSystem] : Prop where
  thermal [HaveSun] : ∃ s, Annual s

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
