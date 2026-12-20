module

public import OAI.NumberTheory.BSD.C05.Sep.Tests
public import OAI.NumberTheory.BSD.C05.Sep.Pooled
public import OAI.NumberTheory.BSD.C05.Sep.PermCost

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Sep

open Filter
open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

structure Record (C : Stage) [C.Full] (K : ℝ) (n : ℕ) where
  S : Type
  P : Type
  [sectors_fin : Fintype S]
  [sectors_ne : Nonempty S]
  [pos_fin : Fintype P]
  [pos_ne : Nonempty P]
  X : S → C.Obj
  vol_one (s : S) : (X s).vol = 1
  π : S → Equiv.Perm P
  flag : (C.pi X).Flt
  simple : Simple flag
  cap : InCap (-(K * Real.sqrt n)) (K * Real.sqrt n) flag
  cost : permCost π flag ≤ (C.pi X).vol * K
  L : ℝ
  L_pos : 0 < L
  L_le : L ≤ K * Real.sqrt ((n : ℝ) / Fintype.card P)
  proj (i j : P) (t : ℝ) :
    (maskHom X {s | π s i = j}).map (cut flag t) ≤ cut flag (t - L)
  lower : (C.pi X).vol * n / K ≤ (sectors X).pooled n π flag

attribute [instance] Record.sectors_fin Record.sectors_ne Record.pos_fin Record.pos_ne

namespace Record

variable {C : Stage} [C.Full] {K : ℝ} {n : ℕ} (r : Record C K n)

lemma vol_eq : (C.pi r.X).vol = Fintype.card r.S := by
  simp [vol_pi, r.vol_one]

lemma vol_pos : 0 < (C.pi r.X).vol := by
  rw [r.vol_eq]
  exact Nat.cast_pos.mpr Fintype.card_pos

end Record

def Rich (C : Stage) [C.Full] : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n in atTop, Nonempty (Record C K n)

/-- From three matrix tests to separating permutations. -/
class Separation : Prop where
  rich {C : Stage} [C.Full] [C.Rational] : Admissible C → Rich C

theorem Admissible.rich [Separation] {C : Stage} [C.Full] [C.Rational]
    (h : Admissible C) : Rich C :=
  Separation.rich h

end OAI.NumberTheory.BSD.Sep
