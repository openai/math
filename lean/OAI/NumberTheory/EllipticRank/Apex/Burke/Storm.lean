module
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Strip
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Paint

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke

/-- Bulk resources among global slots. -/
structure Patch (I : Type) (l m n : ℕ) where
  x : Fin l → Fin n → I
  y : Fin l → Fin m → I
  ix {i j i' j'} : x i j = x i' j' → i=i' ∧ j=j'
  iy {i k i' k'} : y i k = y i' k' → i=i' ∧ k=k'
  ne (i j r k) : x i j ≠ y r k

namespace Patch

variable {I : Type} {l m n : ℕ} (P : Patch I l m n)

/-- Maximum marks on this patch. -/
def win (z : State I) : ℕ := bonus (fun i j => z (P.x i j)) (fun i k => z (P.y i k))

theorem win_mono : Monotone P.win :=
  fun _ _ h => bonus_mono (fun _ _ => h _) (fun _ _ => h _)

/-- Add boundary data. -/
abbrev World (I : Type) (l m n : ℕ) := I ⊕ (Fin l ⊕ Fin m ⊕ Fin n)

/-- Y strip (rain). -/
def first : Strip (World I l m n) l m where
  v := Sum.inr ∘ Sum.inl
  h := Sum.inr ∘ Sum.inr ∘ Sum.inl
  bulk i := Sum.inl ∘ P.y i
  iv := by simp [Function.Injective]
  ih := by simp [Function.Injective]
  ib e := P.iy (Sum.inl.inj e)
  vh := by simp
  bv := by simp
  bh := by simp

/-- X strip (drain). -/
def last : Strip (World I l m n) l n where
  v := Sum.inr ∘ Sum.inl
  h := Sum.inr ∘ Sum.inr ∘ Sum.inr
  bulk i := Sum.inl ∘ P.x i
  iv := by simp [Function.Injective]
  ih := by simp [Function.Injective]
  ib e := P.ix (Sum.inl.inj e)
  vh := by simp
  bv := by simp
  bh := by simp

variable (z : State (World I l m n))

def middle := P.first.flow .rain z

/-- State after both sweeps. -/
def season := P.last.flow .drain (P.middle z)

theorem middle_h (j) : P.middle z (P.last.h j) = z (P.last.h j) :=
  P.first.outside .rain _ (by simp [last,first]) (by simp [last,first])
    (by simp [last,first])

theorem middle_x (i j) : P.middle z (P.last.bulk i j) = z (P.last.bulk i j) :=
  P.first.outside .rain _ (by simp [last,first]) (by simp [last,first])
    (by simp [last,first,P.ne])

/-- Glue rain and drain heights. -/
def colors : Colors (fun i j => z (P.last.bulk i j)) (fun i k => z (P.first.bulk i k)) where
  before := P.first.level .rain 0 z
  after := P.last.level .drain (P.first.level .rain 0 z (Fin.last m) 0) (P.middle z)
  mid i := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [Strip.level_succ,Strip.level_succ,ih]
      rfl
  origin := rfl
  bStep i k := P.first.rain k i 0 z
  aStep i j := by rw [Strip.drain,middle_x]
  bDown k := by rw [Fin.antitone_iff_succ_le]; intro; rw [Strip.level_succ]; omega
  aDown k := by rw [Fin.antitone_iff_succ_le]; intro; rw [Strip.level_succ]; omega
  bNext i := by rw [Fin.monotone_iff_le_succ]; intro; rw [Strip.level_next]; simp [Strip.δ]
  aNext i := by rw [Fin.antitone_iff_succ_le]; intro; rw [Strip.level_next]; simp [Strip.δ]

def drops := ∑ k, (z (P.first.h k) : ℝ)
def drains := ∑ j, (z (P.last.h j) : ℝ)
def exit := ∑ i, (P.season z (P.last.v i) : ℝ)

/-- Loss controlled by bottom-right height deficit: compare total
rain top increments against total drain top decrements and final
vertical decrements. -/
theorem gather :
    (∑ i, ∑ j, (z (P.last.bulk i j) : ℝ)) ≤ P.win (z ∘ Sum.inl) +
      max (P.drains z + P.exit z - P.drops z) 0 * n := by
  have base : -((P.colors z).bot : ℝ) = P.drains z + P.exit z - P.drops z := by
    simp only [Colors.bot,colors]
    rw [Strip.last_base,Strip.last_top,Strip.last_top]
    simp_rw [middle_h]
    simp [Strip.δ,drains,drops,exit,season]
    ring
  have earn := (P.colors z).earned
  rw [←base, ← Int.cast_neg, ←Int.cast_zero (R := ℝ), ←Int.cast_max,
    show max (-(P.colors z).bot) 0 = ((-(P.colors z).bot).toNat:ℤ) by simp]
  exact_mod_cast earn

end Patch
end Burke
end OAI.NumberTheory.EllipticRank.Apex
