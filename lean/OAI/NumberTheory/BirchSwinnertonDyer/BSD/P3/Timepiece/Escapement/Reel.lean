module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Film

/-!
# Cells on all blocks
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement Cast Ramp P2
open Category

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ}
variable {I : Type}

def oneRole (i : I) : Unit ↪ I := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩

def blockAt (i : Axis z) : Block z Unit := AxBlock.of (oneRole i)

theorem blockAt_s (i : Axis z) : (blockAt i).s = {i} := by
  ext
  simp [blockAt, oneRole, eq_comm]

theorem blockAt_sub (B : Block z I) (i : I) :
    (blockAt (B.k i)).Sub (oneRole i) B :=
  ⟨by rw [blockAt_s]; exact Set.singleton_subset_iff.mpr (B.mem _), fun _ => rfl⟩

namespace Drama

variable [R.World] (A : Drama R z c p n)

section Passive

variable (i : Axis z) (w : Wet R p) (j : ℤ) (a b : ℝ)

/-- Play an operation on the passive object, via one axis. -/
def play : End (mark (Cinema R) passive) →+* End (W R c n) :=
  (A.production (blockAt i) (fun _ => w)).play ()

/-- High projection at coordinate a in cell j (cell units). -/
def high : End (W R c n) :=
  A.play i w (above j a)

/-- Interval projection in cell j. -/
def part : End (W R c n) :=
  A.high i w j a - A.high i w j (max a b)

abbrev partSeg (s : Seg) : End (W R c n) :=
  A.part i w j s.lo s.hi

theorem play_band :
    A.play i w (band j a b) = A.part i w j a b := by
  rw [band_sub, map_sub]; rfl

theorem high_mul :
    A.high i w j a * A.high i w j b = A.high i w j (max a b) := by
  rw [high, high, ← map_mul, above_mul]; rfl

theorem high_start : A.high i w j j = 1 := by rw [high, above_start, map_one]
theorem high_stop : A.high i w j (j + 1) = 0 := by rw [high, above_stop, map_zero]

end Passive

variable [Fintype I] [LinearOrder I] (B : Block z I) (w : I → Wet R p)

abbrev sheet (s : I → Seg) : Cinema R := A.obj B (State.canvas w s)

abbrev shift {s t : I → Seg} (h : t ≤ s) : A.sheet B w s ⟶ A.sheet B w t :=
  A.arr B (State.canvas_anti w h)

/-- Read cell tuple j out of the sheet for box s. -/
def read (s : I → Seg) (j : I → ℤ) : A.sheet B w s ⟶ W R c n :=
  (A.production B w).read s j

/-- Send cell tuple j to box s. -/
def send (s : I → Seg) (j : I → ℤ) : W R c n ⟶ A.sheet B w s :=
  (A.production B w).send s j

/-- Interval projection on the sheet for box s. -/
def pane (s : I → Seg) (i : I) (a b : ℝ) : A.sheet B w s ⟶ A.sheet B w s :=
  (A.production B w).pane s i a b

variable {s t : I → Seg} {j k : I → ℤ} {i : I}

theorem len_sheet (s : I → Seg) :
    SharedCat.len (A.sheet B w s) = cw c n * ∏ i, (s i).w := by
  simp only [sheet, len_obj, State.rim_canvas, Rim.wd_roll, price, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]
  rw [mul_comm _ (R.b ^ _), ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ R.b_pos.ne')]

theorem read_zero (h : (s i).misses (j i)) : A.read B w s j = 0 :=
  (A.production B w).read_zero h

theorem send_zero (h : (s i).misses (j i)) : A.send B w s j = 0 :=
  (A.production B w).send_zero h

@[reassoc]
theorem shift_read (h : t ≤ s) (cov : ∀ i, (t i).covers (j i)) :
    A.shift B w h ≫ A.read B w t j = A.read B w s j :=
  (A.production B w).shift_read h cov

@[reassoc]
theorem send_shift (h : t ≤ s) (cov : ∀ i, (s i).covers (j i)) :
    A.send B w s j ≫ A.shift B w h = A.send B w t j :=
  (A.production B w).send_shift h cov

theorem send_read (h : ∀ i, (s i).covers (j i)) :
    A.send B w s j ≫ A.read B w s k = if j = k then 𝟙 _ else 0 :=
  (A.production B w).send_read h

theorem send_read_ne (hne : j ≠ k) :
    A.send B w s j ≫ A.read B w s k = 0 := by
  have h := (A.production B w).send_shift_read (le_refl s) (j := j) (k := k)
  rw [(A.production B w).refl, id_comp, _root_.ite_eq_right hne] at h
  exact h

theorem sum_read_send (s : I → Seg) (S : Finset (I → ℤ))
    (h : ∀ j : I → ℤ, (∀ i, ¬(s i).misses (j i)) → j ∈ S) :
    ∑ j ∈ S, A.read B w s j ≫ A.send B w s j = 𝟙 _ :=
  (A.production B w).sum_read_send s S h

theorem sum_spots (s : I → Seg) :
    ∑ j ∈ Fintype.piFinset (fun i => (s i).spots),
      A.read B w s j ≫ A.send B w s j = 𝟙 _ :=
  A.sum_read_send B w s _ (fun _ h => Fintype.mem_piFinset.mpr
    (fun i => Seg.mem_spots.mpr (h i)))

theorem read_ext {T : Cinema R} {a b : T ⟶ A.sheet B w s}
    (h : ∀ j, a ≫ A.read B w s j = b ≫ A.read B w s j) : a = b := by
  rw [← comp_id a, ← comp_id b, ← A.sum_spots B w s]
  simp only [Preadditive.comp_sum, ← assoc, h]

end Drama

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
