module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.AFExact

/-!
# Transfer of sharpness across a square
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset

open scoped Ac
open Arith

variable {R : Arith}

variable {X Y X' Y' : R.C} {f : Mor X Y} {g : Mor X' Y'} {s : Mor X X'} {t : Mor Y Y'}
  {v w : R.Place} [IsBundle X] [IsBundle X']

theorem sharp_square (cp : w.Coprime v) (hf : v.Sharp f)
    (hs : w.Sharp s) (ht : (R.η.map t).IsIso) (sq : f ≫ₐ t = s ≫ₐ g)
    (e : R.deg Y - R.deg X = R.deg Y' - R.deg X') : v.Sharp g where
  generic := by
    have h := hf.generic.seq ht
    rw [← AF.map_seq, sq, AF.map_seq] at h
    exact h.of_seq_right hs.generic
  approx ε he := by
    obtain ⟨a, b, hab, h⟩ := hf.approx ε he
    rw [e] at h
    refine ⟨a, b, hab, h.trans_le (add_le_add ?_ le_rfl)⟩
    have ms := hs.away cp a b
    unfold Place.kerDeg
    rw [← R.deg_push_of_monic ms.monic]
    apply R.deg_strictMono.monotone
    rw [Mor.push_le_iff, ← Mor.ker_seq, ← AF.map_seq, ← sq, AF.map_seq, Mor.ker_seq]
    exact Mor.ker_le_pull ..

theorem vanishesTo_square {d} (cp : w.Coprime v) (hf : v.VanishesTo f d)
    (hs : w.Sharp s) (sq : f ≫ₐ t = s ≫ₐ g) : v.VanishesTo g d := by
  intro a b hab h
  rw [← (hs.away cp a b).cancel_left, ← AF.map_seq, ← sq, AF.map_seq, hf hab h]
  simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset
