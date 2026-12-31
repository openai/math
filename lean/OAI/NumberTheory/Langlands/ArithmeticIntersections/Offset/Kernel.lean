module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpDefs
public import OAI.NumberTheory.Langlands.Mor.SatMono
import OAI.NumberTheory.Langlands.SatMonoReduce
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.SmallSteps

/-!
# Kernel increments
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset

open scoped Ac
open Arith

variable {R : Arith}

variable (v : R.Place) {X Y Z X' Y' : R.C}

theorem ker_step (a b : ℝ) (f : Mor X Y) (g : Mor Y Z) :
    v.kerDeg a b (f ≫ₐ g) ≤ v.kerDeg a b f + v.kerDeg a b g := by
  unfold Place.kerDeg
  rw [AF.map_seq, Mor.ker_seq, R.deg_pull]
  exact add_le_add le_rfl (R.deg_strictMono.monotone inf_le_left)

theorem ker_square {a b} {f : Mor X Y} {g : Mor X' Y'} {s : Mor X X'} {t : Mor Y Y'}
    (sq : f ≫ₐ t = s ≫ₐ g) (m : ((v.reduce a b).map s).Monic) :
    v.kerDeg a b f ≤ v.kerDeg a b g := by
  unfold Place.kerDeg
  rw [← R.deg_push_of_monic m]
  apply R.deg_strictMono.monotone
  rw [Mor.push_le_iff, ← Mor.ker_seq, ← AF.map_seq, ← sq, AF.map_seq, Mor.ker_seq]
  exact Mor.ker_le_pull ..

theorem ker_zero {a b} (f : Mor X Y) :
    v.kerDeg a b f = 0 ↔ ((v.reduce a b).map f).Monic := by
  rw [Mor.monic_iff_ker]
  exact ⟨R.eq_bot_of_deg_eq_zero, fun e => by rw [Place.kerDeg, e, R.deg_bot]⟩

variable [IsBundle X] [IsBundle Y] {a b c : ℝ} (f : Mor X Y)

private theorem inc (ab : a ≤ b) (bc : b ≤ c) :
    v.kerDeg a c f - v.kerDeg a b f =
      R.deg ((v.slide a c b c X).push ((v.reduce a c).map f).ker).obj := by
  unfold Place.kerDeg
  rw [R.deg_push, ← (v.slide_short ab bc X).exact.range, ← Mor.push_pull,
    R.deg_push_of_monic (v.slide_short ab bc X).monic, ← Mor.ker_seq,
    ← Place.slide_nat, (v.slide_short ab bc Y).monic.ker_seq]

theorem inc_nonneg (ab : a ≤ b) (bc : b ≤ c) :
    0 ≤ v.kerDeg a c f - v.kerDeg a b f := by
  rw [inc v f ab bc]
  exact R.deg_nonneg _

theorem inc_vanishing [IsBundle X'] {i : Mor X' X} (m : i.SatMono)
    (ab : a ≤ b) (bc : b ≤ c) (z : (v.reduce a c).map (i ≫ₐ f) = 0) :
    v.weight * (c - b) * R.rk X' ≤ v.kerDeg a c f - v.kerDeg a b f := by
  rw [inc v f ab bc, show c-b = width b c from (max_eq_left (sub_nonneg.mpr bc)).symm,
    ← v.deg_reduce, ← R.deg_range_of_monic (m.reduce_monic v b c)]
  apply R.deg_strictMono.monotone
  rw [← (v.slide_short ab bc X').epic.range_seq, ← Place.slide_nat, Mor.range_seq]
  apply Mor.push_mono
  rw [Mor.range_le_ker_iff, ← AF.map_seq, z]

theorem monic_long {d} (hd : 0 < d)
    (h : ∀ a b, a ≤ b → b-a ≤ d → ((v.reduce a b).map f).Monic) (ab : a ≤ b) :
    ((v.reduce a b).map f).Monic := by
  rw [← ker_zero]
  refine small_steps (P := fun x => v.kerDeg a x f = 0) ab hd
    ((ker_zero ..).mpr (h _ _ le_rfl (by simpa using hd.le))) ?_
  intro x y ax xy _ he ih
  have eq := inc v f ax xy
  rw [ih, sub_zero] at eq
  rw [eq]
  have bot : (v.slide a y x y X).push ((v.reduce a y).map f).ker = ⊥ := by
    rw [← le_bot_iff, ← (h _ _ xy he).ker, Mor.push_le_iff, ← Mor.ker_seq, ← Place.slide_nat, Mor.ker_seq]
    exact Mor.ker_le_pull ..
  rw [bot, R.deg_bot]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset
