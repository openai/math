module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Blaze
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Flight
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-!
# Price velocity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open Press DG.Brand
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} (W : Stock K S)
  (e : Stock.Tandem S) {V X Y Z : K}
set_option backward.isDefEq.lazyProjDelta false
open Limits
variable [Db.Law] [W.Sound]

private lemma faded (h : W.rank X = 0) : IsZero (W.wearing X) := by
  have z := (Db.price W.C).pure_Z (W.wearing_pure X)
  rw [W.wearing_Z,h,ray_zero,mul_one] at z
  exact (Db.price W.C).mass_eq_zero_iff.mp (Complex.ofReal_injective z.symm)

lemma beacon_pace (X) :
    Pace (Db.price W.C) (Db.price W.C) (W.rank X) (beacon W e X) := by
  rcases (W.rank_nonneg X).eq_or_lt with z | pos
  · rw [← z]
    apply Pace.zero
    intro P
    have i : 𝟙 (beacon W e X) = 0 := by
      apply W.control_wires.ext (Recipe.Fit.cross_noNeg (beam W e X) (beam W e X))
      intro Y
      have y : W.rank (X ⊗ₒ W.off Y) = W.rank X * _ := W.port.rank_tensor _ _
      rw [← z, zero_mul] at y
      exact ((faded W y).of_iso
        (band_fits W e X (W.off Y)).iso.symm).eq_of_src _ _
    rw [IsZero.iff_id_eq_zero, ← atV_id, i, atV_zero]
  · exact Pace.of_shows (Recipe.Fit.shows (beam W e X) pos (ray_measures W e X))


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
