module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Climate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Twin
import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Local
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Duet
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Star

/-!
# One domain common to all sponsor primes on a short spark
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude

open LatticeModifications Clearance Supply

variable {F : Type} [Field F] [NumberField F] {g : Config F}

theorem spark_surj (b : Spark g) :
    Function.Surjective (g.clock.polar (fun i : b.face => b.colors i)) :=
  star_surjective b.star b.slot b.center _ (b.star.nameColor_name b.center)

/-- Choose any strictly positive reference rays (e.g., ones).
Twin matching of rays not needed for this calculation. -/
theorem spark {b : Spark g} (h : b.Short)
    {hx : b.face → ℚ} {hy : b.twin.face → ℚ}
    (xp : ∀ i, 0 < hx i) (yp : ∀ i, 0 < hy i) :
    ∃ D : Domain g.clock, D.Good ∧ (∀ p : Nat.Primes, D.Strict p g.d.order) ∧
      Mild D b.union b.colors ∧ Lush D b.face b.colors hx ∧
      Lush D b.twin.face b.colors hy := by
  obtain ⟨D, gd, strict, ok⟩ := duet (G := b.union) (fc := b.colors)
    (fun i _ => (h.short i).range.regular.strict)
    (fun i _ => (h.short i).range.spread.mono (Lists.half_le_log (p := 2) (by decide)))
    Finset.subset_union_left Finset.subset_union_right
    (spark_surj b) (spark_surj b.twin) xp yp
  exact ⟨D, gd, fun p => strict.mono (by decide) p.2.two_le, ok⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude
