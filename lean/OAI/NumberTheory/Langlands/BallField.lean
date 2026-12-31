module

public import OAI.NumberTheory.Langlands.BallMap
public import OAI.NumberTheory.Langlands.LocalFieldIntegers

/-!
# Integers and unit ball

These coincide on normed fields; here we record residue API using `unitBall`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.unitBall

variable (K : Type) [NormedField K] [IsUltrametricDist K]

lemma integers_eq : (integers K).toSubring = unitBall K := rfl

instance : ValuationRing (unitBall K) := inferInstanceAs (ValuationRing (integers K))

example : IsLocalRing (unitBall K) := inferInstance

/-- Reduction to residue field. -/
def residue : unitBall K →+* resField K :=
  IsLocalRing.residue (integers K)

lemma residue_surjective : Function.Surjective (residue K) :=
  IsLocalRing.residue_surjective (R := integers K)

variable {K}

lemma residue_eq_zero {x : unitBall K} : residue K x = 0 ↔ ‖x‖ < 1 :=
  (IsLocalRing.residue_eq_zero_iff (R := integers K) _).trans integers.mem_maximalIdeal

lemma isUnit_iff {x : unitBall K} : IsUnit x ↔ ‖x‖ = 1 := integers.isUnit_iff


variable {p : ℕ} [CharP K p] [Fact p.Prime]

instance : CharP (resField K) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),
    ← map_natCast (residue K), CharP.cast_eq_zero, map_zero]

instance [PerfectRing K p] : PerfectRing (resField K) p := by
  apply PerfectRing.ofSurjective
  intro x
  obtain ⟨y, rfl⟩ := residue_surjective K x
  obtain ⟨z, rfl⟩ := (powMulEquiv (unitBall K) p).surjective y
  exact ⟨residue K z, (map_pow _ _ _).symm⟩

end OAI.NumberTheory.Langlands.unitBall
