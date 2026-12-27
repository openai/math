module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.DivTable.AllWindows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table.Admissible

/-!
# Criteria for admissibility, coarse costs and collision

Also see `Estimates`, which furnishes proofs that `Windows` suffice.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ

open BSD.P2

/-- A deliberately generous cost factor. -/
def constant (M : ℕ) : ℝ := ((M:ℝ) + 1000)^200

lemma one_le_constant (M : ℕ) : 1 ≤ constant M :=
  one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) M])

lemma constant_pos (M : ℕ) : 0 < constant M := one_pos.trans_le (one_le_constant M)

lemma constant_mono : Monotone constant := by
  intro m n h
  unfold constant
  exact pow_le_pow_left₀ (by positivity) (add_le_add_left (by exact_mod_cast h) _) _

namespace DivTable

/-- Local criteria at level m.

* full: admissibility input for unrestricted local masks.
* coarse: lifting masks to higher levels **retains** the cost bound at finite
  places, irrespective of any losses in radius at the higher level.
* collision: suppression criterion in case of a close companion in a disk.
-/
structure Criteria {T : Tower} (U S : DivTable T) (m : ℕ+) (w : ℚ)
    {K : Type} [NormedField K] [CompleteSpace K]
    (σ : Ω →+* K) (x : AbsoluteValue Ω ℝ) (M : ℕ) (β : ℝ) : Prop where
  full :
    (U.table S m w).FullLocal x (constant M * w * β)
  coarse [IsUltrametricDist K] {n : ℕ+} (h : (m : ℕ) ∣ n) (s : Set (U.Index m)) :
    (U.table S n w).Affordable x (Index.down h ⁻¹' s) (constant M * w * β)
  collision {a : U.Index m} {p : (T.X m).pts Ω} {H : ℝ} (hp : Close S σ a p β H)
      {e : ℕ} (he : a.mult < e) {d : ℝ} (hd : 0 ≤ d)
      (hH : constant M * (β + d / w) < H) :
    (U.table S m w).Collides x a (S.point m p) ((w : ℝ) * e) d

/-- Global criteria. -/
structure GlobalCriteria {T : Tower} (U S : DivTable T) (m : ℕ+) (w : ℚ)
    (M : ℕ) (B : Pole) : Prop where
  admissible :
    (U.table S m w).Admissible ((constant M * (w : ℝ)) • B)
  coarse (x : AbsPlace) (hx : x.base ≠ .infinite ratInf)
      {n : ℕ+} (h : (m : ℕ) ∣ n) (s : Set (U.Index m)) :
    (U.table S n w).Affordable x.abs (Index.down h ⁻¹' s) (constant M * w * B (.inl x))

end DivTable
end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
