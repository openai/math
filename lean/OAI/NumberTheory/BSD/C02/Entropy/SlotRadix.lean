module
public import OAI.NumberTheory.BSD.C02.Tape.Radix
public import OAI.NumberTheory.BSD.C02.Model.SlotFacts

/-!
# Radix action on slots

Model formulas in tape notation.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Tower

open Filter Topology

variable {s : Scale} {K : NF} {v : K.Pl}

theorem radix_eq (X : Coord s) (p : Nat.Primes) (t : ℝ) :
    Tbl.radix X ℤ p t = Tbl.scalar X
      (fun n ↦ (p.val : ℤ) ^ hrnd (t / logp p) n) := by
  unfold Tbl.radix
  simp [Modulus.radix_val]

theorem tendsto_radix (p : Nat.Primes) (t : ℝ) :
    Tendsto (fun n ↦ (hrnd (t / logp p) n : ℝ) * Real.log p.val / n)
      divF (𝓝 (max t 0)) := by
  simpa only [Modulus.radix_w, Modulus.radix_val, Nat.cast_pow, Real.log_pow]
    using (Modulus.radix p t).tendsto

variable [SlotFacts] {F : NF}

theorem Lat.comap_radix_other {T : Tower v}
    {X : Coord s} {k : ℕ} (U : T.Lat X k)
    {q : Nat.Primes} (hne : q ≠ v.1) (t : ℝ) :
    U.comap (Tbl.radix X ℤ q t) = U := by
  rw [radix_eq]
  exact U.comap_other hne _

theorem comap_radix_slot_short (T : Tower v)
    (leF : F ≤ K) (X : Coord s) (k : ℕ) (B : Box) (A : Finset F.Gal)
    {D t : ℝ} (hshort : D < (t - B.h * Real.log v.1.val) * B.band.lower) :
    (T.slot leF X k B A D).comap (Tbl.radix _ ℤ v.1 t) = ⊤ := by
  rw [radix_eq]
  apply T.slot_killed leF X k B A _ (tendsto_radix _ t)
  exact hshort.trans_le (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (le_max_left _ _) _) B.band.lower_pos.le)

theorem col_comap_radix_slot (T : Tower v)
    (leF : F ≤ K) (X : Coord s) {k : ℕ} {B : Box} (A : Finset F.Gal)
    {D t : ℝ} (hD : 0 ≤ D) (he : Enough v.1 k B D) (ht : 0 ≤ t)
    (hlong : (t + B.h * Real.log v.1.val) * B.band.upper < D) :
    ((T.slot leF X k B A D).comap (Tbl.radix _ ℤ v.1 t)).col =
      (T.slot leF X k B A D).col - t * X.mult * A.card * B.M := by
  rw [radix_eq]
  apply T.col_comap_slot leF X A hD he _ _ hlong
  simpa only [max_eq_left ht] using tendsto_radix v.1 t

end OAI.NumberTheory.BSD.C02.Tower
