module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Octave.Trail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment.Theorem

/-!
# Receipts for modular symbols

Normalize the smoothing units with a smoothing parameter
one modulo D. They supply the K-inputs themselves at the
first twist. We get integrity certificates for the transfers
and obtain exactly the slant extensions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Trove

open Common Plate Esis Spray Garden Octave Polar PathMark Waterline
open scoped Analytic

structure Fair (D c : ℕ) : Prop where
  prime : c.Coprime 6
  large : 1 < c
  congr : c ≡ 1 [MOD D]

lemma Fair.coprime {D c} (h : Fair D c) : c.Coprime D := by
  rw [Nat.Coprime,h.congr.gcd_eq]; simp

lemma exists_fair (D : ℕ) [NeZero D] : ∃ c, Fair D c := by
  exact ⟨1 + D*6, (by simp), by have := NeZero.pos D; omega, by simp [Nat.ModEq]⟩

variable {D c : ℕ} [Tall D] {ι : Type} [Fintype ι] {E : EC ℚ}
variable {P : ι → Tile D} {Q : Tile D}

def single (c : ℕ) (Q : Tile D) : LiftK D 0 :=
  (sieve 0 c)⁻¹ • key (Garden.unit c Q)

def multiple (c : ℕ) (P : ι → Tile D) : LiftK D 0 :=
  (sieve 0 c)⁻¹ • key (stack (fun i => Garden.unit c (P i)))


theorem value_single (h : Fair D c) (hq : Q ≠ 0) :
    valueB (single c Q) = raw 0 Q := by
  erw [single, map_smul, value_key]
  have e : sieve 0 c • raw 0 Q = antiwind (Garden.unit c Q) ℚ :=
    Moment.ray_zero h.prime (bright_tile h.coprime hq)
      ((droplet 0 hq).ray.sieve h.congr)
  rw [← e, inv_smul_smul₀ (sieve_ne_zero 0 h.large)]

theorem value_multiple (h : Fair D c) (hp : ∀ i, P i ≠ 0) :
    valueB (multiple c P) = ∑ i, raw 0 (P i) := by
  rw [multiple,key_stack,Finset.smul_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => value_single h (hp i)

theorem receipt (h : Fair D c)
    (hp : ∀ i, Color (P i)) (hq : Color Q)
    (φ : PoseD D E) (C : Crossing φ.f) :
    Relic (C.transfer (Waterline.cup (lamp D 0) (multiple c P) (single c Q))) := by
  rw [lamp_zero,multiple,single,centered_cup
    (center_stack (fun i => center_unit h.prime h.coprime (hp i)))
    (center_unit h.prime h.coprime hq), map_smul]
  apply Relic.smul
  apply Arid.transfer _ _ (dim_vine D 0)
  exact Arid.stack (fun i => arid_unit h.prime h.coprime (hp i) hq)

theorem nutritious_proffer (φ : PoseD D E)
    (hp : ∀ i, Color (P i)) (hq : Color Q) :
    proffer φ 0 P Q ∈ nutritious E := by
  obtain ⟨c,h⟩ := exists_fair D
  obtain ⟨C⟩ := vine_crossing (φ.feeds here)
  have np (i) := (hp i).ne_zero
  rw [← basin_proffer np hq.ne_zero φ C (value_multiple h np)
      (value_single h hq.ne_zero) (by rw [Descends])]
  exact ((receipt h hp hq φ C).smul _).mem_nutritious

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Trove
