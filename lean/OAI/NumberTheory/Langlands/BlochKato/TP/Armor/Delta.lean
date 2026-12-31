module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Law
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Congruence linearization for coefficient movement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor


variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {ρ : AbsGal ℚ → Matrix I I ℤ_[p]} {S : Finset (Place ℚ)}


/-- Matrix reduction. -/
def chip (m : ℕ) : Matrix I I ℤ_[p] →+* Matrix I I (ZMod (p^m)) :=
  (PadicInt.toZModPow m).mapMatrix

variable {m n : ℕ} {A B : Matrix I I ℤ_[p]}

lemma chip_eq_zero :
    chip m A = 0 ↔ ∃ B, A = (p:ℤ_[p])^m • B := by
  rw [← Matrix.ext_iff]
  change (∀ i j, PadicInt.toZModPow m (A i j) = 0) ↔ _
  simp only [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  constructor
  · intro h
    choose B hB using h
    exact ⟨Matrix.of B, Matrix.ext hB⟩
  · rintro ⟨B, rfl⟩ i j
    exact ⟨_, rfl⟩

lemma chip_down (h : n ≤ m) (he : chip m A = chip m B) : chip n A = chip n B := by
  obtain ⟨C,hC⟩ := chip_eq_zero.mp (show chip m (A-B) = 0 by simp [he])
  rw [← sub_eq_zero, ← map_sub, chip_eq_zero, hC]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_smul]
  exact ⟨_, rfl⟩


/-- Linearization on any subgroup acting trivially modulo the given positive
exponent. -/
lemma Sound.exists_delta (hr : Sound ρ S) (hm : 1 ≤ m) (H : Subgroup (AbsGal ℚ))
    (hH : ∀ g ∈ H, chip m (ρ g) = 1) :
    ∃ f : H →* Multiplicative (Matrix I I (ZMod (p^1))),
      ∀ g : H, f g = 1 → chip (m+1) (ρ g) = 1 := by
  have hon (g : H) : chip m (ρ g - 1) = 0 := by simp [hH g g.prop]
  choose d hd using fun g => chip_eq_zero.mp (hon g)
  have hp : (p:ℤ_[p])^m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne _))
  have hd1 : d 1 = 0 :=
    smul_right_injective _ hp (by dsimp only; rw [← hd]; simp [hr.one])
  have hdm (g h) : chip 1 (d (g * h)) = chip 1 (d g) + chip 1 (d h) := by
    rw [← map_add]
    apply chip_down hm
    rw [← sub_eq_zero, ← map_sub, chip_eq_zero]
    refine ⟨d g * d h, smul_right_injective _ hp ?_⟩
    dsimp only
    rw [smul_sub, smul_add, ← hd, ← hd, ← hd, Subgroup.coe_mul, hr.mul]
    rw [← Matrix.smul_mul, ← mul_smul_comm, ← hd, ← hd]
    simp only [mul_sub, sub_mul, mul_one, one_mul]
    abel

  let f : H →* Multiplicative (Matrix I I (ZMod (p^1))) :=
    { toFun := fun g => .ofAdd (chip 1 (d g))
      map_one' := by simp [hd1]
      map_mul' := by intros; simp [hdm] }
  refine ⟨f, fun g hg => ?_⟩
  change chip 1 (d g) = 0 at hg
  obtain ⟨e, he⟩ := chip_eq_zero.mp hg
  rw [← map_one (chip (m+1)), ← sub_eq_zero, ← map_sub, chip_eq_zero, hd, he]
  exact ⟨e, by rw [pow_add, mul_smul]⟩

