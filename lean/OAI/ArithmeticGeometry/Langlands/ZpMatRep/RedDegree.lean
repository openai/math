module

public import OAI.ArithmeticGeometry.Langlands.RedLevel
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Ring.GeomSum

/-!
# Bounds on degrees in the congruence field tower
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.ZpMatRep

open NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

section General

private lemma entry {A : Matrix ι ι ℤ_[p]} {n : ℕ} :
    (PadicInt.toZModPow n).mapMatrix A = 0 ↔ ∀ i j, (p : ℤ_[p]) ^ n ∣ A i j := by
  simp only [← Matrix.ext_iff, Matrix.zero_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

private lemma pair {A B : Matrix ι ι ℤ_[p]} {m n : ℕ}
    (ha : (PadicInt.toZModPow m).mapMatrix A = 0)
    (hb : (PadicInt.toZModPow n).mapMatrix B = 0) :
    (PadicInt.toZModPow (m + n)).mapMatrix (A * B) = 0 := by
  refine entry.mpr fun i j => ?_
  rw [pow_add, Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => mul_dvd_mul (entry.mp ha i k) (entry.mp hb k j)

variable {G : Type*} [Group G] (ρ : ZpMatRep p G ι)

theorem red_pow_p {g : G} {n : ℕ} (hg : ρ.red n g = 1) (hg' : ρ.red 1 g = 1) :
    ρ.red (n + 1) (g ^ p) = 1 := by
  change (PadicInt.toZModPow 1).mapMatrix (ρ g) = 1 at hg'
  change (PadicInt.toZModPow (n + 1)).mapMatrix (ρ (g ^ p)) = 1
  rw [map_pow, ← sub_eq_zero,
    ← map_one ((PadicInt.toZModPow (p := p) (n + 1)).mapMatrix (m := ι)), ← map_sub,
    ← mul_geom_sum]
  apply pair
  · rwa [map_sub, map_one, sub_eq_zero]
  · simp only [map_sum, map_pow, hg', one_pow, Finset.sum_const, Finset.card_range]
    ext i j
    rw [Matrix.smul_apply, nsmul_eq_mul, Matrix.zero_apply]
    have he : (p : ZMod (p ^ 1)) = 0 := by rw [pow_one]; exact ZMod.natCast_self p
    rw [he, zero_mul]

theorem red_pow {g : G} (hg : ρ.red 1 g = 1) (n : ℕ) :
    ρ.red (n + 1) (g ^ (p ^ n)) = 1 := by
  induction n with
  | zero => simpa only [pow_zero, pow_one] using hg
  | succ n ih =>
    rw [pow_succ p n, pow_mul]
    exact ρ.red_pow_p ih (by rw [map_pow, hg, one_pow])

end General

variable (ρ : ZpMatRep p (AbsGal ℚ) ι)

theorem proj_sup_level (h : ρ.barRep.IsContinuous) (K : GField) (m : ℕ) (x : AbsGal ℚ) :
    (K ⊔ ρ.level m).proj x = 1 ↔ K.proj x = 1 ∧ ρ.red m x = 1 := by
  rw [GField.proj_eq_one, GField.proj_eq_one, GField.toLField_sup, LField.U_sup,
    ← MonoidHom.mem_ker, ← ρ.U_level h]
  rfl

theorem d_sup_level_le (h : ρ.barRep.IsContinuous) (K : GField) (m : ℕ) :
    (K ⊔ ρ.level m).d ≤ K.d * ((p ^ m) ^ (Fintype.card ι ^ 2)) :=
  (LField.d_sup_le ..).trans (Nat.mul_le_mul_left _ (ρ.d_level_le h m))

open GField in
theorem d_sup_level_eq (h : ρ.barRep.IsContinuous) (K : GField) {m : ℕ} (hm : 1 ≤ m) :
    ∃ e : ℕ, (K ⊔ ρ.level m).d = (K ⊔ ρ.level 1).d * p ^ e := by
  cases m with | zero => cases hm | succ m => ?_
  have le : K ⊔ ρ.level 1 ≤ K ⊔ ρ.level (m + 1) := sup_le_sup le_rfl (ρ.level_mono h hm)
  have hp : IsPGroup p (res le).ker := by
    rintro ⟨g, hg⟩
    obtain ⟨x, rfl⟩ := surjective_proj _ g
    rw [MonoidHom.mem_ker, res_proj, ρ.proj_sup_level h] at hg
    refine ⟨m, Subtype.ext ?_⟩
    change proj _ x ^ _ = 1
    rw [← map_pow, ρ.proj_sup_level h, map_pow, hg.1, one_pow]
    exact ⟨rfl, ρ.red_pow hg.2 m⟩
  obtain ⟨e, he⟩ := IsPGroup.iff_card.mp hp
  refine ⟨e, ?_⟩
  rw [← card_G, ← card_G, ← he, ← (res le).ker.index_mul_card, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (surjective_res le), Subgroup.card_top]

end OAI.ArithmeticGeometry.Langlands.ZpMatRep
