module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThinPulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Base

/-!
# A normalization bundle for dyadic pulses
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

/-- Dyadic amplification via two prime radices. -/
private lemma dome (T : Tape A) [T.Base] {m : ℝ} (hm : 0 ≤ m) (k : ℕ) :
    ∃ Y : A.C, Neutral Y ∧ mass Y = 2^k ∧ Nonempty (Y ⊗ T.obj m ≅ T.obj (2^k * m)) := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    exact ⟨𝟙_ _, inferInstance, mass_unit, ⟨λ_ _⟩⟩
  | succ k ih =>
    obtain ⟨Y, n, h, ⟨e⟩⟩ := ih
    let w := 2^k * m
    have hw : 0 ≤ w := by unfold w; positivity
    obtain ⟨p, q, pq⟩ := exists_pair_ne Nat.Primes
    have := T.iso_desc_radix pq hw hw rfl
    have := preservesBinaryBiproducts_of_preservesBiproducts (tensorRight (T.obj m))
    rw [pow_succ', mul_assoc, two_mul, two_mul]
    refine ⟨Y ⊞ Y, inferInstance, by rw [mass_biprod, h], ⟨?_⟩⟩
    exact (tensorRight _).mapBiprod Y Y ≪≫ biprod.mapIso e e ≪≫
      asIso (biprod.desc (T.radix p w (w+w)) (T.radix q w (w+w)))

open FreqBox

lemma dyadic (T : Tape A) [T.Base] (F : Level) :
    ∃ B : ℕ → FreqBox, ThinBox 0 B ∧ ∀ n, ∃ Y : A.C, Neutral Y ∧
      mass Y * ((B n).pulse F 1).mu = 1 ∧
      Nonempty (Y ⊗ T.obj ((B n).pulse F 1).mu ≅ T.obj 1) := by
  have hd : 0 < (F.degree : ℝ) := by exact_mod_cast F.degree_pos
  let x (n : ℕ) : ℝ := (1/2)^(n+1)
  have p (n) : 0 < x n := by unfold x; positivity
  have h (n) : x n ≤ 0.54 := by
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ n+1)).trans ?_
    norm_num
  let B (n) := ofLen 0 (x n) ((x n)^2 * F.degree) (p n) (h n)
    (mul_pos (sq_pos_of_pos (p n)) hd)
  have t : Tendsto x atTop (𝓝 0) := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num)).comp (tendsto_add_atTop_nat 1)
  refine ⟨B, ⟨tendsto_const_nhds, by simpa [B], ?_⟩, ?_⟩
  · have r := t.mul_const (F.degree : ℝ)
    rw [zero_mul] at r
    refine r.congr fun n => ?_
    simp only [B, ofLen_len, ofLen_h]
    exact (eq_div_iff (p n).ne').mpr (by ring)
  · intro n
    obtain ⟨Y, a, b, c⟩ := T.dome (mu_pulse_pos (B n) F 1).le ((n+1)*3)
    have z : 2^((n+1)*3) * ((B n).pulse F 1).mu = 1 := by
      simp only [B, mu_pulse, μ, ofLen_len, ofLen_h, x, pow_mul, one_div, inv_pow]
      field_simp
    rw [z] at c
    exact ⟨Y, a, b.symm ▸ z, c⟩

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
