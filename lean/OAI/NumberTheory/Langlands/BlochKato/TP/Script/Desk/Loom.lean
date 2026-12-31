module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk.Runs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Environment

/-!
# Evaluator construction

For the finite stage with denominator bound `n`, and for each nonzero
mark, power up a primitive Thread at that mark divided by `2 n!`.
There is no need to coordinate the choices across marks: the laws we
need are *homogeneous* separately. Use scalar evaluation at zero.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk

open ED Poles ArithmeticGeometry.Langlands.Script
open scoped Scalar

variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  {b : Board C α P V} [Scalar C] [Division] [TorsionData] [Module ℝ P] [Poles P]
  {D : Desk b} [AddCommGroup V] [Module Torsion.P V]

namespace Loom
open ED.Code

omit [Division] [TorsionData] in
private theorem clear_den {d : ℚ} {n : ℕ} (hd : d.den ≤ n) (hn : 0 ≤ d) :
    ∃ m : ℕ, (↑(2 * n.factorial) : ℚ)^2 * d = m * 2 := by
  obtain ⟨k, hk⟩ := Nat.dvd_factorial d.den_pos hd
  refine ⟨2 * n.factorial * k * d.num.toNat, ?_⟩
  have : (d.num.toNat : ℚ) = d.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hn)
  rw [Nat.cast_mul _ d.num.toNat, this, ← Rat.den_mul_eq_num, hk]
  push_cast
  ring

variable {h : V → ℝ} {n : ℕ} {i : α}

private theorem grade (N : Submodule K0 D.Double) (s : ℕ) :
    ∃ M : ℚ → Submodule K0 D.Double,
      1 ∈ M 0 ∧ (∀ d e, M d * M e ≤ M (d + e)) ∧
      (∀ d (m : ℕ), (s : ℚ)^2 * d = m * 2 → M d = N ^ m) ∧
      ∀ d, M d = 0 ∨ ∃ m : ℕ, (s : ℚ)^2 * d = m * 2 := by
  classical
  let M (d : ℚ) := if h : ∃ m : ℕ, (s : ℚ)^2 * d = m * 2 then N ^ h.choose else 0
  have pow d (m : ℕ) (hm : (s : ℚ)^2 * d = m * 2) : M d = N ^ m := by
    have hh : ∃ k : ℕ, (s : ℚ)^2 * d = k * 2 := ⟨m, hm⟩
    have : hh.choose = m := by
      exact_mod_cast mul_right_cancel₀ (by decide : (2:ℚ) ≠ 0) (hh.choose_spec.symm.trans hm)
    unfold M
    rw [dite_eq_left hh, this]
  have cases d : M d = 0 ∨ ∃ m : ℕ, (s : ℚ)^2 * d = m * 2 := by
    unfold M
    split
    · exact .inr ‹_›
    · exact .inl rfl
  refine ⟨M, ?_, ?_, pow, cases⟩
  · rw [pow 0 0 (by simp), pow_zero]
    exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  · intro d e
    rcases cases d with hz | ⟨m, hm⟩
    · rw [hz, zero_mul]; exact bot_le
    rcases cases e with hz | ⟨k, hk⟩
    · rw [hz, mul_zero]; exact bot_le
    rw [pow d m hm, pow e k hk, ← pow_add,
      pow (d+e) (m+k) (by rw [mul_add, hm, hk, Nat.cast_add, add_mul])]

variable [TorsionLaws] [IsOrderedAddMonoid P] (sc : Scales h)
include sc

private theorem origin : D.Pattern i h n 0 (fun _ => 1) := by
  refine ⟨?_, Submodule.mem_one.mpr ⟨1, map_one _⟩, ?_, ?_, fun _ _ => le_rfl, ?_⟩
  · have hz : h 0 = 0 := by simpa using sc.nsmul 0 0
    intro d; rw [hz, mul_zero]; exact .one
  · simp
  · exact fun _ _ _ => ⟨_, Pattern.origin_pair _⟩
  · intro l hl
    obtain ⟨j, hj⟩ : ∃ j, l.theta j 0 ≠ 0 := by
      rcases TorsionLaws.nonvanishing 0 with h|h
      · exact ⟨.inl false, by unfold Lens.theta; split <;> simp [h]⟩
      · exact ⟨.inl true, by unfold Lens.theta; split <;> simp [h]⟩
    exact ⟨_, hl j, _, Pattern.origin_pair _, Inj.scalar hj⟩

variable [Fintype α] [Measured C] [Phases] [InfiniteLaws]

private theorem create (hb : b.Valid h) (hn : 0 < n) (v) :
    ∃ M, D.Pattern i h n v M := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨_, origin sc⟩
  let s := 2 * n.factorial
  have hs : 0 < s := Nat.mul_pos (by decide) (Nat.factorial_pos n)
  obtain ⟨w, rfl⟩ : ∃ w, v = s • w := by
    have hh : (s : Torsion.P) ≠ 0 := by exact_mod_cast hs.ne'
    exact ⟨(s : Torsion.P)⁻¹ • v, by simpa only [Nat.cast_smul_eq_nsmul] using (smul_inv_smul₀ hh v).symm⟩
  obtain ⟨T, ht⟩ := D.thread hb i (sc.nonneg w)
  obtain ⟨M, one, mul, pow, cases⟩ := grade (Submodule.span K0 T) s
  refine ⟨M, ?_, one, mul, ?_, fun e => (hv e).elim, ?_⟩
  · intro d
    rcases cases d with hz | ⟨m, hm⟩
    · rw [hz]; exact .zero
    have hre : (s : ℝ)^2 * d = m * 2 := by exact_mod_cast hm
    rw [pow d m hm, sc.nsmul, ← mul_assoc, mul_comm (d : ℝ), hre, mul_assoc]
    exact ht.cloth.pow m
  · intro d hd f hf
    rcases lt_or_ge d 0 with hn | hn
    · rw [unary_neg hn, Submodule.mem_bot] at hf
      refine ⟨0, ?_⟩
      rw [hf, map_zero]
      exact zero_mem _
    obtain ⟨m, hm⟩ := clear_den hd hn
    rw [pow d m hm]
    exact ht.run hm hf
  · intro l _
    have hd : l.width.den ≤ n := by unfold Lens.width; split <;> exact hn
    obtain ⟨m, hm⟩ := clear_den hd (by unfold Lens.width; split <;> norm_num)
    rw [pow _ m hm]
    exact ht.run_inj hm hs

end Loom

theorem evaluator [TorsionLaws] [IsOrderedAddMonoid P] [Fintype α]
    [Measured C] [Code.Phases] [Code.InfiniteLaws]
    {h} (hb : b.Valid h) (sc : Scales h) (i) {n} (hn : 0 < n) :
    Nonempty (D.Evaluator i h n) :=
  Pattern.evaluator hb hn (Loom.create sc hb hn)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk
