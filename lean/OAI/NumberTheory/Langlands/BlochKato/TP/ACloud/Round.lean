module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Defs
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone.Diagonal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Real scalar action via rounding control. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ACloud

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable (A : ACloud E X)

theorem zsmul (n : ℤ) {x : X} {r : ℝ≥0} (hx : x ∈ A.ball r) :
    n • x ∈ A.ball (n.natAbs * r) := by
  rcases n with n|n
  · simpa using A.nsmul n hx
  · simpa using A.neg (A.nsmul (n+1) hx)

theorem tame_root (x : A.tame) {n : ℕ} (hn : 0 < n) : ∃ y : X, n • y = (x:X) := by
  have he : E.Equivar (fun y : X => n • y) := fun m y => smul_comm _ _ _
  show (x:X) ∈ range (fun y : X => n • y)
  apply E.valid.reflect A.stone (A.stone.range he)
  refine nonpos_iff_eq_zero.mp (le_of_forall_pos_le_add fun c hc => ?_)
  rw [zero_add]
  obtain ⟨r,w⟩ := x.property c hc
  refine E.payMono w ?_
  intro m h
  obtain ⟨y,_,e⟩ := A.root (r := r) hn (A.mono
    (le_mul_of_one_le_left zero_le (by exact_mod_cast hn)) h)
  exact ⟨y,e⟩

/-- Cost control on any integer linear combination. -/
def Round (a : ℝ) (x y : X) : Prop :=
  ∀ i j : ℤ, ∀ (t : ℝ≥0), |i*a - j| < t → ∀ r,
    A.fee (i • y - j • x) (t*r) ≤ A.fee x r

private theorem err {a t : ℝ} {i j : ℤ} (h : |i*a - j| < t) :
    ∀ᶠ n : ℕ in atTop,
      ((i * ⌊n*a⌋ - n*j).natAbs : ℝ) ≤ n*t := by
  obtain ⟨k,hk⟩ := exists_nat_gt (|(i:ℝ)| / (t - |i*a-j|))
  filter_upwards [eventually_ge_atTop k] with n hn
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e := (div_lt_iff₀ (sub_pos.mpr h)).mp (hk.trans_le (Nat.cast_le.mpr hn))
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  push_cast
  calc
    _ = |n * ((i:ℝ)*a - j) + i * (⌊n*a⌋ - n*a)| := by ring_nf
    _ ≤ _ := by
      apply (abs_add_le ..).trans
      rw [abs_mul, abs_mul, abs_of_nonneg hn']
      have : |(i:ℝ)| * |(⌊n*a⌋:ℝ) - n*a| ≤ |(i:ℝ)| := by
        apply mul_le_of_le_one_right (abs_nonneg _)
        rw [abs_le]
        constructor <;> linarith [Int.floor_le (n*a), Int.lt_floor_add_one (n*a)]
      linarith

theorem exists_round (a : ℝ) (x : A.tame) : ∃ y, A.Round a x y := by
  have (n : ℕ) : ∃ y : X, 0 < n → n • y = ⌊n*a⌋ • (x:X) := by
    by_cases hn : 0 < n
    · obtain ⟨y,h⟩ := A.tame_root (⌊n*a⌋ • x) hn
      exact ⟨y,fun _ => h⟩
    · exact ⟨0,fun hp => (hn hp).elim⟩
  choose y hy using this
  obtain ⟨z,h⟩ := A.stone.diagonalCost A.stone (x:X) y
  refine ⟨z,fun i j t ht r => ?_⟩
  have he : E.Equivar (fun p : X × X => i • p.2 - j • p.1) := by
    intro m p
    simp [smul_comm _ m, smul_sub]
  specialize h _ ((A.stone.prod A.stone).preimage A.stone he (A.compact (t*r))) (A.fee x r)
  simp only [mem_preimage, he _ _] at h
  apply h
  filter_upwards [err ht, eventually_gt_atTop 0] with n herr hn
  apply E.valid.anti
  intro m hx
  change m • (i • y n - j • (x:X)) ∈ A.ball _
  apply A.desmul hn
  rw [smul_comm, smul_sub n, smul_comm n i, hy n hn, ← natCast_zsmul,
      ← mul_smul, ← mul_smul, ← sub_smul, smul_comm, ← mul_assoc]
  refine A.mono (mul_le_mul_left ?_ _) (A.zsmul _ hx)
  exact_mod_cast herr

theorem round_tame (a : ℝ) (x : A.tame) : ∃ y : A.tame, A.Round a x y := by
  obtain ⟨y,h⟩ := A.exists_round a x
  refine ⟨⟨y, ?_⟩, h⟩
  intro c hc
  obtain ⟨n,hn⟩ := exists_nat_gt |a|
  obtain ⟨r,w⟩ := x.property c hc
  refine ⟨n*r, ?_⟩
  simpa using (h 1 0 n (by simpa using hn) r).trans w

end ACloud

end OAI.NumberTheory.Langlands.BlochKato.TP
