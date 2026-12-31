module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Tile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balancing the capacity bounds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

/-- Pair coarse tile T with a fine one one-quarter its width. -/
def fine (T : Tile) : Tile where
  x := T.x
  count := 4 * T.count
  w := T.w / 4
  pos := div_pos T.pos (by norm_num)
  total := by rw [← T.total]; push_cast; ring

/-- Pick scales with room for k steps and width margin for
jumps at cost P. Aperture 4kP, fine width P/(4p). -/
lemma tiles {k P p : ℕ} (hk : 0 < k) (hP : 0 < P) (hp : 0 < p) (fresh : ℕ) :
    ∃ T : Tile, fresh ≤ T.x ∧ T.count = 4 * p * k ∧ 4 * (fine T).w * p = P ∧
      (fine T).w + k * (2 * (P:ℝ)) ≤ aperture (fine T).x := by
  obtain ⟨x,hx,e⟩ := exists_aperture (by positivity : 0 < (4:ℚ)*k*P) fresh
  push_cast at e
  let T : Tile :=
    { x := x
      count := 4 * p * k
      w := (P:ℝ) / p
      pos := by positivity
      total := by
        rw [e]; push_cast
        calc
          _ = 4 * (k:ℝ) * ((P:ℝ)/p * p) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ (by positivity)] }
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have eq : 4 * (fine T).w * p = (P:ℝ) := by
    change 4 * ((P:ℝ) / p / 4) * p = _
    rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0), div_mul_cancel₀ _ (by positivity)]
  refine ⟨T, hx, rfl, eq, ?_⟩
  change _ ≤ aperture x
  rw [e]
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_left hp1 (fine T).pos.le, (fine T).pos,
    mul_le_mul_of_nonneg_right hk1 (Nat.cast_nonneg (α:=ℝ) P), eq]

/-- Quadratic detection versus linear sampling. -/
lemma balance {p e N : ℕ} (hN : 0 < N) {T : Tile}
    (cut : T.count = 4 * p * (e * N)) {R M d J : ℝ}
    (upper : (T.count : ℝ)^2 * R ≤ J * T.count * M)
    (lower : ((N/2 + 1)^2 : ℕ) * d ≤ ((fine T).count : ℝ)^2 * R)
    (hd : 0 ≤ d) :
    N * d ≤ (256 * J * p) * e * M := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by positivity)
  calc
    (N:ℝ) * (N*d) ≤ 4 * (((N/2+1)^2 : ℕ) * d) := by
      rw [← mul_assoc, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hd
      norm_cast
      have h : N ≤ 2 * (N/2+1) := by omega
      calc
        N * N ≤ (2*(N/2+1)) * (2*(N/2+1)) := Nat.mul_le_mul h h
        _ = _ := by ring
    _ ≤ 4 * (((fine T).count : ℝ)^2 * R) := mul_le_mul_of_nonneg_left lower (by norm_num)
    _ = 64 * ((T.count : ℝ)^2 * R) := by simp only [fine, Nat.cast_mul]; push_cast; ring
    _ ≤ 64 * (J * T.count * M) := mul_le_mul_of_nonneg_left upper (by norm_num)
    _ = _ := by rw [cut]; push_cast; ring

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
