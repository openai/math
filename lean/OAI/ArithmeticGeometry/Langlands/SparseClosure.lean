module

public import OAI.NumberTheory.Langlands.SparseDefs
import OAI.NumberTheory.Langlands.Reading.SwapPath
import OAI.NumberTheory.Langlands.Book.Book

/-!
# Proof of sparse padding

Compare `r` and `s` in the first coordinate of a padded alphabet. Their distance is
bounded by the distance between `r × s` and `s × r` by the mixed CS inequality. The
latter pair are related by a sparse swap, so we use `Reading.six_swap`.
-/

universe u

namespace OAI.ArithmeticGeometry.Langlands

open Combinatorics.Langlands NumberTheory.Langlands

variable {Ω : Type} [Finite Ω] [Nonempty Ω]

private theorem exists_bins (r s : Reading Ω) :
    ∃ D : ℕ, r.degree s * s.degree r ≤ D ∧
      2 * D ∣ 2 ^ Book.padDepth Ω ∧
      Real.log (2 * D : ℕ) ≤ 2 * (1 + r.toll s) := by
  let n := r.degree s * s.degree r
  have hn : 0 < n := mul_pos (r.degree_pos _) (s.degree_pos _)
  have hn' : n ≤ Nat.card Ω ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul
      ((r.degree_le_count s).trans s.part.count_le_card)
      ((s.degree_le_count r).trans r.part.count_le_card)
  have lo : 2 * n ≤ 2 ^ Nat.clog 2 (2 * n) := Nat.le_pow_clog (by decide) _
  have hi : 2 ^ Nat.clog 2 (2 * n) ≤ (2 * n) * 2 := Book.pow_clog_bound (by omega)
  obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 (2 * n) = k + 1 := by
    cases h : Nat.clog 2 (2 * n)
    · rw [h, pow_zero] at lo; omega
    · exact ⟨_, rfl⟩
  have hpow : 2 * 2 ^ k = 2 ^ Nat.clog 2 (2 * n) := by rw [hk, pow_succ']
  refine ⟨2 ^ k, ?_, ?_, ?_⟩
  · change n ≤ _
    omega
  · rw [hpow]
    exact pow_dvd_pow _ (Nat.clog_mono_right _ (by omega))
  · have h2 : Real.log (2 : ℕ) ≤ 1 := by
      norm_num
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    have hlog : Real.log n = r.toll s := log_nat_mul (r.degree_pos _) (s.degree_pos _)
    rw [hpow]
    apply (log_nat_mono hi).trans
    rw [log_nat_mul (by omega) (by decide), log_nat_mul (by decide) hn, hlog]
    linarith [r.toll_nonneg s]

private theorem dist_six {X : Type*} [MetricSpace X] [Zero X] (B : Book Ω X)
    {b : ℝ} (hb : 0 ≤ b) {r s : Reading Ω} (h : Reading.Six b r s) :
    dist (B r.point) (B s.point) ^ 2 ≤ 36 * (B.rate * b) := by
  let f (x : Reading Ω) := B x.point
  let L := Real.sqrt (B.rate * b)
  have hL : L ^ 2 = B.rate * b := Real.sq_sqrt (mul_nonneg B.rate_nonneg hb)
  have hd {x y} (h : Reading.Step b x y) : dist (f x) (f y) ≤ L := by
    apply Real.le_sqrt_of_sq_le
    exact (B.dist_sq_of_le h.1).le.trans (mul_le_mul_of_nonneg_left h.2 B.rate_nonneg)
  obtain ⟨a,c,d,e,g,h1,h2,h3,h4,h5,h6⟩ := h
  have hle : dist (f r) (f s) ≤ 6 * L := by
    linarith [hd h1, hd h2, hd h3, hd h4, hd h5, hd h6,
      dist_triangle (f r) (f a) (f s), dist_triangle (f a) (f c) (f s),
      dist_triangle (f c) (f d) (f s), dist_triangle (f d) (f e) (f s),
      dist_triangle (f e) (f g) (f s),
      dist_comm (f c) (f a), dist_comm (f e) (f d), dist_comm (f s) (f g)]
  apply (pow_le_pow_left₀ dist_nonneg hle 2).trans
  rw [mul_pow, hL]
  norm_num

public theorem sparsePadding : SparsePadding.{u} := by
  intro Ω _ _ X _ _ _ B r s
  obtain ⟨D, hd, hdiv, hlog⟩ := exists_bins r s
  let o : Reading (Fin (2 ^ Book.padDepth Ω)) := ⊥
  let R := r.prod (s.prod o)
  let S := s.prod (r.prod o)
  let swap (x : Ω × Book.Pad Ω) : Ω × Book.Pad Ω := (x.2.1, x.1, x.2.2)
  let σ : Equiv.Perm (Ω × Book.Pad Ω) := ⟨swap, swap, fun _ => rfl, fun _ => rfl⟩
  have heq : R.comap σ = S := Reading.ext (Partn.ext fun _ _ =>
    ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩)
  have path : Reading.Six (Real.log (2 * D : ℕ)) R S := by
    rw [← heq]
    apply Reading.six_swap _ (fun _ => rfl)
    · rw [heq]
      simpa [R, S, Reading.degree_prod, Reading.degree_self]
    · dsimp only [R, o]
      rw [Reading.size_prod, Reading.size_prod, Reading.size_bot, Nat.card_fin]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdiv _) _
  calc
    _ ≤ dist (B R.point) (B S.point) ^ 2 := by
      apply pow_le_pow_left₀ dist_nonneg
      dsimp only [R,S]
      rw [Reading.point_prod, Reading.point_prod s (r.prod o)]
      exact B.dist_left_le ..
    _ ≤ 36 * (B.rate * Real.log (2 * D : ℕ)) := dist_six B (log_nat_nonneg _) path
    _ ≤ _ := by
      rw [Book.rate_left]
      linarith [mul_le_mul_of_nonneg_left hlog B.rate_nonneg,
        mul_nonneg B.rate_nonneg (r.toll_nonneg s), B.rate_nonneg]

end OAI.ArithmeticGeometry.Langlands
