module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairTest.PairCylinder

/-!
# Finite-stage row and column amplification

We amplify the singular-value tail of a single arrow into a fixed proportion
for a relaxed test. This works for all scrolls obeying the law (and all
thresholds) simultaneously, important because scrolls can vary within the
clock stage.

A variant of D:amplify: use *binary* columns then rows, retaining all
spectators. This allows the miss estimate to iterate, no two-sided inclusion-
exclusion. Our test uses larger label rate but a correspondingly larger
right-agent rate; the net rate matches.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open _root_.MeasureTheory Filter
open scoped Ac NNReal Topology

variable {C : Ac.{0}} [Tensor C]

open Dress

variable {k : Kit C} {s : Scroll C} {A B : C}

namespace PairTest

open Real

private theorem hit_iter {X : Type*} (D : X → X) (G : X → Prop) (M F : X → ℝ)
    (dg : ∀ x, G x → G (D x))
    (pos : ∀ x, G x → 0 < M x)
    (dm : ∀ x, G x → M (D x) = M x ^ 2)
    (le : ∀ x, G x → F x ≤ M x)
    (miss : ∀ x, G x → M x ^ 2 - F (D x) ≤ (M x - F x)^2)
    {x} (g : G x) (n : ℕ) (many : M x ≤ 2^n * F x) :
    M (D^[n] x) ≤ 2 * F (D^[n] x) := by
  have gi (i : ℕ) : G (D^[i] x) := by
    induction i with
    | zero => exact g
    | succ i ih => rw [Function.iterate_succ_apply']; exact dg _ ih
  have b (i : ℕ) :
      M (D^[i] x) - F (D^[i] x) ≤
      M (D^[i] x) * exp (-(2^i * F x / M x)) := by
    induction i with
    | zero =>
      rw [Function.iterate_zero_apply, pow_zero, one_mul]
      have hx := pos x g
      apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hx.le)
      apply le_of_eq
      field_simp; ring
    | succ i ih =>
      rw [Function.iterate_succ_apply', dm _ (gi _)]
      have e : -(2^(i+1) * F x / M x) = 2 * -(2^i * F x / M x) := by ring
      rw [e, two_mul, exp_add, ← sq, ← mul_pow]
      exact (miss _ (gi i)).trans (pow_le_pow_left₀ (sub_nonneg.mpr (le _ (gi _))) ih _)
  have hb : exp (-(2^n * F x / M x)) ≤ 2⁻¹ := by
    rw [exp_neg]
    have : 1 ≤ 2^n * F x / M x := (le_div_iff₀ (pos _ g)).mpr (by simpa)
    exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (2^n * F x / M x)])
  linarith [(b n).trans (mul_le_mul_of_nonneg_left hb (pos _ (gi n)).le)]

variable {T : PairTest A B}

private theorem cols (g : T.Good k) (n : ℕ) :
    let S := col^[n] T
    S.Good k ∧ S.ratio k = 2^n * T.ratio k ∧ S.right k = 2^n * T.right k ∧
      Fintype.card S.L = 2^n * Fintype.card T.L := by
  induction n with
  | zero => simp [g]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h, hr, hy, hc⟩ := ih
    refine ⟨h.col, ?_, ?_, ?_⟩
    · rw [h.col_ratio, hr]; ring
    · rw [h.col_right, hy]; ring
    · change Fintype.card (Bool × (col^[n] T).L) = _
      rw [Fintype.card_prod, Fintype.card_bool, hc]
      ring

private theorem rows (g : T.Good k) (n : ℕ) :
    let S := row^[n] T
    S.Good k ∧ S.ratio k = T.ratio k / 2^n ∧ S.right k = T.right k ∧
      Fintype.card S.L = 2^n * Fintype.card T.L := by
  induction n with
  | zero => simp [g]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h, hr, hy, hc⟩ := ih
    refine ⟨h.row, ?_, h.row_right.trans hy, ?_⟩
    · rw [h.row_ratio, hr, pow_succ]; field_simp
    · change Fintype.card (Bool × (row^[n] T).L) = _
      rw [Fintype.card_prod, Fintype.card_bool, hc]
      ring

section

variable (h : s.Law k) (c e : ℝ≥0) (f : Mor A B) (t : ℝ)
include h

private theorem cols_hit (g : T.Good k) (n : ℕ)
    (many : T.source k ≤ 2^n * tail (T.law s c e f) t) :
    let S := col^[n] T
    S.source k ≤ 2 * tail (S.law s c e f) t := by
  refine hit_iter col (·.Good k) (·.source k) (fun T => tail (T.law s c e f) t)
    (fun _ a => a.col) (fun _ a => a.source_pos) (fun _ _ => col_source)
    ?_ (fun _ a => a.col_tail h c e f t) g n many
  intro R a
  have := (a.capped h c e f).finite
  exact (measureReal_mono (Set.subset_univ _)).trans
    ((h.mass_src (a.src c e) (a.tgt c e) _).trans_eq src_rank)

private theorem rows_hit (g : T.Good k) (n : ℕ)
    (many : T.target k ≤ 2^n * tail (T.law s c e f) t) :
    let S := row^[n] T
    S.target k ≤ 2 * tail (S.law s c e f) t := by
  refine hit_iter row (·.Good k) (·.target k) (fun T => tail (T.law s c e f) t)
    (fun _ a => a.row) (fun _ a => a.target_pos) (fun _ _ => row_target)
    ?_ (fun _ a => a.row_tail h c e f t) g n many
  intro R a
  have := (a.capped h c e f).finite
  exact (measureReal_mono (Set.subset_univ _)).trans
    ((h.mass_tgt (a.src c e) (a.tgt c e) _).trans_eq tgt_rank)

end

private theorem two_near {x : ℝ} (hx : 1 ≤ x) : ∃ n : ℕ, x ≤ 2^n ∧ (2:ℝ)^n ≤ 2*x := by
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near hx (show (1:ℝ) < 2 by norm_num)
  exact ⟨_, hn'.le, by rw [pow_succ]; linarith⟩

/-- Finite-stage amplifier. The same test works for every scroll and threshold. -/
theorem amplify (ha : k.good A) (hb : k.good B) {K : ℝ} (hp : 0 < K)
    {a b : ℝ} (ea : k.rank A = a) (eb : k.rank B = b) (hka : K ≤ a) (hkb : K ≤ b) :
    ∃ T : PairTest A B, T.Good k ∧
      T.ratio k ∈ Set.Icc (1/4) (1/2) ∧
      T.right k ∈ Set.Icc (a/K*b) (2 * (a/K*b)) ∧
      Fintype.card T.L ≤ 16 * (a/K * (b/K)) ∧
      ∀ (s : Scroll C), s.Law k → ∀ c e f t,
        K ≤ tail (s.law (.leaf A c) (.leaf B e) f) t →
        T.source k ≤ 8 * tail (T.law s c e f) t := by
  have pa := hp.trans_le hka
  have pb := hp.trans_le hkb
  let T := single A B
  have g : T.Good k := good_single ha hb (ea.symm ▸ pa) (eb.symm ▸ pb)
  have ts : T.source k = a := by simp [T, source, ea, k.rank_unit]
  have tr : T.ratio k = b/a := by simp [T, ratio, source, ea, target, k.rank_unit, eb]
  have ty : T.right k = b := by simp [T, right, eb, k.rank_unit]
  obtain ⟨n, hn, hn'⟩ := two_near ((one_le_div hp).mpr hka)
  let S := col^[n] T
  obtain ⟨gs, rs, ys, cs⟩ := cols g n
  rw [tr] at rs
  rw [ty] at ys
  have e : a/K * (b/a) = b/K := by field_simp
  have lo : 1 ≤ S.ratio k := calc
    _ ≤ b/K := (one_le_div hp).mpr hkb
    _ = _ := e.symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right hn (div_nonneg pb.le pa.le)).trans_eq rs.symm
  have hi : S.ratio k ≤ 2*(b/K) := by
    rw [rs, ← e, ← mul_assoc]
    gcongr
  obtain ⟨m, hm, hm'⟩ := two_near (show 1 ≤ 2 * S.ratio k by linarith)
  let R := row^[m] S
  obtain ⟨gr, rr, yr, cr⟩ := rows (T := S) gs m
  have rl : 1/4 ≤ R.ratio k := by
    rw [rr, le_div_iff₀ (by positivity)]
    linarith
  have ru : R.ratio k ≤ 1/2 := by
    rw [rr, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨R, gr, ⟨rl,ru⟩, ?_, ?_, ?_⟩
  · rw [yr, ys, ← mul_assoc]
    constructor <;> gcongr
  · have ct : Fintype.card T.L = 1 := Fintype.card_unit
    rw [cr, cs, ct, mul_one]
    push_cast
    calc
      _ ≤ 8 * (b/K) * (2 * (a/K)) := by
        have : (2:ℝ)^m ≤ 8 * (b/K) := by linarith
        gcongr
      _ = _ := by ring
  · intro s h c e f t hf
    have s_hit : S.source k ≤ 2 * tail (S.law s c e f) t := by
      refine cols_hit h c e f t g n ?_
      rw [ts, single_law h ha hb]
      exact ((div_le_iff₀ hp).mp hn).trans (by gcongr)
    have m_many : S.target k ≤ 2^m * tail (S.law s c e f) t := calc
      _ = S.ratio k * S.source k := (div_mul_cancel₀ _ gs.source_pos.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left s_hit gs.ratio_pos.le
      _ ≤ _ := by
        rw [← mul_assoc, mul_comm _ (2:ℝ)]
        exact mul_le_mul_of_nonneg_right hm measureReal_nonneg
    have r_hit : R.target k ≤ 2 * tail (R.law s c e f) t := rows_hit h c e f t gs m m_many
    have : 1/4 * R.source k ≤ R.target k := (le_div_iff₀ gr.source_pos).mp rl
    linarith

end PairTest
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
