module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Convexity by folding

A short alternative to smoothing submodular homogeneous functions
on a finite orthant, for `:entropy:intrinsic`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open Set

private lemma fill (S : Set ℝ) (h : IsClosed S) (h0 : 0 ∈ S) (h2 : 2 ∈ S)
    (hgap : ∀ s ∈ S, ∀ t ∈ S, 0 ≤ s → s < t → t ≤ 2 → ∃ u ∈ S, s < u ∧ u < t) :
    1 ∈ S := by
  obtain ⟨s, ⟨⟨hs, ls⟩, ms⟩, max⟩ :=
    (isCompact_Icc.inter_right h).exists_isGreatest
      (show (Icc 0 1 ∩ S).Nonempty from ⟨0, left_mem_Icc.mpr zero_le_one, h0⟩)
  obtain ⟨t, ⟨⟨lt, ht⟩, mt⟩, min⟩ :=
    (isCompact_Icc.inter_right h).exists_isLeast
      (show (Icc 1 2 ∩ S).Nonempty from ⟨2, right_mem_Icc.mpr (by norm_num), h2⟩)
  rcases ls.eq_or_lt with rfl|st
  · exact ms
  obtain ⟨u, mu, su, ut⟩ := hgap s ms t mt hs (st.trans_le lt) ht
  rcases le_total u 1 with le|le
  · exact (su.not_ge (max ⟨⟨hs.trans su.le, le⟩, mu⟩)).elim
  · exact (ut.not_ge (min ⟨⟨le, ut.le.trans ht⟩, mu⟩)).elim

variable {I : Type*} (f : (I → ℝ) → ℝ)
  (cts : Continuous f)
  (hom : ∀ a : ℝ, 0 ≤ a → ∀ x, f (a • x) = a * f x)
  (sub : ∀ x y, f (x ⊓ y) + f (x ⊔ y) ≤ f x + f y)

/-- Apart from coordinates in p, all coordinates have fixed ratios to i. -/
private def Tied (i : I) (p : Finset I) (w x : I → ℝ) : Prop :=
  (∀ j, 0 < x j) ∧ ∀ j ∉ p, x j = w j * x i

include cts hom in
private lemma of_weak {i p w}
    (weak : ∀ x y, Tied i p w x → Tied i p w y →
      ∃ a : ℝ, 0 < a ∧ f (a • x + y) ≤ a * f x + f y)
    (x y) (hx : Tied i p w x) (hy : Tied i p w y) :
    f (x + y) ≤ f x + f y := by
  let z (t : ℝ) := t • x + (2 - t) • y
  have tied t (h : 0 ≤ t) (l : t ≤ 2) : Tied i p w (z t) := by
    constructor
    · intro j
      change 0 < t * x j + (2 - t) * y j
      obtain rfl|pos := h.eq_or_lt
      · simpa using mul_pos (by norm_num : (0 : ℝ) < 2) (hy.1 j)
      exact add_pos_of_pos_of_nonneg (mul_pos pos (hx.1 j))
        (mul_nonneg (by linarith) (hy.1 j).le)
    · intro j hj
      simp [z, hx.2 j hj, hy.2 j hj]
      ring
  let S := {t | f (z t) ≤ t * f x + (2 - t) * f y}
  suffices 1 ∈ S by simpa [S, z, show (2 : ℝ) - 1=1 by norm_num] using this
  refine fill S (isClosed_le (by unfold z; fun_prop) (by fun_prop)) ?_ ?_ ?_
  · simp [S, z, hom 2 (by norm_num)]
  · simp [S, z, hom 2 (by norm_num)]
  intro s hs t ht h0 hst h2
  obtain ⟨a, pa, g⟩ := weak _ _ (tied s h0 (hst.le.trans h2)) (tied t (h0.trans hst.le) h2)
  let u := (a * s + t) / (a + 1)
  have p : 0 < a + 1 := by positivity
  have e : (a + 1) * u = a * s + t := mul_div_cancel₀ _ p.ne'
  refine ⟨u, ?_, (lt_div_iff₀ p).mpr (by linarith),
    (div_lt_iff₀ p).mpr (by nlinarith)⟩
  apply (mul_le_mul_iff_right₀ p).mp
  rw [← hom _ p.le, show (a + 1) • z u = a • z s + z t from ?_]
  · exact g.trans ((add_le_add (mul_le_mul_of_nonneg_left hs pa.le) ht).trans_eq (by
      linear_combination (f y - f x) * e))
  · ext j
    simp only [z, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linear_combination (x j - y j) * e

private lemma balance (xi xj yi yj : ℝ)
    (hx : 0 < xi) (hx' : 0 < xj) (hy : 0 < yi) (hy' : 0 < yj) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ a * xj = c * yi ∧ yj = c * (a * xi) := by
  let a := Real.sqrt (yi * yj / (xi * xj))
  have pa : 0 < a := by unfold a; positivity
  refine ⟨a, a * xj / yi, pa, by positivity, (div_mul_cancel₀ _ hy.ne').symm, ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hy.ne']
  have e : a ^ 2 = _ := Real.sq_sqrt (by positivity : 0 ≤ yi * yj / (xi * xj))
  rw [eq_div_iff (mul_pos hx hx').ne'] at e
  linarith only [e]

include cts hom sub in
private lemma fold_induct (i : I) (p : Finset I) (w : I → ℝ) (hw : ∀ j, 0 < w j)
    (x y) (hx : Tied i p w x) (hy : Tied i p w y) :
    f (x + y) ≤ f x + f y := by
  classical
  induction p using Finset.induction_on generalizing w x y with
  | empty =>
    have ex : x = x i • w := funext fun j => (hx.2 j (by simp)).trans (mul_comm _ _)
    have ey : y = y i • w := funext fun j => (hy.2 j (by simp)).trans (mul_comm _ _)
    rw [ex, ey, ← add_smul, hom _ (add_pos (hx.1 i) (hy.1 i)).le, hom _ (hx.1 i).le,
      hom _ (hy.1 i).le, add_mul]
  | @insert j p _ ih =>
    refine of_weak f cts hom ?_ x y hx hy
    intro x y hx hy
    obtain ⟨a, c, pa, pc, ej, ej'⟩ :=
      balance _ _ _ _ (hx.1 i) (hx.1 j) (hy.1 i) (hy.1 j)
    let v := Function.update w j c
    have pv k : 0 < v k := by
      by_cases e : k = j
      · simpa [v, e]
      · simpa [v, e] using hw k
    have both k (hk : k ∉ p) :
        let r := a • x ⊓ y
        let s := a • x ⊔ y
        r k = v k * r i ∧ s k = v k * s i := by
      change min (a * x k) (y k) = _ * min (a * x i) (y i) ∧
        max (a * x k) (y k) = _ * max (a * x i) (y i)
      rw [mul_min_of_nonneg _ _ (pv k).le, mul_max_of_nonneg _ _ (pv k).le]
      by_cases e : k = j
      · subst k
        rw [ej, ej']
        simpa [v] using And.intro (min_comm (c * y i) (c * (a * x i)))
          (max_comm (c * y i) (c * (a * x i)))
      · have k' : k ∉ insert j p := by simp [e, hk]
        simp [hx.2 k k', hy.2 k k', v, e, mul_left_comm a (w k)]
    refine ⟨a, pa, ?_⟩
    rw [← hom a pa.le,
      ← show (a • x ⊓ y) + (a • x ⊔ y) = a • x + y from
        funext fun k => inf_add_sup (a * x k) (y k)]
    refine (ih v pv _ _ ?_ ?_).trans (sub _ _)
    · exact ⟨fun k => lt_min (mul_pos pa (hx.1 k)) (hy.1 k), fun k h => (both k h).1⟩
    · exact ⟨fun k => (hy.1 k).trans_le (le_max_right _ _), fun k h => (both k h).2⟩

open Filter Topology in
include cts hom sub in
theorem fold_subadd [Finite I] (x y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f (x + y) ≤ f x + f y := by
  let := Fintype.ofFinite I
  rcases isEmpty_or_nonempty I with h|⟨⟨i⟩⟩
  · have : f 0 = 0 := by simpa using hom 0 le_rfl 0
    simp [Subsingleton.elim x 0, Subsingleton.elim y 0, this]
  let bump (z : I → ℝ) (a : ℝ) k := z k + a
  have lim z : Tendsto (bump z) (𝓝[>] 0) (𝓝 z) :=
    tendsto_pi_nhds.mpr fun k => by
      simpa [bump] using (tendsto_const_nhds.add
        (tendsto_id'.mpr nhdsWithin_le_nhds) :
        Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (z k + 0)))
  apply le_of_tendsto_of_tendsto (cts.continuousAt.tendsto.comp ((lim x).add (lim y)))
    ((cts.continuousAt.tendsto.comp (lim x)).add (cts.continuousAt.tendsto.comp (lim y)))
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact fold_induct f cts hom sub i Finset.univ (fun _ => 1) (fun _ => zero_lt_one) _ _
    ⟨fun k => add_pos_of_nonneg_of_pos (hx k) ht, by simp⟩
    ⟨fun k => add_pos_of_nonneg_of_pos (hy k) ht, by simp⟩

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
