module

public import OAI.CategoryTheory.Langlands.Witness.Family.Separation
import Mathlib.Tactic.Positivity

/-!
# Plateau and pair mass bound

From simultaneous exponential separation and subexponential costs to a single
family at a single list size: there is a span of positive mass such that two
spans from separated sets together cost not much more than this mass (even with
list budgets proportionally increased). This bound will survive promotion.
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Witness

open NumberTheory.Langlands

open Set Filter

variable {G L ι : Type*} [Lattice L] [BoundedOrder L] [Ranked L]

/-- Two-span bound for a family, list length `k`, and cost `B`. -/
def PairBound (x : G → L) (k : ℕ) (A D : Set G) (B : ℝ) : Prop :=
  ∀ u v : Finset G, (u : Set G) ⊆ A → (v : Set G) ⊆ D → u.card + v.card ≤ 3 * k →
    rk (u.sup x) + rk (v.sup x) ≤ B

theorem PairBound.map {M : Type*} [Lattice M] [BoundedOrder M] [Ranked M]
    {x : G → L} {k : ℕ} {A D : Set G} {B : ℝ}
    (h : PairBound x k A D B) (y : G → M) {c : ℝ} (hc : 0 ≤ c)
    (hy : ∀ u : Finset G, rk (u.sup y) ≤ rk (u.sup x) * c) :
    PairBound y k A D (B * c) := by
  intro u v hu hv hcard
  refine (add_le_add (hy u) (hy v)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (h u v hu hv hcard) hc

private theorem plateau {m : Finset G → ℝ} {p r : ℝ} {n : ℕ}
    (hp : 0 ≤ p) (hr : 1 < r)
    (h₀ : ∃ l : Finset G, l.card ≤ 1 ∧ p ≤ m l)
    (hn : ∀ l : Finset G, l.card ≤ 3 ^ n → m l < r ^ n * p) :
    ∃ l : Finset G, 3 * l.card ≤ 3 ^ n ∧ p ≤ m l ∧
      ∀ t : Finset G, t.card ≤ 3 * l.card → m t ≤ r * m l := by
  by_contra! h
  have hr0 : 0 ≤ r := le_trans zero_le_one hr.le
  have H (j : ℕ) (hj : j ≤ n) : ∃ l : Finset G, l.card ≤ 3 ^ j ∧ r ^ j * p ≤ m l := by
    induction j with
    | zero => simpa using h₀
    | succ j ih =>
      obtain ⟨l, hl, hm⟩ := ih (Nat.le_of_succ_le hj)
      have hc : 3 * l.card ≤ 3 ^ (j + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left _ hl
      obtain ⟨t, ht, ht'⟩ := h l (hc.trans (Nat.pow_le_pow_right (by decide) hj))
        ((le_mul_of_one_le_left hp (one_le_pow₀ hr.le)).trans hm)
      refine ⟨t, ht.trans hc, ?_⟩
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left hm hr0).trans ht'.le
  obtain ⟨l, hl, hm⟩ := H n le_rfl
  exact (hn l hl).not_ge hm

namespace Family

variable [TopologicalSpace G] {I : Type*}
  {V : I → Type*} [∀ i, Lattice (V i)] [∀ i, BoundedOrder (V i)] [∀ i, Ranked (V i)]

theorem Sep.eventually {F : Family G V} {s : ℕ → I} {A D : Set G}
    (h : F.Sep s A D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, SmallOverlap n (F.x (s n)) A D (ε * F.p (s n)) := by
  obtain ⟨r, hr, hr', hh⟩ := h
  filter_upwards [hh,
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').eventually_lt_const hε] with n hn he
  exact fun _ _ hu hv hc hd => (hn _ _ hu hv hc hd).trans
    (mul_le_mul_of_nonneg_right he.le (F.pos _).le)

/-- Existence of a family and a span such that the span has positive mass
and controls costs for each pair of sets. -/
theorem exists_bound [CompactSpace G] [Nonempty G] (F : Family G V)
    [Finite ι] (A D : ι → Set G)
    (hA : ∀ j, IsCompact (A j)) (hD : ∀ j, IsCompact (D j)) (h : ∀ j, Disjoint (A j) (D j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ i, ∃ l : Finset G, 0 < rk (l.sup (F.x i)) ∧
      ∀ j, PairBound (F.x i) l.card (A j) (D j) ((1+ε) * rk (l.sup (F.x i))) := by
  classical
  obtain ⟨s, hs, hs'⟩ := F.exists_simultaneous A D hA hD h
  have hδ : 0 < ε / 2 := by positivity
  have hr : 1 < 1 + ε / 2 := lt_add_of_pos_right _ hδ
  obtain ⟨r, hr₁, hr₂⟩ := exists_between hr
  have hall := eventually_all.mpr (fun j => (hs' j).eventually hδ)
  obtain ⟨n, hn, hc, ho⟩ := ((eventually_gt_atTop 0).and ((hs r hr₁).and hall)).exists
  have hp := F.pos (s n)
  have hc' (l : Finset G) (hl : l.card ≤ 3 ^ n) :
      rk (l.sup (F.x (s n))) < (1 + ε/2) ^ n * F.p (s n) :=
    (hc _ hl).trans_lt (mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hr₂ (zero_le_one.trans hr₁.le) hn.ne') hp)
  obtain ⟨a⟩ := (inferInstance : Nonempty G)
  obtain ⟨l, hl, hm, ht⟩ := plateau hp.le hr ⟨{a}, by simp, by simp [F.rk_x]⟩ hc'
  refine ⟨s n, l, hp.trans_le hm, ?_⟩
  intro j u v hu hv hcard
  rw [← rk_sup_add_rk_inf, ← Finset.sup_union]
  refine (add_le_add (ht _ ((Finset.card_union_le ..).trans hcard))
    ((ho j u v hu hv (by omega) (by omega)).trans (mul_le_mul_of_nonneg_left hm hδ.le))).trans ?_
  rw [← add_mul, add_assoc, add_halves]

end Family
end OAI.CategoryTheory.Langlands.Witness
