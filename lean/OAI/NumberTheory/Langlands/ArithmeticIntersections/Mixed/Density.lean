module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# High-density sets in finite varying grids

For aggregating finite averages (`mixed:assembled`, `toric:assembly`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open scoped Topology
open Filter

/-- A property holds at high density if for every ε>0, eventually it holds
outside a fraction ≤ ε of the cells. Used when cell types are finite. -/
def Most {I : Type} (F : Filter I) {ι : I → Type}
    (P : ∀ i, ι i → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, ∃ s : Finset (ι i),
    (s.card : ℝ) ≤ ε * Nat.card (ι i) ∧ ∀ j, j ∉ s → P i j

namespace Most

variable {I : Type} {F : Filter I} {ι : I → Type}
  {P Q : ∀ i, ι i → Prop}

theorem all (h : ∀ᶠ i in F, ∀ j, P i j) : Most F P := by
  intro ε hε
  filter_upwards [h] with i hi
  exact ⟨∅, by simpa using mul_nonneg hε.le (Nat.cast_nonneg (Nat.card (ι i))),
    fun j _ => hi j⟩

theorem mono (h : Most F P) (h' : ∀ i j, P i j → Q i j) : Most F Q := by
  intro ε hε
  filter_upwards [h ε hε] with i hi
  obtain ⟨s, hs, hs'⟩ := hi
  exact ⟨s, hs, fun j hj => h' _ _ (hs' _ hj)⟩

theorem and (h : Most F P) (k : Most F Q) : Most F fun i j => P i j ∧ Q i j := by
  classical
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with i hi ki
  obtain ⟨s, hs, hs'⟩ := hi
  obtain ⟨t, ht, ht'⟩ := ki
  refine ⟨s ∪ t, ?_, fun j hj => ?_⟩
  · calc
      _ ≤ (s.card : ℝ) + t.card := by exact_mod_cast Finset.card_union_le s t
      _ ≤ _ := by linarith
  · rw [Finset.mem_union, not_or] at hj
    exact ⟨hs' _ hj.1, ht' _ hj.2⟩

theorem mp (h : Most F P) (k : Most F fun i j => P i j → Q i j) : Most F Q :=
  (h.and k).mono fun _ _ h => h.2 h.1

theorem perm (h : Most F P) (σ : ∀ i, Equiv.Perm (ι i)) :
    Most F fun i j => P i (σ i j) := by
  intro ε hε
  filter_upwards [h ε hε] with i hi
  obtain ⟨s, hs, hs'⟩ := hi
  refine ⟨s.map (σ i).symm.toEmbedding, by rwa [Finset.card_map], fun j hj => hs' _ ?_⟩
  exact fun h => hj (Finset.mem_map.mpr ⟨_, h, Equiv.symm_apply_apply _ _⟩)

end Most

/-- Mean of a real-valued quantity on finite cells. -/
def avgReal {ι : Type} (f : ι → ℝ) : ℝ :=
  (∑ᶠ i, f i) / Nat.card ι

namespace avgReal

open Finset

variable {ι : Type}

theorem eq_sum [Fintype ι] (f : ι → ℝ) :
    avgReal f = (∑ i, f i) / Nat.card ι := by
  rw [avgReal, finsum_eq_sum_of_fintype]

variable [Finite ι]

theorem add (f g : ι → ℝ) :
    avgReal (fun i => f i + g i) = avgReal f + avgReal g := by
  let := Fintype.ofFinite ι
  rw [eq_sum, eq_sum, eq_sum, sum_add_distrib, add_div]

theorem sub (f g : ι → ℝ) :
    avgReal (fun i => f i - g i) = avgReal f - avgReal g := by
  let := Fintype.ofFinite ι
  rw [eq_sum, eq_sum, eq_sum, sum_sub_distrib, sub_div]

theorem neg (f : ι → ℝ) :
    avgReal (fun i => -f i) = -avgReal f := by
  let := Fintype.ofFinite ι
  rw [eq_sum, eq_sum, sum_neg_distrib, neg_div]

theorem mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : avgReal f ≤ avgReal g := by
  let := Fintype.ofFinite ι
  rw [eq_sum, eq_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

variable [Nonempty ι]

theorem const (c : ℝ) : avgReal (fun _ : ι => c) = c := by
  let := Fintype.ofFinite ι
  rw [eq_sum, sum_const, card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

theorem le {f : ι → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : avgReal f ≤ c :=
  (mono (g := fun _ => c) h).trans_eq (const c)

theorem ge {f : ι → ℝ} {c : ℝ} (h : ∀ i, c ≤ f i) : c ≤ avgReal f :=
  (const (ι := ι) c).symm.trans_le (mono h)

theorem le_of_sparse {f : ι → ℝ} {M ε : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, f i ≤ M) (s : Finset ι) (hs : (s.card : ℝ) ≤ ε * Nat.card ι)
    (hs' : ∀ i, i ∉ s → f i ≤ 0) : avgReal f ≤ ε * M := by
  classical
  let := Fintype.ofFinite ι
  rw [eq_sum, div_le_iff₀ (Nat.cast_pos.mpr Nat.card_pos)]
  calc
    _ ≤ ∑ i, if i ∈ s then M else 0 := sum_le_sum fun i _ => by
      split
      · exact h i
      · exact hs' i ‹_›
    _ = (s.card : ℝ) * M := by simp
    _ ≤ ε * Nat.card ι * M := mul_le_mul_of_nonneg_right hs hM
    _ = _ := mul_right_comm ..

end avgReal

namespace Most

variable {I : Type} {F : Filter I} {ι : I → Type}
  [∀ i, Finite (ι i)] [∀ i, Nonempty (ι i)]
  {f : ∀ i, ι i → ℝ} {M c : ℝ}

theorem eventually_avg_lt (h : Most F fun i j => f i j ≤ c)
    (hb : ∀ᶠ i in F, ∀ j, f i j ≤ M) {t : ℝ} (ht : c < t) :
    ∀ᶠ i in F, avgReal (f i) < t := by
  let Δ := max (M - c) 1
  have hd : 0 < Δ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [h _ (div_pos (half_pos (sub_pos.mpr ht)) hd), hb] with i hi bi
  obtain ⟨s, hs, hs'⟩ := hi
  have u : ∀ j, f i j - c ≤ Δ := fun j =>
    (sub_le_sub_right (bi j) c).trans (le_max_left _ _)
  have le := avgReal.le_of_sparse (f := fun j => f i j - c) hd.le u s hs
    (fun j hj => sub_nonpos.mpr (hs' _ hj))
  rw [avgReal.sub _ (fun _ => c), avgReal.const, div_mul_cancel₀ _ hd.ne'] at le
  linarith

theorem eventually_lt_avg (h : Most F fun i j => c ≤ f i j)
    (hb : ∀ᶠ i in F, ∀ j, M ≤ f i j) {t : ℝ} (ht : t < c) :
    ∀ᶠ i in F, t < avgReal (f i) := by
  have : Most F fun i j => -f i j ≤ -c :=
    h.mono fun _ _ => neg_le_neg
  simpa only [avgReal.neg, neg_lt_neg_iff] using
    this.eventually_avg_lt (hb.mono fun _ h j => neg_le_neg (h j)) (neg_lt_neg ht)

theorem tendsto_avg {L : ℝ} (h : Most F fun i j => f i j = c)
    (hl : ∀ᶠ i in F, ∀ j, L ≤ f i j) (hb : ∀ᶠ i in F, ∀ j, f i j ≤ M) :
    Tendsto (fun i => avgReal (f i)) F (𝓝 c) := by
  have h₁ : Most F fun i j => f i j ≤ c := h.mono fun _ _ h => h.le
  have h₂ : Most F fun i j => c ≤ f i j := h.mono fun _ _ h => h.ge
  exact tendsto_order.mpr ⟨fun _ => h₂.eventually_lt_avg hl, fun _ => h₁.eventually_avg_lt hb⟩

variable [F.NeBot] {a : ℝ}

theorem limit_le (h : Most F fun i j => f i j ≤ c)
    (hb : ∀ᶠ i in F, ∀ j, f i j ≤ M) (ha : Tendsto (fun i => avgReal (f i)) F (𝓝 a)) :
    a ≤ c := by
  by_contra! hh
  obtain ⟨_, hu, hv⟩ := exists_between hh
  obtain ⟨_, h, k⟩ := ((h.eventually_avg_lt hb hu).and ((tendsto_order.mp ha).1 _ hv)).exists
  exact h.not_gt k

theorem le_limit (h : Most F fun i j => c ≤ f i j)
    (hb : ∀ᶠ i in F, ∀ j, M ≤ f i j) (ha : Tendsto (fun i => avgReal (f i)) F (𝓝 a)) :
    c ≤ a := by
  by_contra! hh
  obtain ⟨_, hu, hv⟩ := exists_between hh
  obtain ⟨_, h, k⟩ := ((h.eventually_lt_avg hb hv).and ((tendsto_order.mp ha).2 _ hu)).exists
  exact h.not_gt k

end Most

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
