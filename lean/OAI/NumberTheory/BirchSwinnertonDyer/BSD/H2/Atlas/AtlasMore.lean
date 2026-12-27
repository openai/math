module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Atlas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import Mathlib.Basic.ENNReal.BigOperators

/-! # Consequences of the predicate atlas inequalities -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Atlas
open _root_.CategoryTheory CategoryTheory Limits
open SharedCat
open scoped ENNReal

variable {L : Type*} [Category* L] [Preadditive L]
  {V : Type*} {wt : V → ℝ} (M : Atlas L wt)
  {A B : L}

theorem ht_pair (f : A ⟶ B) (x : M.gen.Cut A) (y : M.gen.Cut B) :
    M.ht (x ⊓ M.gen.pull f y) + M.ht (M.gen.push f x ⊔ y) ≤ M.ht x + M.ht y := by
  simpa using M.excess f x y ∅ (fun _ ↦ 0) (fun _ ↦ le_rfl)

theorem ht_submod (x y : M.gen.Cut A) :
    M.ht (x ⊓ y) + M.ht (x ⊔ y) ≤ M.ht x + M.ht y := by
  simpa [Cabinet.pull, Cabinet.push] using M.ht_pair (𝟙 A) x y


theorem ht_push_le (f : A ⟶ B) (x : M.gen.Cut A) :
    M.ht (M.gen.push f x) ≤ M.ht x := by
  have h := M.ht_pair f x ⊥
  rw [sup_bot_eq, M.ht_bot, add_zero] at h
  exact le_trans le_add_self h

theorem ht_pull_le (f : A ⟶ B) (y : M.gen.Cut B) :
    M.ht (M.gen.pull f y) ≤ M.ht y := by
  have h := M.ht_pair f ⊤ y
  rw [top_inf_eq, M.ht_top, zero_add] at h
  exact le_trans le_self_add h

theorem ht_inf_ne_top {x y : M.gen.Cut A} (hx : M.ht x ≠ ∞) (hy : M.ht y ≠ ∞) :
    M.ht (x ⊓ y) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hx,hy⟩)
    (le_trans le_self_add (M.ht_submod x y))

theorem ht_sup_ne_top {x y : M.gen.Cut A} (hx : M.ht x ≠ ∞) (hy : M.ht y ≠ ∞) :
    M.ht (x ⊔ y) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hx,hy⟩)
    (le_trans le_add_self (M.ht_submod x y))


variable (v : V) {t : ℝ}

theorem red_le_pull (ht : 0 ≤ t) (f : A ⟶ B) (y : M.gen.Cut B) :
    M.red v t (M.gen.pull f y) ≤ (M.loc v t).pull f (M.red v t y) :=
  M.red_pull v ht f le_rfl

theorem push_le_red (ht : 0 ≤ t) (f : A ⟶ B) (x : M.gen.Cut A) :
    (M.loc v t).push f (M.red v t x) ≤ M.red v t (M.gen.push f x) :=
  Subobject.push_le_iff_le_pull.mpr (M.red_pull v ht f (Subobject.push_le_iff_le_pull.mp le_rfl))

theorem red_mono (ht : 0 ≤ t) : Monotone (M.red v t (A := A)) := by
  intro x y h
  simpa [Cabinet.pull] using
    M.red_pull v ht (𝟙 A) (x := x) (y := y) (by simpa [Cabinet.pull] using h)

theorem red_bot (ht : 0 ≤ t) : M.red v t (⊥ : M.gen.Cut A) = ⊥ := by
  rw [← size_eq_zero, M.size_red v ht, size_bot, mul_zero]

theorem len_loc (ht : 0 ≤ t) (A : L) :
    len ((M.loc v t).inc.obj A) = t * len (M.gen.inc.obj A) := by
  simpa [M.red_top v ht, size_top] using M.size_red v ht (⊤ : M.gen.Cut A)


theorem red_le_inf (ht : 0 ≤ t) (x y : M.gen.Cut A) :
    M.red v t (x ⊓ y) ≤ M.red v t x ⊓ M.red v t y :=
  le_inf (M.red_mono v ht inf_le_left) (M.red_mono v ht inf_le_right)

theorem sup_le_red (ht : 0 ≤ t) (x y : M.gen.Cut A) :
    M.red v t x ⊔ M.red v t y ≤ M.red v t (x ⊔ y) :=
  sup_le (M.red_mono v ht le_sup_left) (M.red_mono v ht le_sup_right)

theorem dirDist_red (ht : 0 ≤ t) (x y : M.gen.Cut A) :
    dirDist (M.red v t x) (M.red v t y) ≤ t * dirDist x y := by
  unfold dirDist
  rw [mul_sub, ← M.size_red v ht, ← M.size_red v ht]
  gcongr
  exact size_mono (M.red_le_inf v ht x y)

theorem dist_red (ht : 0 ≤ t) (x y : M.gen.Cut A) :
    dist (M.red v t x) (M.red v t y) ≤ t * dist x y := by
  rw [dist_eq_dirDist_add, dist_eq_dirDist_add, mul_add]
  exact add_le_add (M.dirDist_red v ht ..) (M.dirDist_red v ht ..)

/-- Excess in lengths, nonnegative. -/
def loss (t : ℝ) (f : A ⟶ B) (x : M.gen.Cut A) (y : M.gen.Cut B) : ℝ :=
  size (M.red v t x ⊓ (M.loc v t).pull f (M.red v t y)) -
    t * size (x ⊓ M.gen.pull f y)

theorem red_inf_pull_le (ht : 0 ≤ t) (f : A ⟶ B) (x : M.gen.Cut A) (y : M.gen.Cut B) :
    M.red v t (x ⊓ M.gen.pull f y) ≤ M.red v t x ⊓ (M.loc v t).pull f (M.red v t y) :=
  le_inf (M.red_mono v ht inf_le_left) (M.red_pull v ht f inf_le_right)

theorem loss_nonneg (ht : 0 ≤ t) (f : A ⟶ B) (x : M.gen.Cut A) (y : M.gen.Cut B) :
    0 ≤ M.loss v t f x y := by
  rw [loss, ← M.size_red v ht]
  exact sub_nonneg.mpr (size_mono (M.red_inf_pull_le v ht ..))

theorem excess_real (f : A ⟶ B) {x : M.gen.Cut A} {y : M.gen.Cut B}
    (hx : M.ht x ≠ ∞) (hy : M.ht y ≠ ∞)
    (S : Finset V) (t : V → ℝ) (h : ∀ v, 0 ≤ t v) :
    (M.ht (x ⊓ M.gen.pull f y)).toReal + (M.ht (M.gen.push f x ⊔ y)).toReal +
      ∑ v ∈ S, wt v * M.loss v (t v) f x y ≤ (M.ht x).toReal + (M.ht y).toReal := by
  let g v := wt v * M.loss v (t v) f x y
  have hnn v : 0 ≤ g v := mul_nonneg (M.wt_nonneg v) (M.loss_nonneg v (h v) ..)
  have hex := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx, hy⟩) (M.excess f x y S t h)
  have hne := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hx,hy⟩) (M.ht_pair f x y)
  obtain ⟨hne₁,hne₂⟩ := ENNReal.add_ne_top.mp hne
  change (_ + ∑ v ∈ S, ENNReal.ofReal (g v)).toReal ≤ _ at hex
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => hnn v),
    ENNReal.toReal_add hne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun v _ => hnn v),
    ENNReal.toReal_add hne₁ hne₂,
    ENNReal.toReal_add hx hy] at hex
  exact hex

theorem loss_bound (ht : 0 ≤ t) (f : A ⟶ B) {x : M.gen.Cut A} {y : M.gen.Cut B}
    (hx : M.ht x ≠ ∞) (hy : M.ht y ≠ ∞) :
    wt v * M.loss v t f x y ≤ (M.ht x).toReal + (M.ht y).toReal := by
  have h := M.excess_real f hx hy {v} (fun _ => t) (fun _ => ht)
  rw [Finset.sum_singleton] at h
  exact le_trans (le_add_of_nonneg_left (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) h

/-- A positive-weight place detects carries of finite-height subobjects. -/
theorem le_pull_of_red (hv : 0 < wt v) (f : A ⟶ B) {x : M.gen.Cut A} {y : M.gen.Cut B}
    (hx : M.ht x ≠ ∞) (hy : M.ht y ≠ ∞)
    (h : ∀ t > 0, M.red v t x ≤ (M.loc v t).pull f (M.red v t y)) :
    x ≤ M.gen.pull f y := by
  by_contra hn
  have hs : size (x ⊓ M.gen.pull f y) < size x :=
    size_strictMono (lt_of_le_of_ne inf_le_left (fun e => hn (inf_eq_left.mp e)))
  let d := wt v * (size x - size (x ⊓ M.gen.pull f y))
  have hd : 0 < d := mul_pos hv (sub_pos.mpr hs)
  obtain ⟨t, ht⟩ := exists_gt (max 0 (((M.ht x).toReal + (M.ht y).toReal) / d))
  obtain ⟨ht, ht'⟩ := max_lt_iff.mp ht
  apply not_le.mpr ((div_lt_iff₀ hd).mp ht')
  have hl := M.loss_bound v ht.le f hx hy
  rw [loss, inf_eq_left.mpr (h t ht), M.size_red v ht.le, ← mul_sub, mul_left_comm] at hl
  exact hl

theorem le_pull_iff_red (hv : 0 < wt v) (f : A ⟶ B) {x : M.gen.Cut A} {y : M.gen.Cut B}
    (hx : M.ht x ≠ ∞) (hy : M.ht y ≠ ∞) :
    x ≤ M.gen.pull f y ↔ ∀ t > 0, M.red v t x ≤ (M.loc v t).pull f (M.red v t y) :=
  ⟨fun h _ ht => M.red_pull v ht.le f h, M.le_pull_of_red v hv f hx hy⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Atlas
