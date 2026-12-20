module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Rate
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Alignment
import OAI.NumberTheory.HeckeWeil.Money

/-!
The *density* of a history is expected rent increment on its window divided
by window rank. We show this is inherited by children, on (monotone weighted)
average, key for recovering the credit-weighted rent.

* The blocks nearly fill the window. So their total rent nearly covers
the whole density.
* Thus average block marginal price is high. Greedy choice implies
high marginal rate too for **any prefix**, even upon shifting the block
by one.
* Exchangeability gives high expected marginal rent through the actual
chosen block; lower bound rent at the central endpoints.
* Conclude via differencing and summation by parts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search
open OAI.NumberTheory.HeckeWeil.AR
open scoped BigOperators

variable {g n k : ℕ}

lemma telescope_sum (k : ℕ) (G : ℕ → ℝ) :
    ∑ a : Fin k, (G (a.val+1) - G a) = G k - G 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun a => G (a+1) - G a), Finset.sum_range_sub]

lemma mul_η (k : ℕ) (f : Fin k → ℝ) :
    (∑ a, f a) * η k = 𝔼 a, f a := by
  rw [η, mul_one_div, Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin]

lemma telescope (k : ℕ) (G : ℕ → ℝ) :
    𝔼 a : Fin k, (G (a.val+1) - G a) = (G k - G 0) * η k := by
  rw [← mul_η, telescope_sum]

structure Weight {ι : Type*} [Preorder ι] (f : ι → ℝ) : Prop where
  bound (i) : f i ∈ Set.Icc 0 1
  anti : Antitone f

/-- If a potential G is bounded below by a linear ramp of slope r and
starts low, the derivatives of G are large in decreasing weighted average. -/
lemma Weight.ramp {f : Fin k → ℝ} (w : Weight f) (G : ℕ → ℝ)
    {r C D : ℝ} (lo : ∀ t : ℕ, t ≤ k → t * r - C ≤ G t)
    (start : G 0 ≤ D) :
    (𝔼 a, f a) * r - (D+C)*η k ≤
      𝔼 a, f a * (G (a.val+1) - G a) := by
  let P (t : ℕ) := G t - (t*r - C)
  let W (t) := if h : t < k then f ⟨t,h⟩ else 0
  have pos {t} (le : t ≤ k) : 0 ≤ P t := sub_nonneg.mpr (lo _ le)
  rw [sub_le_comm, Finset.expect_mul, ← Finset.expect_sub_distrib]
  calc
    _ ≤ 𝔼 a : Fin k, (W a * P a - W (a.val+1) * P (a.val+1)) := by
      apply Finset.expect_le_expect; intro a _
      have dec : W (a.val+1) ≤ f a := by
        unfold W; split
        · exact w.anti (Nat.le_succ a.val)
        · exact (w.bound a).1
      refine le_trans ?_ (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right dec (pos a.isLt)))
      simp only [W, P, dite_eq_left a.isLt, Fin.eta, Nat.cast_add, Nat.cast_one]
      exact le_of_eq (by ring)
    _ = W 0 * P 0 * η k := by
      have h := telescope k (fun t => -(W t * P t))
      simpa only [neg_sub_neg, show W k = 0 by simp [W], zero_mul, sub_zero] using h
    _ ≤ _ := by
      have le : W 0 ≤ 1 := by unfold W; split; exact (w.bound _).2; exact zero_le_one
      apply mul_le_mul_of_nonneg_right _ (by unfold η; positivity)
      refine (mul_le_of_le_one_left (pos k.zero_le) le).trans ?_
      simpa [P]

@[money_unfold] def bandwidth (k : ℕ) : ℝ := 2 * Real.log k

lemma Fine.bandwidth (h : Fine g k) : 1 ≤ bandwidth k := by money only [h.big]

namespace Layout

variable {l : ℕ} {L : Type 1} [RankLat L] (p : Layout g n k L) (c : L → ℝ)

structure Rich (p : Layout g n k L) (c : L → ℝ) : Prop extends Valid p where
  rent : Rent c (bandwidth k)
  greedy : p.Greedy c

def density (x : Hist k l) : ℝ :=
  (𝔼 d : Draw g n k, (p.win d.frame x).step.diff c) / p.ρ l

/-- Expected rent from the baseline to the tick, divided by one child rank. -/
def gain (i : Axis g) (x : Hist k i.val) (t : ℕ) : ℝ :=
  (𝔼 d : Draw g n k, (c (p.tip d.frame i x t) - c (p.baseline d.frame i x))) /
    p.ρ (i.val+1)

namespace Rich

variable {p c} (h : p.Rich c)
include h

lemma density_mul (x : Hist k l) :
    p.density c x * p.ρ l = 𝔼 d : Draw g n k, (p.win d.frame x).step.diff c :=
  div_mul_cancel₀ _ (h.ρ_pos l).ne'

lemma density_root (x : Hist k 0) :
    p.density c x = Step.full.diff c := by
  have := h.draw_exists
  simp only [density, p.win_zero, Window.root_step, p.ρ_zero, div_one, Fintype.expect_const]

local notation "W" => bandwidth k

lemma density_nonneg (x : Hist k l) : 0 ≤ p.density c x :=
  div_nonneg (Finset.expect_nonneg fun _ _ => h.rent.diff_nonneg (Window.valid _)) (h.ρ_pos _).le

lemma root_mem : Step.full.diff c ∈ Set.Icc 0 W := by
  refine ⟨h.rent.diff_nonneg (show Step.full.Valid from bot_le), ?_⟩
  have := h.rent.cap (show Step.full.Valid from bot_le)
  rwa [Step.full_rank, h.one, mul_one] at this

variable (i : Axis g) (x : Hist k i.val)

/-- Total rent in a window is nearly covered by that of the full pile. -/
lemma full_pile (d : Draw g n k) :
    (p.win d.frame x).step.diff c ≤
      c (p.pileB i x k d.frame) - c (p.pileB i x 0 d.frame) + 2*η k*W*p.ρ i.val := by
  unfold pileB
  rw [through_zero, through_all, p.pile_empty]
  let rem : Step L := ⟨p.pile d.frame i x Finset.univ,(p.win d.frame x).roof⟩
  have bound : rem.rank ≤ p.ρ i.val * (2*η k) := by
    have full := ((h.drawn d).node i x).rank
    have filled := (h.drawn d).pile_rank i x Finset.univ
    simp only [rem, Step.rank, Step.diff, Window.step] at full ⊢
    linear_combination full - filled +
      (mul_le_mul_of_nonneg_left (h.tokens_lo i x) (h.ρ_pos _).le)
  have cap := (h.rent.cap (show rem.Valid from p.pile_roof ..)).trans
    (mul_le_mul_of_nonneg_left bound h.rent.nonneg)
  simp only [rem, Step.diff, Window.step] at cap ⊢
  linear_combination cap

lemma price_covers :
    p.density c x ≤ (𝔼 b, p.price c i x b) + 2*η k*W := by
  have := h.draw_exists
  apply le_of_mul_le_mul_right _ (h.ρ_pos i.val)
  rw [h.density_mul, add_mul]
  refine (Finset.expect_le_expect (fun d _ => h.full_pile i x d)).trans ?_
  rw [Finset.expect_add_distrib, Fintype.expect_const, Finset.expect_sub_distrib]
  refine add_le_add ?_ le_rfl
  change p.balance c i x k - p.balance c i x 0 ≤ _
  rw [← telescope_sum]
  refine (Finset.sum_le_sum fun b _ => h.block_pays i x h.rent b).trans_eq ?_
  rw [← Finset.sum_mul, ← mul_η]
  ring

lemma through_rate (z) {t} (le : t ≤ k) :
    p.density c x - 4*η k*W ≤
      𝔼 b : Fin k, p.rate c i x (b.val+1) ((p.rule i).pre z t) := by
  have := h.block_exists
  let R (a) := p.rate c i x a ((p.rule i).pre z t)
  have mem (a) : R a ∈ Set.Icc 0 W :=
    (h.rate_spec i x h.rent a ((h.ready i).pre_ok z le)).1
  have greedy : (𝔼 b, p.price c i x b) ≤ (𝔼 b : Fin k, R b) + η k * W := by
    refine (Finset.expect_le_expect (fun b _ => h.greedy i x b z t le)).trans ?_
    rw [Finset.expect_add_distrib, Fintype.expect_const]
    exact add_le_add le_rfl (le_mul_of_one_le_right h.ηpos.le h.bandwidth)
  change _ ≤ 𝔼 b : Fin k, R (b.val+1)
  have step := telescope k R
  rw [Finset.expect_sub_distrib] at step
  linear_combination h.price_covers i x + greedy - step +
    (mul_le_mul_of_nonneg_right (sub_le_sub (mem 0).2 (mem k).1) h.ηpos.le)

/-! ### Rent through a central prefix -/

lemma through_tip (d : Draw g n k) (t) :
    p.actualAsk c i x t d ≤ c (p.tip d.frame i x t) - c (p.baseline d.frame i x) := by
  rw [actualAsk, ask, onMargin, Atlas.onLabel_lab, tip]
  exact sub_le_sub (h.rent.mono (sup_le_sup le_rfl
    ((p.win d.frame x).view_mono (p.edge_dock d.frame i t)))) le_rfl

lemma gain_through {t} (le : t ≤ k) :
    (p.density c x - 4*η k*W) * (t+1:ℝ) ≤ p.gain c i x t := by
  have := h.bin_exists
  apply (le_div_iff₀ (h.ρ_pos _)).mpr
  refine le_trans ?_ (Finset.expect_le_expect fun d _ => h.through_tip i x d t)
  rw [p.resample c i x h.toEnv]
  apply Finset.le_expect Finset.univ_nonempty
  intro z _
  have ok := (h.ready i).pre_ok z le
  refine le_trans ?_ (Finset.expect_congr rfl (fun b _ =>
    (h.rate_spec i x h.rent _ ok).2)).ge
  rw [← Finset.expect_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.through_rate i x z le)
    (mul_nonneg (h.ρ_pos _).le ok.nonneg))
  rw [p.ρ_next, (h.ready i).pre_amount, show (p.rule i).V = v n p.j i from rfl]
  exact le_of_eq (by ring)

lemma gain_lower (t : ℕ) (le : t ≤ k) :
    t * p.density c x - 8*W ≤ p.gain c i x t := by
  refine le_trans ?_ (h.gain_through i x le)
  have bound : 4*η k*W*(t+1:ℝ) ≤ 8*W := by money only [le, h.big]
  linear_combination h.density_nonneg x + bound

lemma gain_zero : p.gain c i x 0 ≤ 4*W := by
  have := h.draw_exists
  apply (div_le_iff₀ (h.ρ_pos _)).mpr
  apply Finset.expect_le Finset.univ_nonempty
  intro d _
  refine (sub_le_sub (h.rent.mono (sup_le_sup le_rfl
    ((p.win d.frame x).view_mono (h.dock_apron d.frame i)))) le_rfl).trans ?_
  refine (h.rent.marginal_cap (p.base_pile ..) (Window.le_view ..)).trans ?_
  rw [((h.drawn d).node i x).view_len (d.frame.agrees_lab _) (h.ready i).apron_ok,
    p.ρ_next]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (h.ready i).apron_amount (h.ρ_pos _).le) h.rent.nonneg).trans_eq ?_
  change W * (p.ρ i.val * (4 * (η k * v n p.j i))) = _
  ring

lemma gain_step (a : Fin k) :
    p.gain c i x (a.val+1) - p.gain c i x a = p.density c (x.push a) := by
  rw [gain, gain, density, ← sub_div, ← Finset.expect_sub_distrib]
  congr 1
  refine Finset.expect_congr rfl (fun d _ => ?_)
  rw [sub_sub_sub_cancel_right, ← (h.drawn d).roof_next, ← p.base_next]
  rfl

lemma children {f : Fin k → ℝ} (w : Weight f) :
    (𝔼 a, f a) * p.density c x - 12*W*η k ≤ 𝔼 a, f a * p.density c (x.push a) := by
  have b := w.ramp _ (h.gain_lower i x) (h.gain_zero i x)
  simpa only [h.gain_step i x, show 4*W + 8*W = 12*W by ring] using b

end Rich
end Layout

/-! ### Iterating the density estimate -/

variable {l : ℕ}

lemma expect_push (f : Hist k (l+1) → ℝ) :
    𝔼 y, f y = 𝔼 x : Hist k l, 𝔼 a, f (x.push a) := by
  symm
  rw [Finset.expect_comm, ← expect_prod (fun p : Fin k × Hist k l => f (p.2.push p.1))]
  exact Fintype.expect_equiv (Fin.snocEquiv (fun _ => Fin k)) _ _ (fun _ => rfl)

lemma Hist.push_le {x y : Hist k l} (h : x ≤ y) {a b} (le : a ≤ b) :
    x.push a ≤ y.push b := by
  intro j
  cases j using Fin.lastCases with
  | last => simpa only [push, Fin.snoc_last]
  | cast j => simpa only [push, Fin.snoc_castSucc] using h j

namespace Weight

variable {f : Hist k (l+1) → ℝ} (w : Weight f)
include w

lemma push (x : Hist k l) : Weight (fun a => f (x.push a)) :=
  ⟨fun _ => w.bound _, fun _ _ le => w.anti (Hist.push_le le_rfl le)⟩

lemma pop [Nonempty (Fin k)] : Weight (fun x : Hist k l => 𝔼 a, f (x.push a)) :=
  ⟨fun _ => ⟨Finset.expect_nonneg fun _ _ => (w.bound _).1,
    Finset.expect_le Finset.univ_nonempty fun _ _ => (w.bound _).2⟩,
    fun _ _ le => Finset.expect_le_expect fun _ _ => w.anti (Hist.push_le le le_rfl)⟩

end Weight

namespace Layout.Rich

variable {L : Type 1} [RankLat L] {p : Layout g n k L} {c : L → ℝ} (h : p.Rich c)
include h

theorem weighted (le : l ≤ g+1) {f : Hist k l → ℝ} (w : Weight f) :
    (𝔼 x, f x) * Step.full.diff c - l*(12*bandwidth k*η k) ≤ 𝔼 x, f x * p.density c x := by
  induction l with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero, h.density_root, Finset.expect_mul, le_refl]
  | succ l ih =>
    have := h.block_exists
    rw [expect_push, expect_push (fun x => f x * _), Nat.cast_succ,
      add_mul, one_mul, ← sub_sub]
    refine (sub_le_sub (ih (Nat.le_of_succ_le le) w.pop) le_rfl).trans ?_
    have b := Finset.expect_le_expect (fun x (_ : x ∈ Finset.univ) =>
      h.children ⟨l,le⟩ x (w.push x))
    rwa [Finset.expect_sub_distrib, Fintype.expect_const] at b

end Layout.Rich

/-! ### Yield -/

lemma credit_weight : Weight (fun x : Hist k (g+1) => credit g x) := by
  refine ⟨credit_mem g, ?_⟩
  intro x y le
  refine max_le_max (sub_le_sub le_rfl (Finset.sum_le_sum fun i _ => ?_)) le_rfl
  exact div_le_div_of_nonneg_right (add_le_add (Nat.cast_le.mpr (le i)) le_rfl)
    (Nat.cast_nonneg _)

namespace Layout.Rich

variable {L : Type 1} [RankLat L] {p : Layout g n k L} {c : L → ℝ} (h : p.Rich c)
include h

lemma yield_density :
    p.book.yield p.j c = (g+2).factorial * (𝔼 x : Hist k (g+1), credit g x * p.density c x) := by
  unfold Book.yield tax
  rw [← Finset.expect_div, Finset.expect_sum_comm]
  apply (div_eq_iff (mass_pos h.pos p.j).ne').mpr
  calc
    _ = (∑ x : Hist k (g+1), credit g x * p.density c x) * p.ρ (g+1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.mul_expect, mul_assoc, h.density_mul]
      rfl
    _ = _ := by
      rw [p.ρ_all, p.volume_eq, η, one_div, inv_pow, Finset.expect_eq_sum_div_card,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      ring

theorem high_yield : Step.full.diff c - δ k 0.1 ≤ p.book.yield p.j c := by
  rw [h.yield_density]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.weighted le_rfl credit_weight) (by positivity))
  rw [mul_sub, ← mul_assoc]
  refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_right h.credit_full h.root_mem.1) le_rfl)
  rw [sub_mul, one_mul, sub_sub]
  refine sub_le_sub le_rfl ?_
  money only [h.big, h.axes, h.fact, h.root_mem.2]

end Layout.Rich
end OAI.NumberTheory.BSD.RADCOM.Find.Search
