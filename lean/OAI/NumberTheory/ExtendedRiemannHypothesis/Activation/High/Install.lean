module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Batch
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Cover

/-!
# Installing a schedule

Given output signals and a shape template (assigning a tent to each batch),
extend a sensor family by the sensors from the schedule. For each block
we append one new sensor per batch per signal.

This file also contains cost-normalization arithmetic: a bound for the cost of
adding a block, expressed using the block length and ratio of scale bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real

variable {n : ℕ} {R L : Type}
variable (shape : Batch → Tent) (z : Fin n → L → R)

/-- The new sensors for a block. -/
def fresh (block : Block) : Sensors R L where
  I := Fin block.length × Fin n
  tent i := shape (block.get i.1)
  z i := z i.2

/-- All sensors present after the given installation history.
Includes the initial family. -/
def install (S : Sensors R L) : Hist → Sensors R L
  | [] => S
  | block :: hist => install S hist ++ fresh shape z block

variable {S : Sensors R L}

/-- Any initial sensor remains installed. -/
lemma install_has_old (hist : Hist) {w : L → R} {t : Tent} (h : S.Has w t) :
    (install shape z S hist).Has w t := by
  induction hist with
  | nil => exact h
  | cons _ _ ih => exact ih.inl _

/-- Every batch gives an installed sensor for every output. -/
lemma install_has (S : Sensors R L) (j : Fin n) {b : Batch} {hist : Hist}
    (hb : b ∈ hist.flatten) :
    (install shape z S hist).Has (z j) (shape b) := by
  induction hist with
  | nil => simp at hb
  | cons block hist ih =>
    rw [install]
    rw [List.flatten_cons, List.mem_append] at hb
    rcases hb with hb | hb
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
      exact Sensors.Has.inr _ ⟨(i, j), rfl, rfl⟩
    · exact (ih hb).inl _

variable {r : Radius} {hist : Hist}

/-- Translate coverage of batches into coverage by sensors. -/
lemma Covers.install_covers {ell : ℕ} {v D : ℝ} (hc : Covers r hist ell)
    (hsmall : ∀ b, (shape b).Small D)
    (hcore : ∀ b, ∀ x ∈ b.core r, v * x ≤ (shape b).W x)
    (S : Sensors R L) (j : Fin n) :
    (install shape z S hist).CoversSmall (z j) ell v D := by
  filter_upwards [hc] with x hx
  obtain ⟨k, b, hb, hx⟩ := hx
  exact ⟨k, shape b, install_has shape z S j hb, hsmall b, hcore b _ hx⟩

variable {block : Block} {lo hi : ℝ}

private lemma sum_inv_left (r : Radius) (hlo : 0 < lo)
    (hb : ∀ b ∈ block, lo ≤ b.scale) :
    ∑ i : (fresh shape z block).I, 1 / (block.get i.1).left r ≤
      n * (block.length * (2 / lo)) := by
  have card : Fintype.card (fresh shape z block).I = block.length * n := by
    change Fintype.card (Fin block.length × Fin n) = _
    simp
  calc
    _ ≤ ∑ _i : (fresh shape z block).I, 2 / lo := by
      refine Finset.sum_le_sum fun i _ => (div_le_div_iff₀ (Batch.left_pos ..) hlo).mpr ?_
      have mem : block.get i.1 ∈ block := List.mem_iff_get.mpr ⟨_, rfl⟩
      linarith [(block.get i.1).half_scale_le_left r, hb _ mem]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul, Nat.cast_mul]
      ring

/-- Normalize the cost bound from a single application of the gain theorem.
The new-sensor part is scale invariant once the ratio of scales is fixed.
The old-budget part is multiplied by an upper bound on the new scales. -/
lemma normalize_bound (r : Radius) {before after U gain : ℝ} (hU : 0 ≤ U)
    (hg : 2 ≤ gain) (hn : 0 < n) (hlo : 0 < lo) (hhi : 0 < hi)
    (hb : ∀ b ∈ block, lo ≤ b.scale)
    (h : gain / 2 * (after - before) ≤ hi * (U + 4 * exp (-gain / 2) *
      ∑ i : (fresh shape z block).I, 1 / (block.get i.1).left r)) :
    after / n ≤ before / n + hi * (U / n) +
      8 * exp (-gain / 2) * block.length * (hi / lo) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rcases le_total after before with hab | hba
  · exact (div_le_div_of_nonneg_right hab hn'.le).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  rw [add_assoc, ← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hn']
  refine (le_mul_of_one_le_left (sub_nonneg.mpr hba)
    (show 1 ≤ gain / 2 by linarith)).trans (h.trans ?_)
  calc
    _ ≤ hi * (U + 4 * exp (-gain / 2) * (n * (block.length * (2 / lo)))) := by
      gcongr
      exact sum_inv_left shape z r hlo hb
    _ = _ := by field_simp; ring

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
