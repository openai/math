module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Codebook.Digits

/-!
# Robust jitter tables

TP AV. Choose the shifts used by the digit encoder
to give separation for all bit splits simultaneously after a small
discard. Exception bounds summable over levels.
We abstract the finite averaging lemma used here as `JitterKit`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Codebook

open Filter Finset Real

variable {I J : Type} [Fintype I] {w : I → ℝ} {δ : ℝ}

/-- Reliable outside weight fraction `δ`. -/
def Reliable (w : I → ℝ) (δ : ℝ) (P : I → Prop) : Prop :=
  ∃ bad : Finset I, ∑ i ∈ bad, w i ≤ δ * ∑ i, w i ∧ ∀ i, i ∉ bad → P i

namespace Reliable

variable {P P' : I → Prop} {δ' : ℝ}

lemma imp (h : Reliable w δ P) (p : ∀ i, P i → P' i) : Reliable w δ P' :=
  Exists.imp (fun _ hab => ⟨hab.1, fun i hi => p i (hab.2 i hi)⟩) h

lemma weaken (h : Reliable w δ P) (hw : ∀ i, 0 ≤ w i) (le : δ ≤ δ') : Reliable w δ' P := by
  obtain ⟨bad, b, p⟩ := h
  exact ⟨bad, b.trans (mul_le_mul_of_nonneg_right le (sum_nonneg fun _ _ => hw _)), p⟩

lemma inter (h : Reliable w δ P) (h' : Reliable w δ' P') (hw : ∀ i, 0 ≤ w i) :
    Reliable w (δ+δ') (fun i => P i ∧ P' i) := by
  classical
  obtain ⟨A, a, p⟩ := h
  obtain ⟨B, b, p'⟩ := h'
  refine ⟨A ∪ B, ?_, fun i hi => ?_⟩
  · rw [add_mul]
    apply le_trans _ (add_le_add a b)
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hw _)
  · rw [mem_union, not_or] at hi
    exact ⟨p i hi.1, p' i hi.2⟩

lemma batch (s : Finset J) (hw : ∀ i, 0 ≤ w i)
    {p : J → I → Prop} {d : J → ℝ} (h : ∀ j, Reliable w (d j) (p j)) :
    Reliable w (∑ j ∈ s, d j) (fun i => ∀ j ∈ s, p j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact ((h a).inter ih hw).imp fun _ hi => by simpa using hi

lemma good (h : Reliable w δ P) :
    ∃ s : Finset I, (1-δ) * (∑ i, w i) ≤ ∑ i ∈ s, w i ∧ ∀ i ∈ s, P i := by
  classical
  obtain ⟨bad, b, p⟩ := h
  exact ⟨badᶜ, by linarith [sum_add_sum_compl bad w], fun i hi => p i (mem_compl.mp hi)⟩

end Reliable

/-- Gap from integer boundaries with parameter `N`. -/
def Clear (N y : ℝ) : Prop :=
  ∀ m : ℤ, 1 / (4*N) ≤ |y - m|

/-- Finite averaging input. -/
def JitterKit (w : I → ℝ) : Prop :=
  ∀ (x : I → ℝ) (N : ℕ), 0 < N → ∃ o ∈ Set.Ico (0:ℝ) 1,
    Reliable w ((N:ℝ)⁻¹) (fun i => Clear N (x i + o))

/-- Get offset in `[1/4,1/2]` by applying ordinary jitter to
`4*x + 1` and losing a factor 4 in the gap. -/
lemma JitterKit.shift (kit : JitterKit w) (x : I → ℝ) (k : ℕ) :
    ∃ t ∈ Set.Icc ((1:ℝ)/4) (1/2),
      Reliable w ((2^k:ℝ)⁻¹) (fun i => ∀ m : ℤ, 1/(16*2^k) ≤ |x i + t - m|) := by
  obtain ⟨o, ⟨o₀, o₁⟩, ok⟩ := kit (fun i => 4*x i + 1) (2^k) (by positivity)
  push_cast at ok
  refine ⟨(1+o)/4, ⟨by linarith, by linarith⟩, ok.imp fun i hi m => ?_⟩
  have h := hi (4*m)
  push_cast at h
  rw [show 4*x i + 1 + o - 4*m = 4*(x i + (1+o)/4 - m) by ring,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)] at h
  rw [show (1:ℝ)/(16*2^k) = 1/(4*2^k)/4 by ring]
  linarith

private lemma tail_bound (D Q : ℕ) :
    ∑ q ∈ range Q, ((2:ℝ)^(D+q))⁻¹ ≤ 2*(2^D)⁻¹ := by
  simp only [pow_add, mul_inv_rev, ← sum_mul, ← inv_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
  linarith [show 0 ≤ (2:ℝ)⁻¹ ^ Q by positivity]

variable {n D : ℕ} {σ : ℝ}

/-- One offset sequence per coordinate. -/
theorem Grid.has_shift (g : Grid n σ) (hw : ∀ i, 0 ≤ w i) (kit : JitterKit w)
    (hD : D ≤ n) (A : I → ℝ)
    (wrap : Reliable w ((2^n:ℝ)⁻¹) (fun i => Clear (2^n) (A i))) :
    ∃ u : g.Shift, Reliable w (3*(2^D:ℝ)⁻¹) (fun i => Grid.Robust u D (A i)) := by
  choose t ht ok using fun q => kit.shift (fun i => A i / g.S q) (D+q)
  let u : g.Shift :=
    { t q := if q < g.Q then t q else 0
      coarse := by intro q h; simpa [h] using ht q
      fine := by simp }
  have many := (Reliable.batch (range g.Q) hw ok).inter wrap hw
  have loss : (∑ q ∈ range g.Q, ((2:ℝ)^(D+q))⁻¹) + ((2:ℝ)^n)⁻¹ ≤ 3*((2:ℝ)^D)⁻¹ := by
    have single : ((2:ℝ)^n)⁻¹ ≤ ((2:ℝ)^D)⁻¹ := by gcongr; norm_num
    linarith [tail_bound D g.Q]
  refine ⟨u, (many.weaken hw loss).imp fun i hi q hq m => ?_⟩
  rcases lt_or_eq_of_le hq with lt|rfl
  · simpa [u, lt] using hi.1 q (mem_range.mpr lt) m
  · rw [g.S_last, u.fine, Int.cast_one, div_one, add_zero]
    refine le_trans ?_ (hi.2 m)
    gcongr
    · norm_num
    · norm_num
    · exact g.many.trans (Nat.le_add_left ..)

/-- Separated bit decomposition at all coordinates. The table
must rebuild wherever inputs are small enough. -/
structure Table (n : ℕ) (σ C δ : ℝ) (w : I → ℝ) (y : J → I → ℝ) (off : J → ℝ) where
  good : Finset I
  keeps : (1-δ) * (∑ i, w i) ≤ ∑ i ∈ good, w i
  bit : ℕ → J → I → Bool
  z : ℕ → ℤ
  decay : ∀ p, |(z p : ℝ)| ≤ factor n * exp (- (p : ℝ)/100) / σ
  read : ∀ j i, σ * |y j i| ≤ 1/16 →
    ⌊factor n * y j i + off j⌋ =
      ∑ p ∈ range (40*n), (if bit p j i then z p else 0)
  gap : ∀ p j i i', i ∈ good → bit p j i ≠ bit p j i' →
    2 ≤ exp (C*(p+1:ℝ)) * σ * |y j i - y j i'|

/-- Universality over finite index sets (can vary with n).
Assumes a fresh jitter kit and given fine-scale jitter bounds. -/
def TableSupply (J : Type) (n : ℕ) (σ C δ : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (w : I → ℝ) (y : J → I → ℝ) (off : J → ℝ),
    (∀ i, 0 ≤ w i) → JitterKit w → (∀ j, off j ∈ Set.Ico 0 1) →
    (∀ j, Reliable w ((2^n:ℝ)⁻¹) (fun i => Clear (2^n) (factor n*y j i+off j))) →
    Nonempty (Table n σ C δ w y off)

theorem tables (J : Type) [Fintype J] (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 1 ≤ σ → ∀ᶠ n in atTop, TableSupply J n σ C δ := by
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt ((Fintype.card J : ℝ) * 3 / δ)
    (by norm_num : (1:ℝ) < 2)
  have loss : ∑ _j : J, 3*((2:ℝ)^D)⁻¹ ≤ δ := by
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀
      (by positivity), mul_comm δ]
    exact ((div_lt_iff₀ hδ).mp hD).le
  refine ⟨D+8, by positivity, fun σ hσ => ?_⟩
  filter_upwards [Grid.available hσ, eventually_ge_atTop D] with n hg hn
  obtain ⟨g⟩ := hg
  intro I _ w y off hw kit ho fine
  let A (j : J) (i : I) := factor n*y j i + off j
  choose u hu using fun j => g.has_shift hw kit hn (A j) (fine j)
  obtain ⟨good, keeps, ok⟩ := ((Reliable.batch univ hw hu).weaken hw loss).good
  exact ⟨{
    good := good
    keeps := keeps
    bit := fun p j i => Grid.bit (u j) (A j i) p
    z := g.weight
    decay := g.decay
    read := fun j _ small => Grid.reconstruct (u j) small (ho j)
    gap := fun _ j i _ hi ne => Grid.gap (u j) (ok i hi j (mem_univ j)) ne
  }⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Codebook
