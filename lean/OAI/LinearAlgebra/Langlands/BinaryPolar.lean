module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Binary polarization

An alternative for some of the repeated-cylinder arguments
(Paper 2, `orbital-separation`, `seeds`, `clarity`).
Instead of building/sorting n-fold cylinder products, only take two copies at once.
-/

@[expose] public section

namespace OAI.LinearAlgebra.Langlands

/-- A family of tests. A test has a success parameter `p` in the unit interval and a cost
`r`. Testing twice and taking And/Or gives two new tests with predictable success parameters.
The *average* cost should not increase under this operation. -/
structure BinaryPolar (P : ℝ → ℝ → Prop) : Prop where
  nonneg : ∀ {p r}, P p r → 0 ≤ p
  le_one : ∀ {p r}, P p r → p ≤ 1
  step : ∀ {p r}, P p r → ∃ a b, P (p*p) a ∧ P (p+p-p*p) b ∧ a+b ≤ r+r

namespace BinaryPolar

variable {P : ℝ → ℝ → Prop} (hp : BinaryPolar P) {p₀ r₀ : ℝ}

include hp

/-- The cost-per-success can't become worse near the success end, as long as
it is bounded below. -/
lemma approach {k M : ℝ} (bound : ∀ {p r}, P p r → -r ≤ M * p)
    (h₀ : P p₀ r₀) (h : r₀ < k * p₀) {ε : ℝ} (he : 0 < ε) :
    ∃ p r, P p r ∧ 1 - ε < p ∧ r < k * p := by
  let η := (k * p₀ - r₀) / 2
  have hη : 0 < η := half_pos (sub_pos.mpr h)
  -- add small strict polarization preference
  let score (p r : ℝ) := k * p - r - η * (p * (1 - p))
  have slot : η < score p₀ r₀ := by
    have hp1 : p₀ * (1 - p₀) < 1 := by nlinarith [sq_nonneg (p₀ - 1/2)]
    have ha := mul_lt_mul_of_pos_left hp1 hη
    unfold score
    linarith only [ha, show 2*η = k*p₀-r₀ by dsimp [η]; ring]
  have le {p r} (hpr : P p r) : score p r ≤ k * p - r :=
    sub_le_self _ (mul_nonneg hη.le
      (mul_nonneg (hp.nonneg hpr) (sub_nonneg.mpr (hp.le_one hpr))))

  let B := max 1 (k + M)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have bnd {p r} (hpr : P p r) : score p r ≤ p * B :=
    calc
      _ ≤ k * p - r := le hpr
      _ ≤ p * (k + M) := by linarith only [bound hpr]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right ..) (hp.nonneg hpr)
  let s : Set ℝ := {y | ∃ p r, P p r ∧ score p r = y}
  have bs : BddAbove s := by
    refine ⟨B, ?_⟩
    rintro _ ⟨p,r,hpr,rfl⟩
    exact (bnd hpr).trans (mul_le_of_le_one_left hB.le (hp.le_one hpr))
  have top {p r} (hpr : P p r) : score p r ≤ sSup s := le_csSup bs ⟨_,_,hpr,rfl⟩
  have ne : s.Nonempty := ⟨_,_,_,h₀,rfl⟩
  -- near the supremum by less than expected polarization gain
  let δ := η * (η / B * ε)^2
  have hδ : 0 < δ := by unfold δ; positivity
  have lt : max η (sSup s - δ) < sSup s :=
    max_lt (slot.trans_le (top h₀)) (sub_lt_self _ hδ)
  obtain ⟨_,⟨p,r,hpr,rfl⟩,near⟩ := exists_lt_of_lt_csSup ne lt
  obtain ⟨gt,gap⟩ := max_lt_iff.mp near
  refine ⟨p,r,hpr,?_, sub_pos.mp (hη.trans (gt.trans_le (le hpr)))⟩
  have hi : η / B < p := (div_lt_iff₀ hB).mpr (gt.trans_le (bnd hpr))

  by_contra! plo
  have gain : δ ≤ η * (p * (1 - p))^2 := by
    apply mul_le_mul_of_nonneg_left _ hη.le
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul hi.le (by linarith only [plo]) he.le (hp.nonneg hpr)) _
  obtain ⟨a,b,ha,hb,ab⟩ := hp.step hpr
  have eq :
      score (p*p) a + score (p+p-p*p) b =
      2 * score p r + (r+r-a-b) + 2 * (η * (p * (1 - p))^2) := by
    unfold score
    ring
  linarith only [eq, top ha, top hb, ab, gap, gain]

/-- Cost bounded below by two lines through respective endpoints forces nonnegativity. -/
lemma cost_nonneg {M N : ℝ}
    (hM : ∀ {p r}, P p r → -r ≤ M * p)
    (hN : ∀ {p r}, P p r → -r ≤ N * (1 - p)) (h : P p₀ r₀) :
    0 ≤ r₀ := by
  by_contra! hn
  let k := r₀ / 2
  have hk : k < 0 := div_neg_of_neg_of_pos hn (by positivity)
  have hr : r₀ < k * p₀ := calc
    r₀ < k := by dsimp [k]; linarith
    _ = k * 1 := (mul_one k).symm
    _ ≤ _ := mul_le_mul_of_nonpos_left (hp.le_one h) hk.le
  let b := max 1 (N-k)
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  obtain ⟨p,r,hpr,hp',hr'⟩ := hp.approach hM h hr (div_pos (neg_pos.mpr hk) hb)
  have bad : -k < -k := calc
    -k < (1 - p) * (N - k) := by linarith only [hr', hN hpr]
    _ ≤ (1 - p) * b :=
      mul_le_mul_of_nonneg_left (le_max_right ..) (sub_nonneg.mpr (hp.le_one hpr))
    _ < -k := (lt_div_iff₀ hb).mp (by linarith only [hp'])
  exact lt_irrefl _ bad

end BinaryPolar

end OAI.LinearAlgebra.Langlands
