module

public import OAI.NumberTheory.BSD.C14.Collision.Canonical

/-!
# Near additivity of the canonical minimizer

Concatenate scaled copies of an array near maximizing normalized squared
size. The sum of their canonical minimizers is exponentially close to
the canonical minimizer of the concatenation.

We package this via a predicate ("surrogate") closed under addition on
disjoint row sets, so there is no accumulation of error when adding
arbitrarily many copies.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped BigOperators

namespace OAI.NumberTheory.BSD.C14.Collision

universe v

variable {σ : Type v} {K : Bank σ} {p : Param} {R : Type} [Fintype R] {m : ℕ}
namespace Problem
open Edge Weights

variable (D : Problem K p R m)

@[money_unfold] def slack (p : Param) := Real.exp (-(p.P^20000))

def density : ℝ := sSup ((fun c => size (D.k c)^2) '' {c | c.budget = 1})

def Near (c : Weights) : Prop :=
  (D.density - slack p) * c.budget ≤ size (D.k c)^2

lemma exists_near : ∃ c : Weights, c.budget = 1 ∧ D.Near c := by
  have h : D.density - slack p < D.density :=
    sub_lt_self _ (Real.exp_pos _)
  unfold density at h
  obtain ⟨_,⟨c,hc,rfl⟩,gt⟩ := exists_lt_of_lt_csSup
    (by exact ⟨_,oneRow 0 1,(budget_oneRow one_pos).trans (one_pow _),rfl⟩) h
  refine ⟨c,hc,?_⟩
  change c.budget = 1 at hc
  rw [Near,hc,mul_one]
  exact gt.le

variable {c d : Weights} {I J : Set ℕ} {y z : K.X}

section
variable [Nonempty R]

lemma unit_density (h : c.budget = 1) : size (D.k c)^2 ≤ D.density := by
  refine le_csSup ⟨4*Real.exp (p.X^2),?_⟩ ⟨c,h,rfl⟩
  rintro _ ⟨_,hd,rfl⟩
  exact D.k_bounded hd

lemma density_bound (c) : size (D.k c)^2 ≤ D.density * c.budget := by
  rcases eq_or_ne c 0 with rfl|hc
  · simp
  have hp := budget_pos hc
  have ht := Real.sqrt_pos.mpr hp
  have hi := inv_pos.mpr ht
  apply (div_le_iff₀ hp).mp
  have h := D.unit_density (c := c.scale (√c.budget)⁻¹) (by
    rw [budget_scale hi,inv_pow,Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne'])
  rwa [D.k_scale hi,size_dil hi.le,mul_pow,inv_pow,Real.sq_sqrt hp.le,
    ← div_eq_inv_mul] at h

variable {D}

lemma Near.move (h : D.Near c) (π) : D.Near (c.move π) := by
  simpa [Near,k_move]

lemma Near.scale (h : D.Near c) {t} (ht : 0 < t) : D.Near (c.scale t) := by
  rw [Near,budget_scale ht,D.k_scale ht,size_dil ht.le,mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

end

structure Surrogate (I : Set ℕ) (c : Weights) (y : K.X) : Prop where
  home : D.Home y
  here : D.Here I c y
  centered : len y = 0
  envelope : Envelope 0 y (p.X^2 * c.budget)
  lower : (D.density - slack p) * c.budget ≤ size y ^ 2
  support : ∀ z ∈ D.hull c, size y ^ 2 ≤ pair y z

lemma surrogate_zero (I) : D.Surrogate I 0 0 where
  home := over_zero K _
  here := ⟨by simp, over_zero K _⟩
  centered := by simp
  envelope := by rw [budget_zero,mul_zero]; exact envelope_zero
  lower := by simp
  support := by simp

variable {D}

lemma Surrogate.mono (h : D.Surrogate I c y) (le : I ⊆ J) : D.Surrogate J c y :=
  { h with here := ⟨h.here.rows.trans le, h.here.over.mono (D.patch_mono le le)⟩ }

lemma Surrogate.add (h : D.Surrogate I c y) (k : D.Surrogate J d z)
    (hd : Disjoint I J) : D.Surrogate (I ∪ J) (c+d) (cadd y z) := by
  have s := h.here.sep k.here hd
  have dis := D.patch_disj hd hd
  have sy : size (cadd y z)^2 = size y^2 + size z^2 := by
    rw [size_sq_cadd, K.pair_eq_over dis h.here.over k.here.over,h.centered]
    ring
  constructor
  · exact h.home.cadd k.home
  · exact ⟨by rw [rows_add,Finset.coe_union]; exact Set.union_subset_union h.here.rows k.here.rows,
      (h.mono Set.subset_union_left).here.over.cadd (k.mono Set.subset_union_right).here.over⟩
  · rw [len_cadd,h.centered,k.centered,zero_add]
  · rw [s.budget,mul_add]
    exact envelope_stack dis h.here.over k.here.over h.envelope k.envelope
  · rw [sy,s.budget,mul_add]
    exact add_le_add h.lower k.lower
  · intro w hw
    rw [sy]
    exact (add_le_add (h.support _ (D.hull_part s.left hw))
      (k.support _ (D.hull_part s.right hw))).trans (pair_cadd ..)

variable [Nonempty R]

lemma Near.surrogate (h : D.Near c) (hi : I.Infinite) (hc : ↑c.rows ⊆ I) :
    D.Surrogate I c (D.k c) :=
  ⟨D.k_home c, D.here_of hc (D.k_over hi hc), D.len_k c, D.k_envelope c, h, fun _ => D.k_pair⟩

lemma Surrogate.dist_sq (h : D.Surrogate I c y) :
    dist y (D.k c)^2 ≤ slack p * c.budget := by
  rw [dist_sq_eq]
  linear_combination 2*(h.support _ (D.k_mem c)) + h.lower + D.density_bound c

lemma Surrogate.dist_le (h : D.Surrogate I c y) (hc : c.budget ≤ 2) :
    dist y (D.k c) ≤ δ p := by
  apply le_of_sq_le_sq _ (δ_pos p).le
  exact h.dist_sq.trans (by money only [hc])

/-- Switches to canonical legs are cheap even at cold temperature δ. -/
lemma Surrogate.switch (h : D.Surrogate I c y) (hc : c.budget ≤ p.P^2000) (l) :
    Bnd (D.leg c y l) (D.leg c (D.k c) l) (δ p) (δ p) ∧
    Bnd (D.leg c (D.k c) l) (D.leg c y l) (δ p) (δ p) := by
  let r := δ p/2/2
  let b := 2 * (p.X^2 * c.budget)
  have hr : 0 < r := half_pos (half_pos (δ_pos p))
  have f {x z : K.X} (hx : Envelope 0 x b) (hz : Envelope 0 z b)
      (d : dist x z ^ 2 ≤ slack p * c.budget) : Bnd x z (δ p) (δ p) := by
    have coarse := (hx.down hr).trans (hz.up hr)
    rw [show r+r=δ p/2 from add_halves _] at coarse
    exact Bnd.switch K.rate_eq (δ_pos p) coarse
      (d.trans (by money only [hc,c.budget_nonneg]))
  have e := D.envelope_leg _ h.home h.envelope l
  have e' := D.envelope_leg c (D.k_home c) (D.k_envelope c) l
  have d : dist (D.leg c y l) (D.leg c (D.k c) l) ^ 2 ≤ slack p * c.budget := by
    rw [D.dist_leg h.home (D.k_home c)]
    exact h.dist_sq
  exact ⟨f e e' d, f e' e (by rwa [dist_comm])⟩

end Problem
end OAI.NumberTheory.BSD.C14.Collision
