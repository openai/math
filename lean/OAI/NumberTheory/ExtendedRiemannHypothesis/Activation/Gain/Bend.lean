module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A bend with independently variable affine pieces

In the perturbation argument we need a very small convex PL addend (a "bend") on a given
interval. Each affine piece has a center, and can attain the maximum only close to its center.
The construction uses quadratic tangents on a net as in the manuscript.

Importantly we can perturb the intercepts independently while preserving these conditions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open Filter Set
open scoped Topology

/-- Finite family of affine functions used to bend a clause. The `main` one is intended to have
highest intercept. -/
structure Bend where
  I : Type
  [fin : Fintype I]
  center : I → ℝ
  slope : I → ℝ
  intercept : I → ℝ
  main : I

attribute [instance] Bend.fin

namespace Bend

variable (b : Bend)

instance : Nonempty b.I := ⟨b.main⟩

def piece (θ : b.I → ℝ) (i : b.I) (s : ℝ) : ℝ :=
  b.slope i * s + (b.intercept i + θ i)

/-- Properties to maintain under perturbations θ. -/
structure Valid (d u ρ η : ℝ) (θ : b.I → ℝ) : Prop where
  center_mem (i) : b.center i ∈ Icc d u
  slope_mem (i) : b.slope i ∈ Ioo 0 η
  intercept_mem (i) : b.intercept i + θ i ∈ Ioo 0 η
  top (i) (hi : i ≠ b.main) :
    b.intercept i + θ i < b.intercept b.main + θ b.main
  close (i) {s} (hs : s ∈ Icc d u)
    (hmax : ∀ j, b.piece θ j s ≤ b.piece θ i s) :
    |Real.log s - Real.log (b.center i)| ≤ ρ

private lemma tangent_close {κ δ x y s v e e' : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ)
    (hnear : dist s x < δ / 2)
    (he : e' - e < κ * δ ^ 2 / 2)
    (h : κ * (2 * x) * s + (κ * (v - x ^ 2) + e) ≤
      κ * (2 * y) * s + (κ * (v - y ^ 2) + e')) :
    dist s y < δ := by
  rw [Real.dist_eq] at hnear ⊢
  have h₁ : (s - x) ^ 2 < (δ / 2) ^ 2 := sq_lt_sq.mpr (lt_of_lt_of_le hnear (le_abs_self _))
  rw [← abs_of_pos hδ, ← sq_lt_sq]
  apply lt_of_mul_lt_mul_left _ hκ.le
  linarith [mul_lt_mul_of_pos_left h₁ hκ, mul_nonneg hκ.le (sq_nonneg δ)]

/-- Construct a bend valid also after small perturbations. -/
lemma exists_valid {d u ρ η : ℝ}
    (hd : 0 < d) (hu : d ≤ u) (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ b : Bend, ∀ᶠ θ in 𝓝 0, b.Valid d u ρ η θ := by
  have hc : IsCompact (Icc d u) := isCompact_Icc
  have hcl : ContinuousOn Real.log (Icc d u) :=
    continuousOn_id.log fun _ hx => (hd.trans_le hx.1).ne'
  obtain ⟨δ, hδ, hlog⟩ :=
    Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous hcl) _ hρ
  obtain ⟨t, ht, htfin, ht'⟩ := hc.finite_cover_balls (half_pos hδ)
  let T := insert d t
  have htT : T ⊆ Icc d u := insert_subset_iff.mpr ⟨left_mem_Icc.mpr hu, ht⟩
  let := (htfin.insert d).fintype
  -- Tangents to κ * (v + s^2) at the points of T
  let v := u ^ 2 + 1
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨κ, hκ, hκ'⟩ := exists_between (div_pos hη hv)
  have hκη := (lt_div_iff₀ hv).mp hκ'
  let b : Bend := {
    I := T
    center := fun i => i.val
    slope := fun i => κ * (2 * i.val)
    intercept := fun i => κ * (v - i.val ^ 2)
    main := ⟨d, mem_insert _ _⟩ }
  have hc' (i : b.I) : b.center i ∈ Icc d u := htT i.property
  have hp (i : b.I) : 0 < b.center i := hd.trans_le (hc' i).1
  have hs (i : b.I) : b.slope i ∈ Ioo 0 η := by
    change κ * (2 * b.center i) ∈ _
    refine ⟨mul_pos hκ (by have := hp i; positivity),
      (mul_le_mul_of_nonneg_left ?_ hκ.le).trans_lt hκη⟩
    dsimp only [v]
    linarith [(hc' i).2, sq_nonneg (u - 1)]
  have cont (i : b.I) :
      ContinuousAt (fun θ : b.I → ℝ => b.intercept i + θ i) 0 :=
    continuousAt_const.add (continuous_apply i).continuousAt
  have ei : ∀ᶠ θ : b.I → ℝ in 𝓝 0, ∀ i, b.intercept i + θ i ∈ Ioo 0 η := by
    rw [eventually_all]
    intro i
    apply (cont i).eventually
    apply isOpen_Ioo.mem_nhds
    simp only [Pi.zero_apply, add_zero]
    change κ * (v - b.center i ^ 2) ∈ _
    refine ⟨mul_pos hκ (sub_pos.mpr <|
      (pow_le_pow_left₀ (hp i).le (hc' i).2 2).trans_lt (lt_add_one _)),
      (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hκ.le).trans_lt hκη⟩
  have et : ∀ᶠ θ : b.I → ℝ in 𝓝 0, ∀ i, i ≠ b.main →
      b.intercept i + θ i < b.intercept b.main + θ b.main := by
    simp only [eventually_all]
    intro i hi
    apply (cont i).eventually_lt (cont b.main)
    have hci : d < b.center i := (hc' i).1.lt_of_ne (fun he => hi (Subtype.ext he.symm))
    simp only [Pi.zero_apply, add_zero]
    change κ * (v - b.center i ^ 2) < κ * (v - d ^ 2)
    gcongr
  have eδ : ∀ᶠ θ : b.I → ℝ in 𝓝 0, ∀ i j, θ i - θ j < κ * δ ^ 2 / 2 := by
    simp only [eventually_all]
    intro i j
    apply ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
    simp only [Pi.zero_apply, sub_self]
    positivity
  refine ⟨b, ?_⟩
  filter_upwards [ei, et, eδ] with θ he ht₀ heδ
  refine ⟨hc', hs, he, ht₀, ?_⟩
  intro i s hsi hm
  obtain ⟨x, hx, hnear⟩ := mem_iUnion₂.mp (ht' hsi)
  let j : b.I := ⟨x, mem_insert_of_mem _ hx⟩
  rw [← Real.dist_eq]
  exact (hlog s hsi _ (hc' i)
    (tangent_close hκ hδ hnear (heδ i j) (hm j))).le

/-- Actual bend value. -/
def value (θ : b.I → ℝ) (s : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => b.piece θ i s

lemma piece_le_value (θ) (i) (s) : b.piece θ i s ≤ b.value θ s :=
  Finset.le_sup' (fun j => b.piece θ j s) (Finset.mem_univ i)

lemma exists_active (θ) (s) : ∃ i, b.value θ s = b.piece θ i s := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => b.piece θ i s)
  exact ⟨i, hi⟩

variable {b} {θ φ : b.I → ℝ}

lemma value_loss {s : ℝ} {i : b.I} (hi : b.value θ s = b.piece θ i s) :
    b.value θ s - b.value φ s ≤ θ i - φ i := by
  rw [hi]
  calc
    _ ≤ _ := sub_le_sub_left (b.piece_le_value φ i s) _
    _ = _ := by unfold piece; ring

lemma Valid.value_mem {d u ρ η s : ℝ} (h : b.Valid d u ρ η θ) (hs : 0 ≤ s) :
    b.value θ s ∈ Ioo 0 (η * (s + 1)) := by
  obtain ⟨i, hi⟩ := b.exists_active θ s
  rw [hi, mul_add, mul_one]
  exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg (h.slope_mem i).1.le hs) (h.intercept_mem i).1,
    add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right (h.slope_mem i).2.le hs)
      (h.intercept_mem i).2⟩

end Bend

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
