module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Admissible
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Spec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch

/-!
# Product formula inequality for admissible flexible prices

Fix the setting for the product formula inequality: a cold price
with the height property, a finite set of finite places, and a
positive thermal parameter.

Our point space consists of a choice of admissible flexible price
for each selected place. Assertions provided by the height property,
applied to the decompositions coming from `exists_approx`, imply
that each nonzero integral test tensor gives a score (on our point
space), the desired product formula expression, that wins — i.e.
is nonnegative — somewhere.

This would be enough if our points were actual collections of
`Price`s. As it stands we don't have the direct sum **lower**
bound; in subsequent files we upgrade to that.

Some code for the rescaled absolute value adapted from
`OAI.NumberTheory.Transcendence.Arith.Place.Defs`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence Tensor Arith
open Filter Topology

/-- Parameters setting the stage for the product formula inequality at a number field:
a cold price with the height property, a finite set of finite places,
and a positive thermal parameter. -/
structure Setting (K : Type) [Field K] [NumberField K] where
  H : ColdPrice K
  height : H.height
  s : Finset (FinPlace K)
  t : ℝ
  pos : 0 < t

variable {K : Type} [Field K] [NumberField K]

namespace Setting

variable (C : Setting K)

section
variable (v : C.s)

lemma ultra_aux : IsNonarchimedean (fun x => v.val.abv x ^ C.t) := by
  intro x y
  rcases le_max_iff.mp (v.val.isNonarchimedean x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.val.abv.nonneg _) h C.pos.le)
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.val.abv.nonneg _) h C.pos.le)

/-- The absolute value at a selected place, raised to the thermal parameter. -/
def av : AbsoluteValue K ℝ where
  toFun x := v.val.abv x ^ C.t
  map_mul' x y := by rw [map_mul, Real.mul_rpow (v.val.abv.nonneg _) (v.val.abv.nonneg _)]
  nonneg' x := Real.rpow_nonneg (v.val.abv.nonneg _) _
  eq_zero' x := by simp [Real.rpow_eq_zero_iff_of_nonneg (v.val.abv.nonneg _), C.pos.ne']
  add_le' _ _ := (C.ultra_aux v).add_le (fun _ => Real.rpow_nonneg (v.val.abv.nonneg _) _)

lemma av_apply (x : K) : C.av v x = v.val.abv x ^ C.t := rfl

lemma ultra : IsNonarchimedean (C.av v) := C.ultra_aux v

private lemma av_bound {x : K} {b : ℝ} (h : logBot (C.av v x) ≤ ↑b) :
    v.val.abv x ≤ Real.exp (b / C.t) := by
  rw [← Real.rpow_le_rpow_iff (v.val.abv.nonneg _) (Real.exp_pos _).le C.pos,
    ← Real.exp_mul, div_mul_cancel₀ _ C.pos.ne', ← C.av_apply]
  rwa [← logBot_le_logBot ((C.av v).nonneg _) (Real.exp_pos _).le, logBot_exp]

end

/-- Our compact point space. -/
abbrev Space := (v : C.s) → Points C.H (C.av v)

variable {X Y : Type} [Finite X] [Finite Y]

/-- The gap between a local price and H on a test tensor.
Nonpositive for integral tests; we will use this on wires. -/
def gap (L : Layout Plane X) (T : X → K) (v : C.s) (p : C.Space) :=
  (p v).val.real L T - C.H.real L T

/-- Weighted sum of local price gaps at our finite places. -/
def balance (L : Layout Plane X) (T : X → K) (p : C.Space) :=
  ∑ v : C.s, v.val.place.weight * C.gap L T v p

/-- The balance plus arch contribution (the product formula quantity). -/
def score (L : Layout Plane X) (T : X → K) (p : C.Space) :=
  C.balance L T p + C.t * Price.arch T

@[fun_prop]
lemma continuous_balance (L : Layout Plane X) (T) : Continuous (C.balance L T) := by
  unfold balance gap
  fun_prop

@[fun_prop]
lemma continuous_score (L : Layout Plane X) (T) : Continuous (C.score L T) :=
  (C.continuous_balance ..).add continuous_const

lemma score_tmul (L : Layout Plane X) (M : Layout Plane Y)
    {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    C.score (L.prod M) (tmul T U) = C.score L T + C.score M U := by
  funext p
  have add (v) : C.gap (L.prod M) (tmul T U) v p = C.gap L T v p + C.gap M U v p := by
    unfold gap
    rw [(p v).val.real_tmul L M hT hU, C.H.real_tmul L M hT hU, add_sub_add_comm]
  simp only [Pi.add_apply, score, balance, add, Price.arch_tmul hT hU,
    mul_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..

/-- Scores for nonzero integral test tensors, an additive monoid. -/
def scores : AddSubmonoid (C.Space → ℝ) where
  carrier := {f | ∃ (X : Type) (_ : Finite X) (L : Layout Plane X) (T : X → K),
    T ≠ 0 ∧ (∀ x, IsIntegral ℤ (T x)) ∧ C.score L T = f}
  add_mem' := by
    rintro _ _ ⟨X, _, L, T, hT, ht, rfl⟩ ⟨Y, _, M, U, hU, hu, rfl⟩
    exact ⟨_, inferInstance, L.prod M, tmul T U, tmul_ne_zero hT hU,
      fun _ => (ht _).mul (hu _), C.score_tmul L M hT hU⟩
  zero_mem' := by
    refine ⟨Unit, inferInstance, .subsingle _ _, 1, one_ne_zero, fun _ => isIntegral_one, ?_⟩
    funext p
    rw [score, Price.arch_unit, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [gap, FlexPrice.real, FlexPrice.real, show (1 : Unit → K) = fun _ => 1 from rfl,
      (p v).val.val_one, C.H.val_one, sub_self, mul_zero]

lemma score_mem (L : Layout Plane X) {T : X → K} (hT : T ≠ 0)
    (ht : ∀ x, IsIntegral ℤ (T x)) :
    C.score L T ∈ C.scores := ⟨_, inferInstance, L, T, hT, ht, rfl⟩

/-- Each score is nonnegative somewhere. This is the one application of height. -/
theorem win {f : C.Space → ℝ} (hf : f ∈ C.scores) : ∃ p, 0 ≤ f p := by
  obtain ⟨X, _, L, T, hT, ht, rfl⟩ := hf
  choose p hp using fun v => exists_approx C.H (C.ultra v) L hT
  refine ⟨p, ?_⟩
  let g := C.gap L T
  let a (δ : ℝ) (v : C.s) := (g v p + 2 * δ) / C.t
  let b (δ : ℝ) := (∑ v : C.s, v.val.place.weight * a δ v) + Price.arch T
  have eq : C.score L T p = C.t * b 0 := by
    unfold score balance b
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [a, g]
    rw [mul_zero, add_zero, mul_left_comm, mul_div_cancel₀ _ C.pos.ne']
  rw [eq]
  have cb : Continuous b := by unfold b a; fun_prop
  refine mul_nonneg C.pos.le (ge_of_tendsto (cb.continuousWithinAt (s := Set.Ioi 0)) ?_)
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  -- Height applies simultaneously at all selected places.
  apply C.height L hT ht C.s (a δ) hδ
  refine Eventually.frequently (eventually_all.mpr fun v => ?_)
  filter_upwards [hp v δ hδ] with n hn
  obtain ⟨Z, hZ, he⟩ := hn
  refine ⟨Z, hZ, fun x => ?_⟩
  dsimp only [a]
  rw [← mul_div_assoc]
  exact C.av_bound v ((entry_le_logSup ..).trans he)

end Setting
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
