module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Powers

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate TensorClass
open Filter

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit

variable {K S : Type} [Field K] [Nonempty S]

/-- Support two objects on a common finite nonempty subset. -/
private lemma finite_pair (x y : Obj K S) :
    ∃ s : Finset S, Nonempty s ∧
      x ∈ Set.range (Obj.map (Subtype.val : s → S)) ∧
      y ∈ Set.range (Obj.map (Subtype.val : s → S)) := by
  classical
  let e : S := Classical.ofNonempty
  let s := insert e (x.finite_supp.toFinset ∪ y.finite_supp.toFinset)
  refine ⟨s, ⟨e, Finset.mem_insert_self ..⟩, (obj_range ..).mpr ?_, (obj_range ..).mpr ?_⟩ <;>
    intro i hi <;> exact ⟨⟨i, by simp [s, hi]⟩, rfl⟩

/-! ## Comparison with overhead -/

private lemma compare_finite [Finite S] (nf : ¬ NumberField K) {x y : Obj K S}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : ∀ q : Price K S, q x ≤ q y) :
    ∃ n : ℕ, 0 < n ∧ ((coin K S * y) ^ n).Res (x ^ n) := by
  have tx : AsymptoticOrder {x} {y} := AsymptoticOrder.of_prices _ _ (Set.finite_singleton _) (.singleton hx)
    (Set.finite_singleton _) (.singleton hy) (by simpa using h)
  have base (z : Obj K S) : Obj.base (RingHom.id K) z = z := by
    obtain ⟨_, rfl⟩ := z.exists_rep
    rfl
  obtain ⟨n, hn, m, hm, res⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and
      (PowerComparison.powers (x := x) (RingHom.id K) nf hy
        (by simpa only [base] using tx) 1 one_pos)).exists
  have hm' : m ≤ 2 ^ n := by
    rw [Real.rpow_one] at hm
    exact_mod_cast hm
  refine ⟨n, hn, tensorClass_le.mp ?_⟩
  rw [tensorClass_pow, tensorClass_pow, tensorClass_mul, coin, diag_fin, mul_pow,
    ← Nat.cast_pow]
  refine res.trans ?_
  rw [← nsmul_eq_mul, ← nsmul_eq_mul]
  exact nsmul_le_nsmul_left (TensorClass.nonneg _) hm'

/-- Comparison with overhead. First specify a finite set on which to share an auxiliary
binary label. Then take `m` arbitrarily large. After further powering, produce the target
from the source at the expense of one label per `m` copies. -/
public lemma compare (nf : ¬ NumberField K) {x y : Obj K S}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : ∀ q : Price K S, q x ≤ q y) :
    ∃ s : Finset S, ∀ m : ℕ, ∃ n : ℕ, 0 < n ∧
      (((Raw.label K (Subtype.val : s → S) (Fin 2)).obj * y ^ m) ^ n).Res ((x ^ m) ^ n) := by
  obtain ⟨s, hs, ⟨x, rfl⟩, ⟨y, rfl⟩⟩ := finite_pair x y
  refine ⟨s, fun m => ?_⟩
  simp only [ne_eq, Obj.map_eq_zero] at hx hy
  obtain ⟨n, hn, r⟩ :=
    compare_finite nf (pow_ne_zero m hx) (pow_ne_zero m hy) fun q => by
      obtain ⟨g, hg⟩ := Function.Injective.hasLeftInverse
        (Subtype.val_injective (p := (· ∈ s)))
      specialize h (q.pull g)
      rw [Price.pull_apply, Price.pull_apply, Obj.leftInverse_map hg x,
        Obj.leftInverse_map hg y] at h
      rw [q.pow, q.pow]
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  refine ⟨n, hn, ?_⟩
  have eq : Obj.map (Subtype.val : s → S) (coin K s) = _ :=
    (Raw.map_obj ..).symm.trans (congrArg Raw.obj (Raw.map_label ..))
  simpa only [map_pow, map_mul, eq, Function.comp_id] using r.map Subtype.val

/-! ## Approximate max -/

private lemma max_finite [Finite S] (p : Price K S) (x y : Obj K S) :
    ∃ z, z.Res x ∧ z.Res y ∧ p z ≤ max (p x) (p y) + p.width id * bits Bool := by
  obtain ⟨_, _, L, t, hr, ht⟩ := (readingRules K S).exists_rep (cond · (tensorClass x) (tensorClass y))
  let z := (Raw.of L (∑ j, t j)).obj
  have hz : tensorClass z = tensorClass x + tensorClass y :=
    (direct L t hr).trans (by simp [ht])
  refine ⟨z, tensorClass_le.mp ?_, tensorClass_le.mp ?_, ?_⟩
  · rw [hz]; exact le_add_of_nonneg_right (TensorClass.nonneg _)
  · rw [hz]; exact le_add_of_nonneg_left (TensorClass.nonneg _)
  · obtain ⟨j, hj⟩ := p.summation L t id (by simp)
    refine hj.trans (add_le_add ?_ le_rfl)
    cases j
    · exact (p.res (tensorClass_le.mp (ht false).le)).trans (le_max_right _ _)
    · exact (p.res (tensorClass_le.mp (ht true).le)).trans (le_max_left _ _)

/-- A max probe on arbitrary powers, bounded price overhead. -/
public lemma max_probe (p : Price K S) (x y : Obj K S) :
    ∃ B, ∀ n : ℕ, ∃ z, z.Res (x ^ n) ∧ z.Res (y ^ n) ∧
      p z ≤ n * max (p x) (p y) + B := by
  obtain ⟨s, hs, ⟨x, rfl⟩, ⟨y, rfl⟩⟩ := finite_pair x y
  let i : s → S := Subtype.val
  let q := p.pull i
  refine ⟨q.width id * bits Bool, fun n => ?_⟩
  obtain ⟨z, hx, hy, h⟩ := max_finite q (x ^ n) (y ^ n)
  refine ⟨Obj.map i z, ?_, ?_, ?_⟩
  · rw [← map_pow]; exact hx.map i
  · rw [← map_pow]; exact hy.map i
  · rw [q.pow, q.pow, ← mul_max_of_nonneg _ _ (Nat.cast_nonneg _)] at h
    exact h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit
