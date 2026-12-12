module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.TensorPrice
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Cost
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.BaseChange

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence Tensor Schanuel OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open TensorPrice (Raw)

variable {S K : Type} [Field K] {W : Finset S → ℝ}

/-- Cost of adding copies of a signal readable at every site in `s`. -/
public theorem val_reveal (p : Price W (trivAV K))
    {X A : Type} [Finite X] [Finite A] [Nonempty A]
    (L : Layout S X) (T : X → K) (x : X → A)
    [DecidableEq S] [DecidableEq A]
    (s t : Finset S) (hs : s.Nonempty)
    (hx : ∀ i ∈ s, ∀ a b, T a ≠ 0 → T b ≠ 0 → L.rel i a b → x a = x b) :
    p.val (L.prod (Layout.shared (fun i : t => i.val) A))
      (fun z => if ∀ i, z.2 i = x z.1 then T z.1 else 0)
      ≤ p.val L T + ↑((W (s ∪ t) - W s) * Real.log (Nat.card A)) := by
  let := Fintype.ofFinite A
  have := hs.to_subtype
  let a := Subtype.val (p := (· ∈ s))
  let b := Subtype.val (p := (· ∈ t))
  let M := L.prod (Layout.shared b A)
  let U (z : X × (↥t → A)) := if ∀ i, z.2 i = x z.1 then T z.1 else 0
  change p.val M U ≤ _
  by_cases hU : U = 0
  · rw [p.val_eq_bot.mpr hU]
    exact bot_le
  have hT : T ≠ 0 := fun h => hU (by ext; simp [U, h])

  obtain ⟨E, _, σ, _, _, q, hq⟩ := p.toRates.big
  have cost {Y : Type} [Finite Y] (N : Layout S Y) (v : Y → K) :
      q (Raw.of N (σ ∘ v)).obj = p.real N v / Real.log 2 :=
    (hq (Raw.of N v).obj).trans (p.toRates_apply N v)
  have width {I : Type} [Finite I] [Nonempty I] (g : I → S) :
      q.width g = W (Set.finite_range g).toFinset :=
    (hq.width g).trans (p.toRates_width g)
  have hw : q.width (Sum.elim a b) = W (s ∪ t) := by
    rw [width]
    congr 1
    ext
    simp [a, b]
  have hw' : q.width a = W s := by rw [width]; simp [a]

  have h : q (Raw.of M (σ ∘ U)).obj ≤ q (Raw.of L (σ ∘ T)).obj +
      (q.width (Sum.elim a b) - q.width a) * bits A := by
    refine Eq.le ?_ |>.trans (Copy.Mask.many q a b L (σ ∘ T) x
      (fun i j k hj hk => hx i i.property j k
        (fun e => hj (by simp [e])) (fun e => hk (by simp [e]))))
    refine congrArg (fun v => q (Raw.of M v).obj) ?_
    funext z
    simp only [Function.comp_apply, U]
    split_ifs <;> simp
  rw [cost, cost, hw, hw', bits, Real.logb, ← mul_div_assoc, ← add_div,
    div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))] at h
  rw [p.val_eq_real _ hU, p.val_eq_real _ hT,
    ← WithBot.coe_add, WithBot.coe_le_coe]
  exact h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
